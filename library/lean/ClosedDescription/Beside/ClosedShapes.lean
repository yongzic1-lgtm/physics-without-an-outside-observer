import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy

/-!
# Closed shapes on the sixteen points: the walk on a shape and the comparison count of a turn

The sixteen joint outcomes are the points `Vtx` of `Problem.Graph`, joined by forty lines, five at each
point; a line is an edge `{x, step x i}` of the graph `G`, with its label `i`. A *closed shape* is a
nonempty set of lines that is connected and has at least two of its lines at every point that it meets
(`ClosedShape`); `J x` are the labels of its lines at `x`, `d x` their number, `m` the number of its lines.
The whole (all forty lines, `ClosedShape.whole`) is one, and so is the whole without one line
(`ClosedShape.oneAbsent`). A shape is branched when some point has at least three of its lines; otherwise
it is a simple cycle.

* **The walk.** An arrival is a point with the line of the shape just taken (`arr`, `2m` of them,
  `card_arr`). From an arrival at `x` the walk takes each other line of the shape at `x` with the
  probability `1/(d x - 1)` (`walk`); its rows and columns add up to one (`walk_row_sum`, `walk_col_sum`).
  On a branched shape every arrival is reached from every arrival (`reach_of_branched`), by a count of the
  arrivals and the departures of a closed set of arrivals at each point; on a simple cycle the arrivals
  fall into two classes of `m`, one arrival of each line in each (`cycle_classes`).
* **Stationary frequencies.** `1/(2m)` on the arrivals and `1/(2m(d - 1))` on the turns are carried into
  themselves by the walk (`arrival_stationary`, `turn_stationary`) and, on a branched shape, are the only
  such distributions (`arrival_stationary_unique`, `turn_stationary_unique`). Between two occurrences of a turn at `o` a turn at `x` occurs `(d o - 1)/(d x - 1)`
  times and every arrival `d o - 1` times on average (`mean_visits`, `mean_arrival_visits`), by the maximum
  principle (`fixed_eq_smul`, `firstPassage_eq`). On the whole these are `RestEnergy.mean_visits_eq_one`
  and the stationary weights `1/320`, `1/80` (`whole_mean_visits_eq_one`, `whole_stationary_turns`,
  `whole_stationary_arcs`).
* **The comparison count** (specified). For a turn `e = (o, k → h)`: its own arrivals (`own`), the targets
  of `o` (`targets`), `r(o, h)` (`r`) and the reading of a turn of the walk (`reading`). Its mean summed over
  a first return to `e` is `(d o - 1)((d o + 1)(2m - d o - 1) + r(o, h))`, the same for every `k`
  (`mean_count`, `countFormula_indep`); within one sense of a simple cycle it is `2(m - 2)` (`cycle_count`).
* **The whole.** `r = 15`, and the mean count is `4 (6 · 74 + 15) = 1836` for every turn
  (`whole_mean_count`). For a turn at the origin the reading is `RestEnergy.detections`
  (`whole_reading_eq_detections`): 24 turns read `0`, 236 read `6`, 60 read `7`, `236 · 6 + 60 · 7 = 1836`
  (`whole_reading_counts`); it is the number of points shared by the neighbourhoods `B_y ∪ {z_j}` and
  `B_y ∪ {z_h}`, `6 + [j = h]` (`shared_neighbourhood`, `whole_reading_eq_shared`).
* **Which shape has returned.** The departure taken at an arrival at `o` is taken again at the next return
  to it with the probability `1/(d o - 1)` (`repeat_prob`); its stationary mean is `C_Y = Σ d/(2m(d - 1))`
  (`repeatMean_eq`), `C = 1/4` on the whole (`repeatMean_whole`),
  `C_Y - 1/4 = (1/(8m)) Σ d (5 - d)/(d - 1)` (`repeatMean_excess`), and `C_Y ≥ 1/4 + 1/117` on every other
  closed shape (`repeatMean_ge`), with equality exactly for the forty shapes with one line absent
  (`repeatMean_eq_iff`), which the relabellings `x ↦ σ(x) △ a` carry into one another
  (`oneAbsent_relabel`).

Thing: a closed shape on the sixteen points (a connected set of lines, at least two at each point it meets), the walk on its arrivals, and the specified comparison count of a turn.
Unknown: the stationary frequencies; the mean count between two occurrences of a turn; which shape is the whole.
Uses: `Problem.Graph` (`Vtx`, `step`, `g`, `G`, `Flag`, `B`, `adj_step`, `adj_iff_step`, `g_inj`, `card_edges`, `card_vertices`, `card_flag`, `dist_le_two`, `column_sums`, `P5d_closed_subsets`); `RestEnergy` (`Turn`, `Turn.target`, `turnWalk`, `sum_turn`, `sourceArrivals`, `detections`, `detections_eq`, `referenceTurn`, `sum_detections`); Mathlib.
Gives: `ClosedShape`, `ClosedShape.whole`, `ClosedShape.card_arr`, `ClosedShape.walk_row_sum`, `ClosedShape.walk_col_sum`, `ClosedShape.reach_of_branched`, `ClosedShape.cycle_classes`, `ClosedShape.arrival_stationary`, `ClosedShape.turn_stationary`, `ClosedShape.mean_visits`, `ClosedShape.mean_arrival_visits`, `ClosedShape.mean_count`, `ClosedShape.cycle_count`, `ClosedShape.whole_mean_count`, `ClosedShape.whole_reading_eq_detections`, `shared_neighbourhood`, `ClosedShape.repeat_prob`, `ClosedShape.repeatMean_eq`, `ClosedShape.repeatMean_whole`, `ClosedShape.repeatMean_excess`, `ClosedShape.repeatMean_ge`, `ClosedShape.repeatMean_eq_iff`, `oneAbsent_relabel`.
-/

namespace ClosedDescription.ClosedShapes

open Problem.Graph Finset

-- the `320` turns: sums and finite sets over them exceed the default recursion depth
set_option maxRecDepth 20000

/-! ## Facts of the graph used below -/

theorem step_step (x : Vtx) (i : Fin 5) : step (step x i) i = x := by
  apply Subtype.ext
  show symmDiff (symmDiff x.1 (g i)) (g i) = x.1
  rw [symmDiff_symmDiff_cancel_right]

theorem step_comm (x : Vtx) (i j : Fin 5) : step (step x i) j = step (step x j) i := by
  apply Subtype.ext
  show symmDiff (symmDiff x.1 (g i)) (g j) = symmDiff (symmDiff x.1 (g j)) (g i)
  rw [symmDiff_right_comm]

theorem step_label_inj {x : Vtx} {i j : Fin 5} (h : step x i = step x j) : i = j := by
  have h1 : symmDiff x.1 (g i) = symmDiff x.1 (g j) := congrArg Subtype.val h
  exact g_inj i j (symmDiff_right_inj.1 h1)

theorem step_point_inj {x y : Vtx} {i : Fin 5} (h : step x i = step y i) : x = y := by
  rw [← step_step x i, h, step_step]

theorem step_ne (x : Vtx) (i : Fin 5) : step x i ≠ x := (adj_step x i).ne'

theorem exists_label_ne (i : Fin 5) : ∃ j : Fin 5, j ≠ i := by
  by_cases h : i = 0
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨0, fun h' => h h'.symm⟩

/-- A sum over a finite set as a sum over the whole type. -/
theorem sum_finset_eq_ite {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (F : α → ℚ) :
    ∑ a ∈ s, F a = ∑ a, if a ∈ s then F a else 0 := by
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

theorem sum_ite_mem_const (S : Finset (Fin 5)) (c : ℚ) :
    ∑ h : Fin 5, (if h ∈ S then c else 0) = (S.card : ℚ) * c := by
  rw [← sum_finset_eq_ite S (fun _ => c), Finset.sum_const, nsmul_eq_mul]

theorem sum_flag_step (x : Vtx) (F : Fin 5 → ℚ) :
    ∑ b : Flag, (if b.1 = step x b.2 then F b.2 else 0) = ∑ h, F h := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp

theorem sum_flag_point (x : Vtx) (F : Fin 5 → ℚ) :
    ∑ b : Flag, (if b.1 = x then F b.2 else 0) = ∑ h, F h := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp

/-! ## Lines and closed shapes -/

/-- The line through the flag `b = (x, i)`: the point `x` and its neighbour `step x i`. -/
def lineOf (b : Flag) : Sym2 Vtx := s(b.1, step b.1 b.2)

/-- The same line, arriving at its other end. -/
def rev (b : Flag) : Flag := (step b.1 b.2, b.2)

theorem rev_rev (b : Flag) : rev (rev b) = b := by
  simp only [rev, step_step, Prod.mk.eta]

theorem rev_injective : Function.Injective rev := fun a b h => by
  rw [← rev_rev a, h, rev_rev]

theorem rev_ne (b : Flag) : rev b ≠ b := fun h => step_ne b.1 b.2 (congrArg Prod.fst h)

theorem lineOf_rev (b : Flag) : lineOf (rev b) = lineOf b := by
  simp only [lineOf, rev, step_step]
  exact Sym2.eq_swap

theorem lineOf_eq_iff (b c : Flag) : lineOf c = lineOf b ↔ c = b ∨ c = rev b := by
  constructor
  · intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [h1] at h2
      exact Prod.ext h1 (step_label_inj h2)
    · right
      rw [h1] at h2
      exact Prod.ext h1 (step_label_inj (h2.trans (step_step b.1 b.2).symm))
  · rintro (rfl | rfl)
    · rfl
    · exact lineOf_rev b

theorem lineOf_mem_edgeFinset (b : Flag) : lineOf b ∈ G.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, lineOf, SimpleGraph.mem_edgeSet]
  exact adj_step b.1 b.2

theorem exists_lineOf {e : Sym2 Vtx} (he : e ∈ G.edgeFinset) : ∃ b : Flag, lineOf b = e := by
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨t, ht⟩ := adj_iff_step.1 he
    refine ⟨(x, t), ?_⟩
    show s(x, step x t) = s(x, y)
    rw [ht]

/-- The labels of the lines of `L` at the point `x`. -/
def linesAt (L : Finset (Sym2 Vtx)) (x : Vtx) : Finset (Fin 5) :=
  univ.filter fun i => lineOf (x, i) ∈ L

/-- `x` and `y` are joined by a line of `L`. -/
def Joined (L : Finset (Sym2 Vtx)) (x y : Vtx) : Prop :=
  ∃ i ∈ linesAt L x, step x i = y

/-- **A closed shape**: a nonempty set of lines of the graph of the sixteen points, connected (any two
points that it meets are joined by a chain of its lines), with at least two of its lines at every point
that it meets. -/
@[ext]
structure ClosedShape where
  lines : Finset (Sym2 Vtx)
  sub : lines ⊆ G.edgeFinset
  nonempty : lines.Nonempty
  two_le : ∀ x, (linesAt lines x).Nonempty → 2 ≤ (linesAt lines x).card
  connected : ∀ x y, (linesAt lines x).Nonempty → (linesAt lines y).Nonempty →
    Relation.ReflTransGen (Joined lines) x y

namespace ClosedShape

variable (Y : ClosedShape)

/-- The labels of the lines of the shape at the point `x`. -/
def J (x : Vtx) : Finset (Fin 5) := linesAt Y.lines x

/-- The number of lines of the shape at `x`. -/
def d (x : Vtx) : ℕ := (Y.J x).card

/-- The number of lines of the shape. -/
def m : ℕ := Y.lines.card

/-- Branched: some point has at least three lines of the shape. -/
def Branched : Prop := ∃ x, 3 ≤ Y.d x

/-- A simple cycle: no point has more than two lines of the shape. -/
def IsCycle : Prop := ∀ x, Y.d x ≤ 2

/-- The arrivals: a point with the line of the shape by which it was reached. -/
def arr : Finset Flag := univ.filter fun b => b.2 ∈ Y.J b.1

variable {Y}

theorem mem_J {x : Vtx} {i : Fin 5} : i ∈ Y.J x ↔ lineOf (x, i) ∈ Y.lines := by
  simp only [J, linesAt, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_arr {b : Flag} : b ∈ Y.arr ↔ b.2 ∈ Y.J b.1 := by
  simp only [arr, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_arr_lineOf {b : Flag} : b ∈ Y.arr ↔ lineOf b ∈ Y.lines := by
  simp only [mem_arr, mem_J, Prod.mk.eta]

theorem rev_mem_arr {b : Flag} : rev b ∈ Y.arr ↔ b ∈ Y.arr := by
  rw [mem_arr_lineOf, mem_arr_lineOf, lineOf_rev]

theorem mem_J_step {x : Vtx} {i : Fin 5} : i ∈ Y.J (step x i) ↔ i ∈ Y.J x := by
  have h := @rev_mem_arr Y (x, i)
  simp only [mem_arr, rev] at h
  exact h

theorem d_pos_of_mem_arr {b : Flag} (hb : b ∈ Y.arr) : 0 < Y.d b.1 :=
  Finset.card_pos.2 ⟨b.2, mem_arr.1 hb⟩

theorem two_le_d {x : Vtx} (h : 0 < Y.d x) : 2 ≤ Y.d x := Y.two_le x (Finset.card_pos.1 h)

theorem d_le_five (x : Vtx) : Y.d x ≤ 5 := by
  have h := Finset.card_le_univ (Y.J x)
  simpa [d] using h

theorem d_sub_one_pos {x : Vtx} (h : 0 < Y.d x) : (0 : ℚ) < (Y.d x : ℚ) - 1 := by
  have h2 : (2 : ℚ) ≤ (Y.d x : ℚ) := by exact_mod_cast Y.two_le_d h
  linarith

theorem m_pos : 0 < Y.m := Finset.card_pos.2 Y.nonempty

theorem not_branched_iff : ¬ Y.Branched ↔ Y.IsCycle := by
  simp only [Branched, IsCycle, not_exists, not_le]
  exact ⟨fun h x => by have := h x; omega, fun h x => by have := h x; omega⟩

/-- A set of points that contains a point of the shape and is closed under its lines contains every point
that the shape meets. -/
theorem reach_met (X : Vtx → Prop) (hX : ∀ x i, X x → i ∈ Y.J x → X (step x i))
    {x0 : Vtx} (hx0 : X x0) (h0 : 0 < Y.d x0) {y : Vtx} (hy : 0 < Y.d y) : X y := by
  have hr := Y.connected x0 y (Finset.card_pos.1 h0) (Finset.card_pos.1 hy)
  clear hy
  induction hr with
  | refl => exact hx0
  | tail _ hbc ih =>
    obtain ⟨i, hi, rfl⟩ := hbc
    exact hX _ i ih hi

/-! ### The handshake: `2m` arrivals -/

theorem card_arr_eq_sum : Y.arr.card = ∑ x, Y.d x := by
  rw [arr, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [d]
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp

theorem fiber_lineOf {b : Flag} (hb : b ∈ Y.arr) :
    (Y.arr.filter fun c => lineOf c = lineOf b) = {b, rev b} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, lineOf_eq_iff]
  constructor
  · exact fun h => h.2
  · rintro (rfl | rfl)
    · exact ⟨hb, Or.inl rfl⟩
    · exact ⟨rev_mem_arr.2 hb, Or.inr rfl⟩

/-- **The shape has `2m` arrivals.** -/
theorem card_arr : Y.arr.card = 2 * Y.m := by
  rw [Finset.card_eq_sum_card_fiberwise (f := lineOf) (s := Y.arr) (t := Y.lines)
    (fun b hb => mem_arr_lineOf.1 hb)]
  rw [m, Finset.card_eq_sum_ones Y.lines, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨b, rfl⟩ := exists_lineOf (Y.sub he)
  rw [fiber_lineOf (mem_arr_lineOf.2 he), mul_one]
  exact Finset.card_pair_eq_two_iff.2 (rev_ne b).symm

/-- **The handshake**: `Σ_x d_x = 2m`. -/
theorem sum_d : ∑ x, Y.d x = 2 * Y.m := by rw [← card_arr_eq_sum, card_arr]

/-! ### The whole and the whole without one line -/

theorem linesAt_edgeFinset (x : Vtx) : linesAt G.edgeFinset x = univ := by
  ext i
  simp only [linesAt, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lineOf_mem_edgeFinset (x, i)

theorem joined_edgeFinset {x y : Vtx} (h : G.Adj x y) : Joined G.edgeFinset x y := by
  obtain ⟨t, ht⟩ := adj_iff_step.1 h
  exact ⟨t, by rw [linesAt_edgeFinset]; exact Finset.mem_univ t, ht⟩

/-- **The whole**: all forty lines. -/
def whole : ClosedShape where
  lines := G.edgeFinset
  sub := Finset.Subset.refl _
  nonempty := by rw [← Finset.card_pos, card_edges]; norm_num
  two_le := fun x _ => by rw [linesAt_edgeFinset]; simp
  connected := fun x y _ _ => by
    rcases dist_le_two x y with h | h | ⟨u, h1, h2⟩
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (joined_edgeFinset h)
    · exact (Relation.ReflTransGen.single (joined_edgeFinset h1)).tail (joined_edgeFinset h2)

theorem whole_J (x : Vtx) : whole.J x = univ := linesAt_edgeFinset x

theorem whole_d (x : Vtx) : whole.d x = 5 := by simp [d, whole_J]

theorem whole_m : whole.m = 40 := card_edges

theorem whole_branched : whole.Branched := ⟨vEmpty, by rw [whole_d]; norm_num⟩

theorem whole_mem_arr (b : Flag) : b ∈ whole.arr :=
  mem_arr.2 (by rw [whole_J]; exact Finset.mem_univ _)

theorem whole_arr : whole.arr = univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact whole_mem_arr b

theorem mem_linesAt_erase (e : Flag) (x : Vtx) (i : Fin 5) :
    i ∈ linesAt (G.edgeFinset.erase (lineOf e)) x ↔ ¬ ((x = e.1 ∨ x = step e.1 e.2) ∧ i = e.2) := by
  have h1 : i ∈ linesAt (G.edgeFinset.erase (lineOf e)) x ↔ ¬ lineOf (x, i) = lineOf e := by
    simp only [linesAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, lineOf_mem_edgeFinset (x, i)⟩⟩
  rw [h1, lineOf_eq_iff]
  constructor
  · rintro h ⟨hx | hx, hi⟩
    · exact h (Or.inl (Prod.ext hx hi))
    · exact h (Or.inr (Prod.ext hx hi))
  · rintro h (h' | h')
    · exact h ⟨Or.inl (congrArg Prod.fst h'), congrArg Prod.snd h'⟩
    · exact h ⟨Or.inr (congrArg Prod.fst h'), congrArg Prod.snd h'⟩

theorem oneAbsent_reach (e : Flag) (x : Vtx) :
    ∀ y, Relation.ReflTransGen (Joined (G.edgeFinset.erase (lineOf e))) x y := by
  have hX : ∀ y ∈ {y | Relation.ReflTransGen (Joined (G.edgeFinset.erase (lineOf e))) x y},
      ∀ t : Fin 5, step y t ∈ {y | Relation.ReflTransGen (Joined (G.edgeFinset.erase (lineOf e))) x y} := by
    intro y hy t
    simp only [Set.mem_setOf_eq] at hy ⊢
    by_cases hbad : (y = e.1 ∨ y = step e.1 e.2) ∧ t = e.2
    · obtain ⟨hy', rfl⟩ := hbad
      obtain ⟨j, hj⟩ := exists_label_ne e.2
      have h1 : ¬ ((y = e.1 ∨ y = step e.1 e.2) ∧ j = e.2) := fun h => hj h.2
      have hz1 : step y j ≠ e.1 := by
        rcases hy' with rfl | rfl
        · exact step_ne _ j
        · intro h
          exact hj (step_label_inj (h.trans (step_step e.1 e.2).symm))
      have hz2 : step y j ≠ step e.1 e.2 := by
        rcases hy' with rfl | rfl
        · exact fun h => hj (step_label_inj h)
        · exact step_ne _ j
      have h2 : ¬ ((step y j = e.1 ∨ step y j = step e.1 e.2) ∧ e.2 = e.2) := by
        rintro ⟨h | h, -⟩
        · exact hz1 h
        · exact hz2 h
      have h3 : ¬ ((step (step y j) e.2 = e.1 ∨ step (step y j) e.2 = step e.1 e.2) ∧ j = e.2) :=
        fun h => hj h.2
      have e1 : step (step (step y j) e.2) j = step y e.2 := by
        rw [step_comm (step y j) e.2 j, step_step]
      have r1 := hy.tail (⟨j, (mem_linesAt_erase e y j).2 h1, rfl⟩ :
        Joined (G.edgeFinset.erase (lineOf e)) y (step y j))
      have r2 := r1.tail (⟨e.2, (mem_linesAt_erase e (step y j) e.2).2 h2, rfl⟩ :
        Joined (G.edgeFinset.erase (lineOf e)) (step y j) (step (step y j) e.2))
      have r3 := r2.tail (⟨j, (mem_linesAt_erase e (step (step y j) e.2) j).2 h3, rfl⟩ :
        Joined (G.edgeFinset.erase (lineOf e)) (step (step y j) e.2) (step (step (step y j) e.2) j))
      rw [e1] at r3
      exact r3
    · exact hy.tail ⟨t, (mem_linesAt_erase e y t).2 hbad, rfl⟩
  rcases (P5d_closed_subsets _).1 hX with h | h
  · exfalso
    have : x ∈ {y | Relation.ReflTransGen (Joined (G.edgeFinset.erase (lineOf e))) x y} :=
      Relation.ReflTransGen.refl
    rw [h] at this
    exact Set.notMem_empty x this
  · intro y
    have : y ∈ {y | Relation.ReflTransGen (Joined (G.edgeFinset.erase (lineOf e))) x y} := by
      rw [h]; exact Set.mem_univ y
    exact this

/-- **The whole without the line of the flag `e`.** -/
def oneAbsent (e : Flag) : ClosedShape where
  lines := G.edgeFinset.erase (lineOf e)
  sub := Finset.erase_subset _ _
  nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (lineOf_mem_edgeFinset e), card_edges]
    norm_num
  two_le := fun x _ => by
    have hsub : univ.erase e.2 ⊆ linesAt (G.edgeFinset.erase (lineOf e)) x := by
      intro i hi
      rw [mem_linesAt_erase]
      exact fun h => (Finset.mem_erase.1 hi).1 h.2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  connected := fun x y _ _ => oneAbsent_reach e x y

theorem oneAbsent_m (e : Flag) : (oneAbsent e).m = 39 := by
  show (G.edgeFinset.erase (lineOf e)).card = 39
  rw [Finset.card_erase_of_mem (lineOf_mem_edgeFinset e), card_edges]

theorem oneAbsent_d (e : Flag) (x : Vtx) :
    (oneAbsent e).d x = if x = e.1 ∨ x = step e.1 e.2 then 4 else 5 := by
  have hJ : (oneAbsent e).J x = univ.filter fun i => ¬ ((x = e.1 ∨ x = step e.1 e.2) ∧ i = e.2) := by
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact mem_linesAt_erase e x i
  rw [d, hJ]
  split_ifs with hx
  · have : (univ.filter fun i : Fin 5 => ¬ ((x = e.1 ∨ x = step e.1 e.2) ∧ i = e.2)) = univ.erase e.2 := by
      ext i
      simp [hx]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  · have : (univ.filter fun i : Fin 5 => ¬ ((x = e.1 ∨ x = step e.1 e.2) ∧ i = e.2)) = univ := by
      ext i
      simp [hx]
    rw [this]
    simp

/-! ## The walk on the arrivals -/

variable (Y) in
/-- `b'` continues `b`: from the arrival `b = (x, k)` the walk leaves along another line `h` of the shape at
`x` and arrives at `b' = (step x h, h)`. -/
def Next (b b' : Flag) : Prop :=
  b ∈ Y.arr ∧ b'.2 ∈ Y.J b.1 ∧ b'.2 ≠ b.2 ∧ b'.1 = step b.1 b'.2

instance (Y : ClosedShape) (b b' : Flag) : Decidable (Y.Next b b') := by
  unfold Next; infer_instance

variable (Y) in
/-- **The walk**: `walk b' b` is the probability of the arrival `b'` after the arrival `b`: each other line
of the shape at the point of `b` with the probability `1/(d - 1)`. -/
def walk (b' b : Flag) : ℚ := if Y.Next b b' then 1 / ((Y.d b.1 : ℚ) - 1) else 0

variable (Y) in
/-- A set of arrivals is closed when it contains every arrival that continues one of its arrivals. -/
def Closed (S : Finset Flag) : Prop := S ⊆ Y.arr ∧ ∀ b ∈ S, ∀ b', Y.Next b b' → b' ∈ S

theorem Next.mem_arr {b b' : Flag} (h : Y.Next b b') : b ∈ Y.arr := by
  obtain ⟨h0, -⟩ := h
  exact h0

theorem next_mem_arr {b b' : Flag} (h : Y.Next b b') : b' ∈ Y.arr := by
  obtain ⟨-, h1, -, h3⟩ := h
  rw [mem_arr, h3, mem_J_step]
  exact h1

theorem walk_of_next {b b' : Flag} (h : Y.Next b b') : Y.walk b' b = 1 / ((Y.d b.1 : ℚ) - 1) :=
  ite_eq_left h

theorem walk_of_not_next {b b' : Flag} (h : ¬ Y.Next b b') : Y.walk b' b = 0 := ite_eq_right h

theorem walk_nonneg (b' b : Flag) : 0 ≤ Y.walk b' b := by
  by_cases h : Y.Next b b'
  · rw [walk_of_next h]
    exact (one_div_pos.2 (d_sub_one_pos (d_pos_of_mem_arr (Next.mem_arr h)))).le
  · rw [walk_of_not_next h]

theorem walk_pos_iff {b' b : Flag} : 0 < Y.walk b' b ↔ Y.Next b b' := by
  by_cases h : Y.Next b b'
  · rw [walk_of_next h]
    exact ⟨fun _ => h, fun _ => one_div_pos.2 (d_sub_one_pos (d_pos_of_mem_arr (Next.mem_arr h)))⟩
  · rw [walk_of_not_next h]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

theorem exists_next {b : Flag} (hb : b ∈ Y.arr) : ∃ b', Y.Next b b' := by
  obtain ⟨h, hh, hne⟩ := Finset.exists_mem_ne (Y.two_le_d (d_pos_of_mem_arr hb)) b.2
  exact ⟨(step b.1 h, h), hb, hh, hne, rfl⟩

theorem exists_prev {b : Flag} (hb : b ∈ Y.arr) : ∃ p, Y.Next p b := by
  have hk : b.2 ∈ Y.J (step b.1 b.2) := mem_J_step.2 (mem_arr.1 hb)
  obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne (Y.two_le_d (Finset.card_pos.2 ⟨_, hk⟩)) b.2
  exact ⟨(step b.1 b.2, l), mem_arr.2 hl, hk, hne.symm, (step_step b.1 b.2).symm⟩

/-- **The columns of the walk add up to one**: from an arrival the probabilities of the next arrival. -/
theorem walk_col_sum {b : Flag} (hb : b ∈ Y.arr) : ∑ b', Y.walk b' b = 1 := by
  have hpos := d_sub_one_pos (d_pos_of_mem_arr hb)
  have e1 : ∀ b' : Flag, Y.walk b' b = if b'.1 = step b.1 b'.2 then
      (if b'.2 ∈ (Y.J b.1).erase b.2 then 1 / ((Y.d b.1 : ℚ) - 1) else 0) else 0 := by
    intro b'
    by_cases h1 : b'.1 = step b.1 b'.2
    · rw [ite_eq_left h1]
      by_cases h2 : b'.2 ∈ (Y.J b.1).erase b.2
      · rw [ite_eq_left h2]
        exact walk_of_next ⟨hb, (Finset.mem_erase.1 h2).2, (Finset.mem_erase.1 h2).1, h1⟩
      · rw [ite_eq_right h2]
        exact walk_of_not_next (by
          rintro ⟨-, hh1, hh2, -⟩
          exact h2 (Finset.mem_erase.2 ⟨hh2, hh1⟩))
    · rw [ite_eq_right h1]
      exact walk_of_not_next (by
        rintro ⟨-, -, -, hh3⟩
        exact h1 hh3)
  rw [Finset.sum_congr rfl (fun b' _ => e1 b'),
    sum_flag_step b.1 (fun h => if h ∈ (Y.J b.1).erase b.2 then 1 / ((Y.d b.1 : ℚ) - 1) else 0),
    sum_ite_mem_const, Finset.card_erase_of_mem (mem_arr.1 hb),
    Nat.cast_sub (show 1 ≤ (Y.J b.1).card from d_pos_of_mem_arr hb), Nat.cast_one]
  exact mul_one_div_cancel hpos.ne'

/-- **The rows of the walk add up to one**: the probabilities of reaching an arrival. -/
theorem walk_row_sum {b' : Flag} (hb' : b' ∈ Y.arr) : ∑ b, Y.walk b' b = 1 := by
  have hh : b'.2 ∈ Y.J (step b'.1 b'.2) := mem_J_step.2 (mem_arr.1 hb')
  have hdpos : 0 < Y.d (step b'.1 b'.2) := Finset.card_pos.2 ⟨_, hh⟩
  have hpos := d_sub_one_pos hdpos
  have e2 : ∀ b : Flag, Y.walk b' b = if b.1 = step b'.1 b'.2 then
      (if b.2 ∈ (Y.J (step b'.1 b'.2)).erase b'.2 then 1 / ((Y.d (step b'.1 b'.2) : ℚ) - 1) else 0)
        else 0 := by
    intro b
    by_cases h1 : b.1 = step b'.1 b'.2
    · rw [ite_eq_left h1]
      have h1' : b'.1 = step b.1 b'.2 := by rw [h1, step_step]
      by_cases h2 : b.2 ∈ (Y.J (step b'.1 b'.2)).erase b'.2
      · rw [ite_eq_left h2]
        have hbA : b ∈ Y.arr := mem_arr.2 (by rw [h1]; exact (Finset.mem_erase.1 h2).2)
        have hn : Y.Next b b' := ⟨hbA, by rw [h1]; exact hh, (Finset.mem_erase.1 h2).1.symm, h1'⟩
        rw [walk_of_next hn, h1]
      · rw [ite_eq_right h2]
        exact walk_of_not_next (by
          rintro ⟨hb, -, hne, -⟩
          refine h2 (Finset.mem_erase.2 ⟨Ne.symm hne, ?_⟩)
          rw [← h1]
          exact mem_arr.1 hb)
    · rw [ite_eq_right h1]
      exact walk_of_not_next (by
        rintro ⟨-, -, -, h3⟩
        apply h1
        rw [h3, step_step])
  rw [Finset.sum_congr rfl (fun b _ => e2 b),
    sum_flag_point (step b'.1 b'.2) (fun k => if k ∈ (Y.J (step b'.1 b'.2)).erase b'.2 then
      1 / ((Y.d (step b'.1 b'.2) : ℚ) - 1) else 0),
    sum_ite_mem_const, Finset.card_erase_of_mem hh,
    Nat.cast_sub (show 1 ≤ (Y.J (step b'.1 b'.2)).card from hdpos), Nat.cast_one]
  exact mul_one_div_cancel hpos.ne'

theorem walk_col_sum_arr {b : Flag} (hb : b ∈ Y.arr) : ∑ b' ∈ Y.arr, Y.walk b' b = 1 := by
  calc ∑ b' ∈ Y.arr, Y.walk b' b = ∑ b', Y.walk b' b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun b' _ hb' => ?_
        exact walk_of_not_next fun h => hb' (next_mem_arr h)
    _ = 1 := walk_col_sum hb

theorem walk_row_sum_arr {b' : Flag} (hb' : b' ∈ Y.arr) : ∑ b ∈ Y.arr, Y.walk b' b = 1 := by
  calc ∑ b ∈ Y.arr, Y.walk b' b = ∑ b, Y.walk b' b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        exact walk_of_not_next fun h => hb (Next.mem_arr h)
    _ = 1 := walk_row_sum hb'

/-! ### A closed set of arrivals: as many arrivals as departures at every point -/

/-- The arrivals of `S` at the point `y`. -/
def inCount (S : Finset Flag) (y : Vtx) : ℕ := (univ.filter fun i : Fin 5 => (y, i) ∈ S).card

/-- The departures of `S` from the point `y`: the arrivals of `S` along a line from `y`. -/
def outCount (S : Finset Flag) (y : Vtx) : ℕ := (univ.filter fun i : Fin 5 => rev (y, i) ∈ S).card

theorem sum_inCount (S : Finset Flag) : ∑ y, inCount S y = S.card := by
  have h : S.card = ∑ b : Flag, if b ∈ S then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [inCount, Finset.card_filter]

theorem sum_outCount (S : Finset Flag) : ∑ y, outCount S y = S.card := by
  have h1 : ∑ y, outCount S y = ∑ b : Flag, if rev b ∈ S then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [outCount, Finset.card_filter]
  have h2 : ∑ b : Flag, (if rev b ∈ S then 1 else 0) = ∑ b : Flag, if b ∈ S then 1 else 0 :=
    Fintype.sum_equiv ⟨rev, rev, rev_rev, rev_rev⟩ _ _ (fun b => rfl)
  rw [h1, h2, ← Finset.card_filter, Finset.filter_univ_mem]

theorem inCount_le_d {S : Finset Flag} (hS : S ⊆ Y.arr) (y : Vtx) : inCount S y ≤ Y.d y := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi
  exact mem_arr.1 (hS hi.2)

theorem erase_subset_out {S : Finset Flag} (hS : Y.Closed S) {y : Vtx} {i : Fin 5} (hi : (y, i) ∈ S) :
    (Y.J y).erase i ⊆ univ.filter fun j : Fin 5 => rev (y, j) ∈ S := by
  intro j hj
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ j,
    hS.2 _ hi _ ⟨hS.1 hi, (Finset.mem_erase.1 hj).2, (Finset.mem_erase.1 hj).1, rfl⟩⟩

theorem inCount_le_outCount {S : Finset Flag} (hS : Y.Closed S) (y : Vtx) :
    inCount S y ≤ outCount S y := by
  by_cases h0 : inCount S y = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨i, hi⟩ : ∃ i, (y, i) ∈ S := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  have hsub := erase_subset_out hS hi
  have hiJ : i ∈ Y.J y := mem_arr.1 (hS.1 hi)
  have hd2 : 2 ≤ Y.d y := Y.two_le_d (Finset.card_pos.2 ⟨i, hiJ⟩)
  have hout1 : Y.d y - 1 ≤ outCount S y := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hiJ] at this
  by_cases h2 : ∃ i', (y, i') ∈ S ∧ i' ≠ i
  · obtain ⟨i', hi', hne⟩ := h2
    have hsub' : Y.J y ⊆ univ.filter fun j : Fin 5 => rev (y, j) ∈ S := by
      intro j hj
      by_cases hji : j = i
      · rw [hji] at hj ⊢
        exact erase_subset_out hS hi' (Finset.mem_erase.2 ⟨hne.symm, hj⟩)
      · exact hsub (Finset.mem_erase.2 ⟨hji, hj⟩)
    exact (inCount_le_d hS.1 y).trans (Finset.card_le_card hsub')
  · push_neg at h2
    have hle1 : inCount S y ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha c hc
      rw [Finset.mem_filter] at ha hc
      rw [h2 a ha.2, h2 c hc.2]
    omega

/-- In a closed set of arrivals there are as many arrivals as departures at every point. -/
theorem inCount_eq_outCount {S : Finset Flag} (hS : Y.Closed S) (y : Vtx) :
    inCount S y = outCount S y := by
  have hle : ∀ y ∈ (univ : Finset Vtx), inCount S y ≤ outCount S y :=
    fun y _ => inCount_le_outCount hS y
  have hsum : ∑ y, inCount S y = ∑ y, outCount S y := by rw [sum_inCount, sum_outCount]
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsum y (Finset.mem_univ y)

/-- A nonempty closed set has an arrival at every point that the shape meets. -/
theorem inCount_pos {S : Finset Flag} (hS : Y.Closed S) (hne : S.Nonempty) {y : Vtx}
    (hy : 0 < Y.d y) : 0 < inCount S y := by
  obtain ⟨b0, hb0⟩ := hne
  refine reach_met (fun y => 0 < inCount S y) ?_ (x0 := b0.1) ?_ (d_pos_of_mem_arr (hS.1 hb0)) hy
  · intro x j hx hj
    obtain ⟨i, hi⟩ : ∃ i, (x, i) ∈ S := by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hx
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    by_cases hji : j = i
    · rw [hji, inCount_eq_outCount hS]
      apply Finset.card_pos.2
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have : rev (step x i, i) = (x, i) := by simp only [rev, step_step]
      rw [this]
      exact hi
    · apply Finset.card_pos.2
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      exact hS.2 _ hi _ ⟨hS.1 hi, hj, hji, rfl⟩
  · apply Finset.card_pos.2
    exact ⟨b0.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb0⟩⟩

set_option maxHeartbeats 1000000 in
/-- **On a branched shape a nonempty closed set of arrivals is all the arrivals.** -/
theorem closed_eq_arr (hY : Y.Branched) {S : Finset Flag} (hS : Y.Closed S) (hne : S.Nonempty) :
    S = Y.arr := by
  by_contra hSA
  obtain ⟨q, hqA, hqS⟩ : ∃ q ∈ Y.arr, q ∉ S := by
    by_contra h
    push_neg at h
    exact hSA (Finset.Subset.antisymm hS.1 h)
  -- a point with an arrival outside `S` has two lines and one arrival in `S`
  have key : ∀ y i, (y, i) ∈ Y.arr → (y, i) ∉ S → Y.d y = 2 ∧ inCount S y = 1 := by
    intro y i hyA hyS
    have hy : 0 < Y.d y := d_pos_of_mem_arr hyA
    have hin := inCount_pos hS hne hy
    have hsubJ : (univ.filter fun j : Fin 5 => (y, j) ∈ S) ⊆ Y.J y :=
      fun j hj => mem_arr.1 (hS.1 (Finset.mem_filter.1 hj).2)
    have hlt : inCount S y < Y.d y := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsubJ]
      exact ⟨i, mem_arr.1 hyA, fun h => hyS (Finset.mem_filter.1 h).2⟩
    obtain ⟨i', hi'⟩ : ∃ i', (y, i') ∈ S := by
      obtain ⟨i', hi'⟩ := Finset.card_pos.1 hin
      exact ⟨i', (Finset.mem_filter.1 hi').2⟩
    have hout : Y.d y - 1 ≤ outCount S y := by
      have := Finset.card_le_card (erase_subset_out hS hi')
      rwa [Finset.card_erase_of_mem (mem_arr.1 (hS.1 hi'))] at this
    have heq := inCount_eq_outCount hS y
    have hd2 := Y.two_le_d hy
    have hnot2 : ¬ 2 ≤ inCount S y := by
      intro h2
      obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 h2
      have ha' := (Finset.mem_filter.1 ha).2
      have hc' := (Finset.mem_filter.1 hc).2
      have hsub' : Y.J y ⊆ univ.filter fun j : Fin 5 => rev (y, j) ∈ S := by
        intro j hj
        by_cases hja : j = a
        · rw [hja] at hj ⊢
          exact erase_subset_out hS hc' (Finset.mem_erase.2 ⟨hac, hj⟩)
        · exact erase_subset_out hS ha' (Finset.mem_erase.2 ⟨hja, hj⟩)
      have h3 : Y.d y ≤ outCount S y := Finset.card_le_card hsub'
      omega
    omega
  -- the points with an arrival outside `S` are closed under the lines of the shape
  have hW' : ∀ y, 0 < Y.d y → ∃ i, (y, i) ∈ Y.arr ∧ (y, i) ∉ S := by
    intro y hy
    refine reach_met (fun y => ∃ i, (y, i) ∈ Y.arr ∧ (y, i) ∉ S) ?_ ⟨q.2, hqA, hqS⟩
      (d_pos_of_mem_arr hqA) hy
    rintro x l ⟨i, hiA, hiS⟩ hl
    obtain ⟨-, hin1⟩ := key x i hiA hiS
    obtain ⟨i', hi'⟩ : ∃ i', (x, i') ∈ S := by
      obtain ⟨i', hi'⟩ := Finset.card_pos.1 (show 0 < inCount S x by omega)
      exact ⟨i', (Finset.mem_filter.1 hi').2⟩
    have hi'i : i' ≠ i := by
      rintro rfl
      exact hiS hi'
    have hdepi : rev (x, i) ∈ S :=
      hS.2 _ hi' _ ⟨hS.1 hi', mem_arr.1 hiA, hi'i.symm, rfl⟩
    by_cases hli : l = i
    · rw [hli]
      have hip : i ∈ Y.J (step x i) := mem_J_step.2 (mem_arr.1 hiA)
      obtain ⟨l', hl', hl'i⟩ := Finset.exists_mem_ne (Y.two_le_d (Finset.card_pos.2 ⟨i, hip⟩)) i
      refine ⟨l', mem_arr.2 hl', fun hS' => hiS ?_⟩
      have hn : Y.Next (step x i, l') (x, i) := ⟨mem_arr.2 hl', hip, hl'i.symm, (step_step x i).symm⟩
      exact hS.2 _ hS' _ hn
    · refine ⟨l, mem_arr.2 (mem_J_step.2 hl), fun hS' => ?_⟩
      have h2 : 2 ≤ outCount S x := by
        apply Finset.one_lt_card.2
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdepi⟩, l,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩, Ne.symm hli⟩
      have := inCount_eq_outCount hS x
      omega
  obtain ⟨x, hx3⟩ := hY
  have hx : 0 < Y.d x := by omega
  obtain ⟨i, hiA, hiS⟩ := hW' x hx
  have := (key x i hiA hiS).1
  omega

/-- **On a branched shape every arrival is reached from every arrival.** -/
theorem reach_of_branched (hY : Y.Branched) {b b' : Flag} (hb : b ∈ Y.arr) (hb' : b' ∈ Y.arr) :
    Relation.TransGen Y.Next b b' := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Flag, S = Y.arr.filter fun c => Relation.TransGen Y.Next b c :=
    ⟨_, rfl⟩
  have hmem : ∀ c, c ∈ S ↔ c ∈ Y.arr ∧ Relation.TransGen Y.Next b c := fun c => by
    rw [hSdef, Finset.mem_filter]
  have hS : Y.Closed S := by
    refine ⟨fun c hc => ((hmem c).1 hc).1, fun c hc c' hcc' => ?_⟩
    exact (hmem c').2 ⟨next_mem_arr hcc', ((hmem c).1 hc).2.tail hcc'⟩
  have hne : S.Nonempty := by
    obtain ⟨c, hc⟩ := exists_next hb
    exact ⟨c, (hmem c).2 ⟨next_mem_arr hc, Relation.TransGen.single hc⟩⟩
  have hSA := closed_eq_arr hY hS hne
  have : b' ∈ S := by rw [hSA]; exact hb'
  exact ((hmem b').1 this).2

/-- A set of arrivals that contains every arrival leading to one of its arrivals is all the arrivals
(on a branched shape). -/
theorem pred_closed_eq_arr (hY : Y.Branched) {S : Finset Flag} (hS : S ⊆ Y.arr) (hne : S.Nonempty)
    (hpred : ∀ b' ∈ S, ∀ b, Y.Next b b' → b ∈ S) : S = Y.arr := by
  by_contra hSA
  have hT : (Y.arr \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
    exact fun h => hSA (Finset.Subset.antisymm hS h)
  have hTc : Y.Closed (Y.arr \ S) := by
    refine ⟨fun c hc => (Finset.mem_sdiff.1 hc).1, fun c hc c' hcc' => ?_⟩
    rw [Finset.mem_sdiff] at hc ⊢
    exact ⟨next_mem_arr hcc', fun hc'S => hc.2 (hpred c' hc'S c hcc')⟩
  have h := closed_eq_arr hY hTc hT
  obtain ⟨s, hs⟩ := hne
  have : s ∈ Y.arr \ S := by rw [h]; exact hS hs
  exact (Finset.mem_sdiff.1 this).2 hs

theorem irr_arr (hY : Y.Branched) :
    ∀ S ⊆ Y.arr, S.Nonempty → (∀ j ∈ S, ∀ i ∈ Y.arr, 0 < Y.walk i j → i ∈ S) → S = Y.arr := by
  intro S hSA hne hcl
  exact closed_eq_arr hY
    ⟨hSA, fun b hb b' hbb' => hcl b hb b' (next_mem_arr hbb') (walk_pos_iff.2 hbb')⟩ hne

end ClosedShape

/-! ## The maximum principle and the first passage -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜]

omit [DecidableEq ι] in
/-- **The maximum principle.** Let `P ≥ 0` (`P i j`: the weight of `i` after `j`) and `π > 0` on a finite
set `A` with `Σ_j P i j π j = π i`, and let every nonempty subset of `A` that contains whatever follows its
elements be `A`. Then every `u` with `Σ_j P i j u j = u i` on `A` is a multiple of `π`. -/
theorem fixed_eq_smul (A : Finset ι) (P : ι → ι → 𝕜) (π : ι → 𝕜) (hP : ∀ i j, 0 ≤ P i j)
    (hπ : ∀ i ∈ A, 0 < π i) (hπP : ∀ i ∈ A, ∑ j ∈ A, P i j * π j = π i)
    (hirr : ∀ S ⊆ A, S.Nonempty → (∀ j ∈ S, ∀ i ∈ A, 0 < P i j → i ∈ S) → S = A)
    (u : ι → 𝕜) (hu : ∀ i ∈ A, ∑ j ∈ A, P i j * u j = u i) :
    ∃ c : 𝕜, ∀ i ∈ A, u i = c * π i := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · refine ⟨0, fun i hi => ?_⟩
    rw [hA] at hi
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image A (fun i => u i / π i) hA
  -- every `j` that leads to a maximum is a maximum
  have hpred : ∀ i ∈ A, u i / π i = u i0 / π i0 → ∀ j ∈ A, 0 < P i j → u j / π j = u i0 / π i0 := by
    intro i hi hiM j hj hPij
    have hterm : ∀ k ∈ A, P i k * π k * (u i0 / π i0 - u k / π k) =
        u i0 / π i0 * (P i k * π k) - P i k * u k := by
      intro k hk
      have hk' : π k ≠ 0 := (hπ k hk).ne'
      field_simp
    have hsum : ∑ k ∈ A, P i k * π k * (u i0 / π i0 - u k / π k) = 0 := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hπP i hi, hu i hi,
        ← hiM]
      have hi' : π i ≠ 0 := (hπ i hi).ne'
      field_simp
      ring
    have hnn : ∀ k ∈ A, 0 ≤ P i k * π k * (u i0 / π i0 - u k / π k) := fun k hk =>
      mul_nonneg (mul_nonneg (hP i k) (hπ k hk).le) (sub_nonneg.2 (hmax k hk))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j hj
    have hpos : 0 < P i j * π j := mul_pos hPij (hπ j hj)
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hpos.ne'
    · linarith
  -- the other elements are closed under what follows them, hence there are none
  have hS : A.filter (fun i => u i / π i ≠ u i0 / π i0) = ∅ := by
    by_contra hne
    have hSne := Finset.nonempty_iff_ne_empty.2 hne
    have hcl : ∀ j ∈ A.filter (fun i => u i / π i ≠ u i0 / π i0), ∀ i ∈ A, 0 < P i j →
        i ∈ A.filter (fun i => u i / π i ≠ u i0 / π i0) := by
      intro j hj i hi hPij
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hi, fun hiM => hj.2 (hpred i hi hiM j hj.1 hPij)⟩
    have hall := hirr _ (Finset.filter_subset _ _) hSne hcl
    have : i0 ∈ A.filter (fun i => u i / π i ≠ u i0 / π i0) := by rw [hall]; exact hi0
    exact (Finset.mem_filter.1 this).2 rfl
  refine ⟨u i0 / π i0, fun i hi => ?_⟩
  have hiM : u i / π i = u i0 / π i0 := by
    by_contra h
    have : i ∈ A.filter (fun i => u i / π i ≠ u i0 / π i0) := Finset.mem_filter.2 ⟨hi, h⟩
    rw [hS] at this
    exact Finset.notMem_empty i this
  have hi' : π i ≠ 0 := (hπ i hi).ne'
  rw [← hiM]
  field_simp

/-- **The first passage.** If moreover the columns of `P` add up to one on `A`, and `v` solves the
equations of first passage to `e`, `v t = P t e + Σ_{s ≠ e} P t s v s` for `t ≠ e` (the mean number of
occurrences of `t` between two occurrences of `e`), then `v t = π t / π e`. -/
theorem firstPassage_eq (A : Finset ι) (P : ι → ι → 𝕜) (π : ι → 𝕜) (hP : ∀ i j, 0 ≤ P i j)
    (hπ : ∀ i ∈ A, 0 < π i) (hπP : ∀ i ∈ A, ∑ j ∈ A, P i j * π j = π i)
    (hirr : ∀ S ⊆ A, S.Nonempty → (∀ j ∈ S, ∀ i ∈ A, 0 < P i j → i ∈ S) → S = A)
    (hcol : ∀ j ∈ A, ∑ i ∈ A, P i j = 1) {e : ι} (he : e ∈ A) (v : ι → 𝕜)
    (hv : ∀ t ∈ A, t ≠ e → v t = P t e + ∑ s ∈ A.erase e, P t s * v s) :
    ∀ t ∈ A, t ≠ e → v t = π t / π e := by
  obtain ⟨u, hu_e, hu_ne⟩ : ∃ u : ι → 𝕜, u e = 1 ∧ ∀ t, t ≠ e → u t = v t :=
    ⟨fun t => if t = e then 1 else v t, by simp, fun t ht => by simp [ht]⟩
  have hsplit : ∀ t, ∑ s ∈ A, P t s * u s = P t e + ∑ s ∈ A.erase e, P t s * v s := by
    intro t
    rw [← Finset.add_sum_erase A _ he, hu_e, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun s hs => by rw [hu_ne s (Finset.ne_of_mem_erase hs)]
  have hfix_ne : ∀ t ∈ A, t ≠ e → ∑ s ∈ A, P t s * u s = u t := by
    intro t ht hte
    rw [hsplit t, hu_ne t hte, hv t ht hte]
  have hfix_e : ∑ s ∈ A, P e s * u s = u e := by
    have htot : ∑ t ∈ A, ∑ s ∈ A, P t s * u s = ∑ s ∈ A, u s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.sum_mul, hcol s hs, one_mul]
    have e1 := Finset.add_sum_erase A (fun t => ∑ s ∈ A, P t s * u s) he
    have e2 := Finset.add_sum_erase A u he
    have hrest : ∑ t ∈ A.erase e, ∑ s ∈ A, P t s * u s = ∑ t ∈ A.erase e, u t :=
      Finset.sum_congr rfl fun t ht =>
        hfix_ne t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
    rw [hrest] at e1
    linarith
  have hfix : ∀ t ∈ A, ∑ s ∈ A, P t s * u s = u t := fun t ht => by
    by_cases hte : t = e
    · rw [hte]; exact hfix_e
    · exact hfix_ne t ht hte
  obtain ⟨c, hc⟩ := fixed_eq_smul A P π hP hπ hπP hirr u hfix
  have he' : π e ≠ 0 := (hπ e he).ne'
  have hce : c = 1 / π e := by
    have h1 := hc e he
    rw [hu_e] at h1
    rw [eq_div_iff he']
    linarith
  intro t ht hte
  have h2 := hc t ht
  rw [hu_ne t hte] at h2
  rw [h2, hce]
  ring

end General

namespace ClosedShape

variable {Y : ClosedShape}

/-! ## The stationary frequencies -/

variable (Y) in
/-- The stationary frequency of an arrival: `1/(2m)`. -/
def arrivalFreq : ℚ := 1 / (2 * (Y.m : ℚ))

/-- **The stationary frequency of an arrival.** The frequency `1/(2m)` is carried into itself by the walk
and adds up to one over the `2m` arrivals. -/
theorem arrival_stationary :
    (∀ b ∈ Y.arr, ∑ b' ∈ Y.arr, Y.walk b b' * Y.arrivalFreq = Y.arrivalFreq) ∧
      ∑ b ∈ Y.arr, Y.arrivalFreq = 1 := by
  have hm : (Y.m : ℚ) ≠ 0 := by exact_mod_cast m_pos.ne'
  refine ⟨fun _ hb => ?_, ?_⟩
  · rw [← Finset.sum_mul, walk_row_sum_arr hb, one_mul]
  · rw [Finset.sum_const, card_arr, nsmul_eq_mul, arrivalFreq]
    push_cast
    field_simp

/-- **On a branched shape it is the only one.** -/
theorem arrival_stationary_unique (hY : Y.Branched) (ρ : Flag → ℚ)
    (hρ : ∀ b ∈ Y.arr, ∑ b' ∈ Y.arr, Y.walk b b' * ρ b' = ρ b) (hsum : ∑ b ∈ Y.arr, ρ b = 1) :
    ∀ b ∈ Y.arr, ρ b = Y.arrivalFreq := by
  obtain ⟨c, hc⟩ := fixed_eq_smul Y.arr Y.walk (fun _ => (1 : ℚ)) walk_nonneg (fun _ _ => one_pos)
    (fun i hi => by simp only [mul_one]; exact walk_row_sum_arr hi) (irr_arr hY) ρ hρ
  have hm : (Y.m : ℚ) ≠ 0 := by exact_mod_cast m_pos.ne'
  have hsum' : ∑ b ∈ Y.arr, ρ b = c * (2 * Y.m) := by
    rw [Finset.sum_congr rfl (fun b hb => (hc b hb).trans (mul_one c)), Finset.sum_const, card_arr,
      nsmul_eq_mul]
    push_cast
    ring
  intro b hb
  rw [(hc b hb).trans (mul_one c), arrivalFreq]
  rw [hsum'] at hsum
  field_simp
  linarith

/-! ### The turns of a shape -/

variable (Y) in
/-- The turns of the shape: an arrival followed by a departure along another line of the shape. -/
def turns : Finset RestEnergy.Turn := univ.filter fun τ => τ.1.1 ∈ Y.arr ∧ τ.1.2 ∈ Y.J τ.1.1.1

variable (Y) in
open Classical in
/-- The walk on the turns: a turn is followed by each turn of the shape that starts where it leads, with the
probability `1/(d - 1)`. `turnWalk τ' τ` is the probability of `τ'` after `τ`. -/
noncomputable def turnWalk (τ' τ : RestEnergy.Turn) : ℚ :=
  if τ ∈ Y.turns ∧ τ' ∈ Y.turns ∧ τ'.1.1 = τ.target then 1 / ((Y.d τ'.1.1.1 : ℚ) - 1) else 0

variable (Y) in
/-- The stationary frequency of a turn at `x`: `1/(2m(d x - 1))`. -/
def turnFreq (τ : RestEnergy.Turn) : ℚ := 1 / (2 * (Y.m : ℚ) * ((Y.d τ.1.1.1 : ℚ) - 1))

theorem mem_turns {τ : RestEnergy.Turn} : τ ∈ Y.turns ↔ τ.1.1 ∈ Y.arr ∧ τ.1.2 ∈ Y.J τ.1.1.1 := by
  simp only [turns, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_turns_iff_next {τ : RestEnergy.Turn} : τ ∈ Y.turns ↔ Y.Next τ.1.1 τ.target := by
  rw [mem_turns]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, τ.2, rfl⟩
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h1, h2⟩

theorem target_mem_arr {τ : RestEnergy.Turn} (hτ : τ ∈ Y.turns) : τ.target ∈ Y.arr :=
  next_mem_arr (mem_turns_iff_next.1 hτ)

/-- A sum over the turns of the shape, as a sum over its arrivals and the departures from each. -/
theorem sum_turns (F : Flag → Fin 5 → ℚ) :
    ∑ τ ∈ Y.turns, F τ.1.1 τ.1.2 = ∑ a ∈ Y.arr, ∑ h ∈ (Y.J a.1).erase a.2, F a h := by
  rw [turns, Finset.sum_filter,
    RestEnergy.sum_turn (fun (a : Flag) (s : Fin 5) => if a ∈ Y.arr ∧ s ∈ Y.J a.1 then F a s else 0),
    sum_finset_eq_ite Y.arr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_finset_eq_ite ((Y.J a.1).erase a.2)]
  by_cases ha : a ∈ Y.arr
  · rw [ite_eq_left ha]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ (Y.J a.1).erase a.2
    · have h1 : s ≠ a.2 := (Finset.mem_erase.1 hs).1
      have h2 : a ∈ Y.arr ∧ s ∈ Y.J a.1 := ⟨ha, (Finset.mem_erase.1 hs).2⟩
      rw [ite_eq_left hs, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hs]
      by_cases hs2 : s ≠ a.2
      · have h2 : ¬ (a ∈ Y.arr ∧ s ∈ Y.J a.1) := fun h => hs (Finset.mem_erase.2 ⟨hs2, h.2⟩)
        rw [ite_eq_left hs2, ite_eq_right h2]
      · rw [ite_eq_right hs2]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs2 : s ≠ a.2
    · have h2 : ¬ (a ∈ Y.arr ∧ s ∈ Y.J a.1) := fun h => ha h.1
      rw [ite_eq_left hs2, ite_eq_right h2]
    · rw [ite_eq_right hs2]

/-- A constant summed over the departures from an arrival. -/
theorem sum_dep_const {a : Flag} (ha : a ∈ Y.arr) (c : ℚ) :
    ∑ _h ∈ (Y.J a.1).erase a.2, c = ((Y.d a.1 : ℚ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (mem_arr.1 ha), nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ (Y.J a.1).card from d_pos_of_mem_arr ha), Nat.cast_one]
  rfl

/-- A sum over the arrivals, point by point. -/
theorem sum_arr (F : Flag → ℚ) : ∑ b ∈ Y.arr, F b = ∑ x, ∑ i ∈ Y.J x, F (x, i) := by
  rw [sum_finset_eq_ite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_finset_eq_ite (Y.J x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Y.J x
  · have hA : (x, i) ∈ Y.arr := mem_arr.2 hi
    rw [ite_eq_left hA, ite_eq_left hi]
  · have hA : (x, i) ∉ Y.arr := fun h => hi (mem_arr.1 h)
    rw [ite_eq_right hA, ite_eq_right hi]

/-- The turns that lead to the arrival `a'`, weighted by a function of the arrival where they start. -/
theorem sum_turns_into (a' : Flag) (F : Flag → ℚ) :
    ∑ τ ∈ Y.turns, (if τ.target = a' then F τ.1.1 else 0) = ∑ b, (if Y.Next b a' then F b else 0) := by
  have h1 : ∀ τ ∈ Y.turns, (if τ.target = a' then F τ.1.1 else 0) =
      (fun (b : Flag) (h : Fin 5) => if (step b.1 h, h) = a' then F b else 0) τ.1.1 τ.1.2 :=
    fun τ _ => rfl
  rw [Finset.sum_congr rfl h1,
    sum_turns (fun (b : Flag) (h : Fin 5) => if (step b.1 h, h) = a' then F b else 0),
    sum_finset_eq_ite Y.arr]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ Y.arr
  · rw [ite_eq_left hb]
    by_cases hn : Y.Next b a'
    · rw [ite_eq_left hn]
      obtain ⟨-, h1', h2', h3'⟩ := hn
      rw [Finset.sum_eq_single_of_mem a'.2 (Finset.mem_erase.2 ⟨h2', h1'⟩)]
      · have hc : (step b.1 a'.2, a'.2) = a' := Prod.ext h3'.symm rfl
        rw [ite_eq_left hc]
      · intro h _ hh
        have hc : ¬ (step b.1 h, h) = a' := fun he => hh (congrArg Prod.snd he)
        rw [ite_eq_right hc]
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hc : ¬ (step b.1 h, h) = a' := by
        intro he
        apply hn
        rw [← he]
        exact ⟨hb, (Finset.mem_erase.1 hh).2, (Finset.mem_erase.1 hh).1, rfl⟩
      rw [ite_eq_right hc]
  · have hn : ¬ Y.Next b a' := fun hn => hb (Next.mem_arr hn)
    rw [ite_eq_right hb, ite_eq_right hn]

theorem turnWalk_nonneg (τ' τ : RestEnergy.Turn) : 0 ≤ Y.turnWalk τ' τ := by
  unfold turnWalk
  split_ifs with h
  · exact (one_div_pos.2 (d_sub_one_pos (d_pos_of_mem_arr (mem_turns.1 h.2.1).1))).le
  · exact le_refl 0

theorem turnWalk_pos {τ τ' : RestEnergy.Turn} (hτ : τ ∈ Y.turns) (hτ' : τ' ∈ Y.turns)
    (h : τ'.1.1 = τ.target) : 0 < Y.turnWalk τ' τ := by
  unfold turnWalk
  rw [ite_eq_left (And.intro hτ (And.intro hτ' h))]
  exact one_div_pos.2 (d_sub_one_pos (d_pos_of_mem_arr (mem_turns.1 hτ').1))

theorem turnFreq_pos {τ : RestEnergy.Turn} (hτ : τ ∈ Y.turns) : 0 < Y.turnFreq τ := by
  unfold turnFreq
  have h1 := d_sub_one_pos (d_pos_of_mem_arr (mem_turns.1 hτ).1)
  have h2 : (0 : ℚ) < Y.m := by exact_mod_cast m_pos
  exact one_div_pos.2 (mul_pos (mul_pos two_pos h2) h1)

/-- The columns of the walk on the turns add up to one. -/
theorem turnWalk_col_sum {τ : RestEnergy.Turn} (hτ : τ ∈ Y.turns) :
    ∑ τ' ∈ Y.turns, Y.turnWalk τ' τ = 1 := by
  have h1 : ∀ τ' ∈ Y.turns, Y.turnWalk τ' τ =
      (fun (a : Flag) (_ : Fin 5) => if a = τ.target then 1 / ((Y.d a.1 : ℚ) - 1) else 0) τ'.1.1 τ'.1.2 := by
    intro τ' hτ'
    show Y.turnWalk τ' τ = if τ'.1.1 = τ.target then 1 / ((Y.d τ'.1.1.1 : ℚ) - 1) else 0
    unfold turnWalk
    by_cases h : τ'.1.1 = τ.target
    · rw [ite_eq_left (And.intro hτ (And.intro hτ' h)), ite_eq_left h]
    · have h' : ¬ (τ ∈ Y.turns ∧ τ' ∈ Y.turns ∧ τ'.1.1 = τ.target) := fun h' => h h'.2.2
      rw [ite_eq_right h', ite_eq_right h]
  have ht := target_mem_arr hτ
  rw [Finset.sum_congr rfl h1,
    sum_turns (fun (a : Flag) (_ : Fin 5) => if a = τ.target then 1 / ((Y.d a.1 : ℚ) - 1) else 0),
    Finset.sum_eq_single_of_mem τ.target ht (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right hb)]
  have h2 : ∀ x ∈ (Y.J τ.target.1).erase τ.target.2,
      (fun (a : Flag) (_ : Fin 5) => if a = τ.target then 1 / ((Y.d a.1 : ℚ) - 1) else 0) τ.target x =
        1 / ((Y.d τ.target.1 : ℚ) - 1) := fun _ _ => ite_eq_left rfl
  rw [Finset.sum_congr rfl h2, sum_dep_const ht]
  exact mul_one_div_cancel (d_sub_one_pos (d_pos_of_mem_arr ht)).ne'

/-- **The stationary frequency of a turn.** The frequency `1/(2m(d - 1))` of a turn at a point with `d`
lines is carried into itself by the walk on the turns and adds up to one. -/
theorem turn_stationary :
    (∀ τ' ∈ Y.turns, ∑ τ ∈ Y.turns, Y.turnWalk τ' τ * Y.turnFreq τ = Y.turnFreq τ') ∧
      ∑ τ ∈ Y.turns, Y.turnFreq τ = 1 := by
  have hm : (Y.m : ℚ) ≠ 0 := by exact_mod_cast m_pos.ne'
  refine ⟨fun τ' hτ' => ?_, ?_⟩
  · have hτ'A := (mem_turns.1 hτ').1
    have h1 : ∀ τ ∈ Y.turns, Y.turnWalk τ' τ * Y.turnFreq τ =
        1 / ((Y.d τ'.1.1.1 : ℚ) - 1) *
          (if τ.target = τ'.1.1 then 1 / (2 * (Y.m : ℚ) * ((Y.d τ.1.1.1 : ℚ) - 1)) else 0) := by
      intro τ hτ
      unfold turnWalk turnFreq
      by_cases h : τ.target = τ'.1.1
      · rw [ite_eq_left (And.intro hτ (And.intro hτ' h.symm)), ite_eq_left h]
      · have h' : ¬ (τ ∈ Y.turns ∧ τ' ∈ Y.turns ∧ τ'.1.1 = τ.target) := fun h' => h h'.2.2.symm
        rw [ite_eq_right h', ite_eq_right h]
        ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      sum_turns_into τ'.1.1 (fun b => 1 / (2 * (Y.m : ℚ) * ((Y.d b.1 : ℚ) - 1)))]
    have h2 : ∀ b : Flag, (if Y.Next b τ'.1.1 then 1 / (2 * (Y.m : ℚ) * ((Y.d b.1 : ℚ) - 1)) else 0) =
        (1 / (2 * (Y.m : ℚ))) * Y.walk τ'.1.1 b := by
      intro b
      by_cases h : Y.Next b τ'.1.1
      · rw [ite_eq_left h, walk_of_next h, one_div_mul_one_div]
      · rw [ite_eq_right h, walk_of_not_next h, mul_zero]
    rw [Finset.sum_congr rfl (fun b _ => h2 b), ← Finset.mul_sum, walk_row_sum hτ'A, turnFreq, mul_one,
      one_div_mul_one_div, mul_comm ((Y.d τ'.1.1.1 : ℚ) - 1)]
  · have h1 : ∀ τ ∈ Y.turns, Y.turnFreq τ =
        (fun (a : Flag) (_ : Fin 5) => 1 / (2 * (Y.m : ℚ) * ((Y.d a.1 : ℚ) - 1))) τ.1.1 τ.1.2 :=
      fun τ _ => rfl
    rw [Finset.sum_congr rfl h1,
      sum_turns (fun (a : Flag) (_ : Fin 5) => 1 / (2 * (Y.m : ℚ) * ((Y.d a.1 : ℚ) - 1)))]
    have h2 : ∀ a ∈ Y.arr, ∑ _h ∈ (Y.J a.1).erase a.2, 1 / (2 * (Y.m : ℚ) * ((Y.d a.1 : ℚ) - 1)) =
        1 / (2 * (Y.m : ℚ)) := by
      intro a ha
      rw [sum_dep_const ha]
      have := (d_sub_one_pos (d_pos_of_mem_arr ha)).ne'
      field_simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, card_arr, nsmul_eq_mul]
    push_cast
    field_simp

/-- The walk on the turns of a branched shape: a nonempty set of turns that contains whatever follows its
turns is all the turns. -/
theorem irr_turns (hY : Y.Branched) :
    ∀ S ⊆ Y.turns, S.Nonempty → (∀ j ∈ S, ∀ i ∈ Y.turns, 0 < Y.turnWalk i j → i ∈ S) →
      S = Y.turns := by
  intro S hST hne hcl
  have hT : Y.Closed (S.image RestEnergy.Turn.target) := by
    refine ⟨fun a ha => ?_, fun a ha a' haa' => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 ha
      exact target_mem_arr (hST hσ)
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨-, h1, h2, h3⟩ := haa'
      have hτ : (⟨(σ.target, a'.2), h2⟩ : RestEnergy.Turn) ∈ Y.turns :=
        mem_turns.2 ⟨target_mem_arr (hST hσ), h1⟩
      have hτS : (⟨(σ.target, a'.2), h2⟩ : RestEnergy.Turn) ∈ S :=
        hcl σ hσ _ hτ (turnWalk_pos (hST hσ) hτ rfl)
      exact Finset.mem_image.2 ⟨_, hτS, Prod.ext h3.symm rfl⟩
  have hTA := closed_eq_arr hY hT (hne.image _)
  apply Finset.Subset.antisymm hST
  intro τ hτ
  have : τ.1.1 ∈ S.image RestEnergy.Turn.target := by rw [hTA]; exact (mem_turns.1 hτ).1
  obtain ⟨σ, hσ, hστ⟩ := Finset.mem_image.1 this
  exact hcl σ hσ τ hτ (turnWalk_pos (hST hσ) hτ hστ.symm)

/-- **On a branched shape the stationary frequency of the turns is the only one.** -/
theorem turn_stationary_unique (hY : Y.Branched) (w : RestEnergy.Turn → ℚ)
    (hw : ∀ τ ∈ Y.turns, ∑ σ ∈ Y.turns, Y.turnWalk τ σ * w σ = w τ) (hsum : ∑ τ ∈ Y.turns, w τ = 1) :
    ∀ τ ∈ Y.turns, w τ = Y.turnFreq τ := by
  obtain ⟨c, hc⟩ := fixed_eq_smul Y.turns Y.turnWalk Y.turnFreq turnWalk_nonneg
    (fun τ hτ => turnFreq_pos hτ) turn_stationary.1 (irr_turns hY) w hw
  have hc1 : c = 1 := by
    have h : ∑ τ ∈ Y.turns, w τ = c * ∑ τ ∈ Y.turns, Y.turnFreq τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hc
    rw [hsum, turn_stationary.2, mul_one] at h
    exact h.symm
  intro τ hτ
  rw [hc τ hτ, hc1, one_mul]

/-- **Mean visits between two occurrences of a turn.** On a branched shape, if `v` solves the equations of
first passage to the turn `e` at `o` (`v τ` is the mean number of occurrences of `τ ≠ e` between two
occurrences of `e`), a turn at `x` occurs `(d o - 1)/(d x - 1)` times. -/
theorem mean_visits (hY : Y.Branched) {e : RestEnergy.Turn} (he : e ∈ Y.turns) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ ∈ Y.turns, τ ≠ e → v τ = Y.turnWalk τ e + ∑ σ ∈ Y.turns.erase e, Y.turnWalk τ σ * v σ) :
    ∀ τ ∈ Y.turns, τ ≠ e → v τ = ((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d τ.1.1.1 : ℚ) - 1) := by
  intro τ hτ hτe
  have h := firstPassage_eq Y.turns Y.turnWalk Y.turnFreq turnWalk_nonneg
    (fun σ hσ => turnFreq_pos hσ) turn_stationary.1 (irr_turns hY) (fun σ hσ => turnWalk_col_sum hσ)
    he v hv τ hτ hτe
  rw [h, turnFreq, turnFreq]
  have h1 := (d_sub_one_pos (d_pos_of_mem_arr (mem_turns.1 hτ).1)).ne'
  have h2 := (d_sub_one_pos (d_pos_of_mem_arr (mem_turns.1 he).1)).ne'
  have hm : (Y.m : ℚ) ≠ 0 := by exact_mod_cast m_pos.ne'
  field_simp

/-- **Every arrival `d o - 1` times.** Between two occurrences of a turn at `o`, the turns that start at an
arrival `a` occur `d o - 1` times on average (the turn `e` itself counted once). -/
theorem mean_arrival_visits (hY : Y.Branched) {e : RestEnergy.Turn} (he : e ∈ Y.turns)
    (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ ∈ Y.turns, τ ≠ e → v τ = Y.turnWalk τ e + ∑ σ ∈ Y.turns.erase e, Y.turnWalk τ σ * v σ)
    {a : Flag} (ha : a ∈ Y.arr) :
    ∑ τ ∈ Y.turns, (if τ.1.1 = a then (if τ = e then 1 else v τ) else 0) = (Y.d e.1.1.1 : ℚ) - 1 := by
  have hval : ∀ τ ∈ Y.turns, (if τ.1.1 = a then (if τ = e then 1 else v τ) else 0) =
      (fun (b : Flag) (_ : Fin 5) => if b = a then
        ((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d b.1 : ℚ) - 1) else 0) τ.1.1 τ.1.2 := by
    intro τ hτ
    show _ = if τ.1.1 = a then ((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d τ.1.1.1 : ℚ) - 1) else 0
    by_cases hτa : τ.1.1 = a
    · rw [ite_eq_left hτa, ite_eq_left hτa]
      by_cases hτe : τ = e
      · rw [ite_eq_left hτe, hτe]
        have := (d_sub_one_pos (d_pos_of_mem_arr (mem_turns.1 he).1)).ne'
        field_simp
      · rw [ite_eq_right hτe, mean_visits hY he v hv τ hτ hτe]
    · rw [ite_eq_right hτa, ite_eq_right hτa]
  rw [Finset.sum_congr rfl hval,
    sum_turns (fun (b : Flag) (_ : Fin 5) => if b = a then
      ((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d b.1 : ℚ) - 1) else 0),
    Finset.sum_eq_single_of_mem a ha (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right hb)]
  have h2 : ∀ x ∈ (Y.J a.1).erase a.2,
      (fun (b : Flag) (_ : Fin 5) => if b = a then
        ((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d b.1 : ℚ) - 1) else 0) a x =
        ((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d a.1 : ℚ) - 1) := fun _ _ => ite_eq_left rfl
  rw [Finset.sum_congr rfl h2, sum_dep_const ha]
  have := (d_sub_one_pos (d_pos_of_mem_arr ha)).ne'
  field_simp

/-! ### On the whole: the library's walk on the eighty arcs and on the `320` turns -/

theorem whole_turns : whole.turns = univ := by
  ext τ
  simp only [Finset.mem_univ, iff_true]
  exact mem_turns.2 ⟨whole_mem_arr _, by rw [whole_J]; exact Finset.mem_univ _⟩

theorem whole_next_iff {b b' : Flag} :
    whole.Next b b' ↔ b'.2 ≠ b.2 ∧ b'.1.1 = symmDiff b.1.1 (g b'.2) := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨h1, congrArg Subtype.val h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨whole_mem_arr b, by rw [whole_J]; exact Finset.mem_univ _, h1, Subtype.ext h2⟩

/-- On the whole the walk on the arrivals is `B/4`. -/
theorem whole_walk (b' b : Flag) : whole.walk b' b = (B b' b : ℚ) / 4 := by
  by_cases h : whole.Next b b'
  · rw [walk_of_next h, whole_d]
    have hB : B b' b = 1 := by
      simp only [B, Matrix.of_apply]
      rw [ite_eq_left (whole_next_iff.1 h)]
    rw [hB]
    norm_num
  · rw [walk_of_not_next h]
    have hB : B b' b = 0 := by
      simp only [B, Matrix.of_apply]
      rw [ite_eq_right (fun h' => h (whole_next_iff.2 h'))]
    rw [hB]
    norm_num

/-- On the whole the walk on the turns is the library's walk on the turns. -/
theorem whole_turnWalk (τ' τ : RestEnergy.Turn) : whole.turnWalk τ' τ = RestEnergy.turnWalk τ' τ := by
  have hτ : τ ∈ whole.turns := by rw [whole_turns]; exact Finset.mem_univ τ
  have hτ' : τ' ∈ whole.turns := by rw [whole_turns]; exact Finset.mem_univ τ'
  simp only [RestEnergy.turnWalk, Matrix.of_apply]
  unfold turnWalk
  by_cases h : τ'.1.1 = τ.target
  · rw [ite_eq_left (And.intro hτ (And.intro hτ' h)), ite_eq_left h, whole_d]
    norm_num
  · have h' : ¬ (τ ∈ whole.turns ∧ τ' ∈ whole.turns ∧ τ'.1.1 = τ.target) := fun h' => h h'.2.2
    rw [ite_eq_right h', ite_eq_right h]

/-- **On the whole, the mean visits are `RestEnergy.mean_visits_eq_one`.** -/
theorem whole_mean_visits_eq_one (e : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ e → v τ = RestEnergy.turnWalk τ e +
      ∑ σ ∈ univ.erase e, RestEnergy.turnWalk τ σ * v σ) :
    ∀ τ, τ ≠ e → v τ = 1 := by
  intro τ hτ
  have he : e ∈ whole.turns := by rw [whole_turns]; exact Finset.mem_univ e
  have hτ' : τ ∈ whole.turns := by rw [whole_turns]; exact Finset.mem_univ τ
  have hv' : ∀ τ ∈ whole.turns, τ ≠ e →
      v τ = whole.turnWalk τ e + ∑ σ ∈ whole.turns.erase e, whole.turnWalk τ σ * v σ := by
    intro τ _ hτe
    rw [whole_turns]
    simp only [whole_turnWalk]
    exact hv τ hτe
  rw [mean_visits whole_branched he v hv' τ hτ' hτ, whole_d, whole_d]
  norm_num

/-- **On the whole, the stationary turns are `1/320`** (the library's `stationary_turns`). -/
theorem whole_stationary_turns (w : RestEnergy.Turn → ℚ)
    (hw : RestEnergy.turnWalk.mulVec w = w) (hsum : ∑ τ, w τ = 1) : ∀ τ, w τ = 1 / 320 := by
  have hw' : ∀ τ ∈ whole.turns, ∑ σ ∈ whole.turns, whole.turnWalk τ σ * w σ = w τ := by
    intro τ _
    rw [whole_turns]
    simp only [whole_turnWalk]
    exact congrFun hw τ
  have hsum' : ∑ τ ∈ whole.turns, w τ = 1 := by rw [whole_turns]; exact hsum
  intro τ
  rw [turn_stationary_unique whole_branched w hw' hsum' τ (by rw [whole_turns]; exact Finset.mem_univ τ),
    turnFreq, whole_m, whole_d]
  norm_num

/-- **On the whole, the stationary arcs are `1/80`** (the library's `stationary_arcs`). -/
theorem whole_stationary_arcs (ρ : Flag → ℝ) (hsum : ∑ x, ρ x = 1)
    (h : ∀ y, ρ y = (1 / 4) * ∑ x, (B x y : ℝ) * ρ x) : ∀ x, ρ x = 1 / 80 := by
  have hP : ∀ i j : Flag, (0 : ℝ) ≤ (B j i : ℝ) / 4 := fun i j => by positivity
  have hcol : ∀ i ∈ (univ : Finset Flag), ∑ j ∈ (univ : Finset Flag), (B j i : ℝ) / 4 * 1 = 1 := by
    intro i _
    have h4 : ∑ j, (B j i : ℝ) = 4 := by exact_mod_cast column_sums i
    simp only [mul_one]
    rw [← Finset.sum_div, h4]
    norm_num
  have hirr : ∀ S ⊆ (univ : Finset Flag), S.Nonempty →
      (∀ j ∈ S, ∀ i ∈ (univ : Finset Flag), 0 < (B j i : ℝ) / 4 → i ∈ S) → S = univ := by
    intro S _ hne hcl
    have hS : S ⊆ whole.arr := by rw [whole_arr]; exact Finset.subset_univ S
    have := pred_closed_eq_arr whole_branched hS hne (fun b' hb' b hbb' => by
      refine hcl b' hb' b (Finset.mem_univ b) ?_
      have hB : B b' b = 1 := by
        simp only [B, Matrix.of_apply]
        rw [ite_eq_left (whole_next_iff.1 hbb')]
      rw [hB]
      norm_num)
    rwa [whole_arr] at this
  obtain ⟨c, hc⟩ := fixed_eq_smul (univ : Finset Flag) (fun i j => (B j i : ℝ) / 4) (fun _ => (1 : ℝ))
    hP (fun _ _ => one_pos) hcol hirr ρ (fun i _ => by
      rw [h i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        show (B j i : ℝ) / 4 * ρ j = 1 / 4 * ((B j i : ℝ) * ρ j)
        ring)
  have hc80 : c = 1 / 80 := by
    have h1 : ∑ x, ρ x = ∑ _x : Flag, c := Finset.sum_congr rfl fun x _ => (hc x (Finset.mem_univ x)).trans (mul_one c)
    rw [hsum, Finset.sum_const, Finset.card_univ, card_flag, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  intro x
  rw [hc x (Finset.mem_univ x), hc80, mul_one]

/-! ## The comparison count of a turn (specified) and its mean -/

variable (Y) in
/-- The own arrivals of the turn `e = (o, k → h)`: the arrivals of the shape at `o` and the arrival at the
far end of the line `h`. -/
def own (e : RestEnergy.Turn) : Finset Flag := Y.arr.filter fun a => a.1 = e.1.1.1 ∨ a = e.target

variable (Y) in
/-- The targets of `o`: the points one line, or two distinct lines, of the shape at `o` away from `o`. -/
def targets (o : Vtx) : Finset Vtx :=
  (Y.J o).image (step o) ∪
    ((Y.J o ×ˢ Y.J o).filter fun p => p.1 < p.2).image fun p => step (step o p.1) p.2

variable (Y) in
/-- `r(o, h)`: the number of targets of `o` at which the shape has a line `h`. -/
def r (o : Vtx) (h : Fin 5) : ℕ := ((Y.targets o).filter fun x => h ∈ Y.J x).card

variable (Y) in
/-- **The reading of a turn of the walk** (specified). For the turn `e = (o, k → h)`, a turn `τ` that starts
at an arrival other than the own arrivals of `e` reads `d o + 1` (one for each own arrival it is compared
with), and one more when it leaves a target of `o` along `h`. -/
def reading (e τ : RestEnergy.Turn) : ℕ :=
  (if τ.1.1 ∈ Y.own e then 0 else Y.d e.1.1.1 + 1) +
    (if τ.1.1.1 ∈ Y.targets e.1.1.1 ∧ τ.1.2 = e.1.2 then 1 else 0)

variable (Y) in
/-- The closed form `(d o - 1)((d o + 1)(2m - d o - 1) + r(o, h))` of the mean count of `e = (o, k → h)`. -/
def countFormula (e : RestEnergy.Turn) : ℚ :=
  ((Y.d e.1.1.1 : ℚ) - 1) *
    (((Y.d e.1.1.1 : ℚ) + 1) * (2 * (Y.m : ℚ) - Y.d e.1.1.1 - 1) + Y.r e.1.1.1 e.1.2)

theorem not_mem_targets (o : Vtx) : o ∉ Y.targets o := by
  intro h
  rcases Finset.mem_union.1 h with h1 | h1
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
    exact step_ne o i hi
  · obtain ⟨p, hp, hpo⟩ := Finset.mem_image.1 h1
    have hlt := (Finset.mem_filter.1 hp).2
    have : step (step o p.1) p.2 = step (step o p.1) p.1 := hpo.trans (step_step o p.1).symm
    exact (ne_of_lt hlt) (step_label_inj this).symm

theorem reading_self {e : RestEnergy.Turn} (he : e ∈ Y.turns) : Y.reading e e = 0 := by
  have h1 : e.1.1 ∈ Y.own e := Finset.mem_filter.2 ⟨(mem_turns.1 he).1, Or.inl rfl⟩
  have h2 : ¬ (e.1.1.1 ∈ Y.targets e.1.1.1 ∧ e.1.2 = e.1.2) := fun h => not_mem_targets _ h.1
  rw [reading, ite_eq_left h1, ite_eq_right h2]

theorem card_arr_at (o : Vtx) : (Y.arr.filter fun a => a.1 = o).card = Y.d o := by
  have h : (Y.arr.filter fun a => a.1 = o) = (Y.J o).image (fun i => (o, i)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, mem_arr]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨a.2, h2 ▸ h1, Prod.ext h2.symm rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun i j hij => (Prod.mk.inj hij).2)]
  rfl

theorem card_own {e : RestEnergy.Turn} (he : e ∈ Y.turns) : (Y.own e).card = Y.d e.1.1.1 + 1 := by
  have hsplit : Y.own e = (Y.arr.filter fun a => a.1 = e.1.1.1) ∪ {e.target} := by
    ext a
    simp only [own, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, h | h⟩
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr h
    · rintro (⟨ha, h⟩ | h)
      · exact ⟨ha, Or.inl h⟩
      · exact ⟨h ▸ target_mem_arr he, Or.inr h⟩
  have hdisj : Disjoint (Y.arr.filter fun a => a.1 = e.1.1.1) {e.target} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨-, h⟩
    exact step_ne e.1.1.1 e.1.2 h
  rw [hsplit, Finset.card_union_eq_card_add_card.2 hdisj, card_arr_at, Finset.card_singleton]

theorem reading_cast (e τ : RestEnergy.Turn) : (Y.reading e τ : ℚ) =
    (if τ.1.1 ∈ Y.own e then (0 : ℚ) else (Y.d e.1.1.1 : ℚ) + 1) +
      (if τ.1.1.1 ∈ Y.targets e.1.1.1 ∧ τ.1.2 = e.1.2 then (1 : ℚ) else 0) := by
  simp only [reading, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

/-- The part of the mean count that compares the arrivals with the own arrivals. -/
theorem sum_own_part {e : RestEnergy.Turn} (he : e ∈ Y.turns) :
    ∑ τ ∈ Y.turns, (if τ.1.1 ∈ Y.own e then (0 : ℚ) else (Y.d e.1.1.1 : ℚ) + 1) /
        ((Y.d τ.1.1.1 : ℚ) - 1) =
      ((Y.d e.1.1.1 : ℚ) + 1) * (2 * (Y.m : ℚ) - Y.d e.1.1.1 - 1) := by
  rw [sum_turns (fun (a : Flag) (_ : Fin 5) =>
    (if a ∈ Y.own e then (0 : ℚ) else (Y.d e.1.1.1 : ℚ) + 1) / ((Y.d a.1 : ℚ) - 1))]
  have h1 : ∀ a ∈ Y.arr, ∑ _h ∈ (Y.J a.1).erase a.2,
      (if a ∈ Y.own e then (0 : ℚ) else (Y.d e.1.1.1 : ℚ) + 1) / ((Y.d a.1 : ℚ) - 1) =
      if a ∈ Y.own e then 0 else (Y.d e.1.1.1 : ℚ) + 1 := by
    intro a ha
    rw [sum_dep_const ha]
    have := (d_sub_one_pos (d_pos_of_mem_arr ha)).ne'
    field_simp
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ a ∈ Y.arr, (if a ∈ Y.own e then (0 : ℚ) else (Y.d e.1.1.1 : ℚ) + 1) =
      ((Y.d e.1.1.1 : ℚ) + 1) - (if a ∈ Y.own e then (Y.d e.1.1.1 : ℚ) + 1 else 0) := by
    intro a _
    split_ifs <;> ring
  have hsub : Y.own e ⊆ Y.arr := Finset.filter_subset _ _
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_const, card_arr, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hsub, card_own he]
  push_cast
  ring

/-- The part of the mean count that registers a departure along `h` from a target. -/
theorem sum_target_part (e : RestEnergy.Turn) :
    ∑ τ ∈ Y.turns, (if τ.1.1.1 ∈ Y.targets e.1.1.1 ∧ τ.1.2 = e.1.2 then (1 : ℚ) else 0) /
        ((Y.d τ.1.1.1 : ℚ) - 1) = (Y.r e.1.1.1 e.1.2 : ℚ) := by
  rw [sum_turns (fun (a : Flag) (h' : Fin 5) =>
    (if a.1 ∈ Y.targets e.1.1.1 ∧ h' = e.1.2 then (1 : ℚ) else 0) / ((Y.d a.1 : ℚ) - 1)), sum_arr]
  have h1 : ∀ x, ∑ i ∈ Y.J x, ∑ h' ∈ (Y.J x).erase i,
      (if x ∈ Y.targets e.1.1.1 ∧ h' = e.1.2 then (1 : ℚ) else 0) / ((Y.d x : ℚ) - 1) =
      if x ∈ Y.targets e.1.1.1 ∧ e.1.2 ∈ Y.J x then 1 else 0 := by
    intro x
    by_cases hx : x ∈ Y.targets e.1.1.1 ∧ e.1.2 ∈ Y.J x
    · rw [ite_eq_left hx]
      have hdx : 0 < Y.d x := Finset.card_pos.2 ⟨_, hx.2⟩
      have hpos := d_sub_one_pos hdx
      have hin : ∀ i ∈ Y.J x, ∑ h' ∈ (Y.J x).erase i,
          (if x ∈ Y.targets e.1.1.1 ∧ h' = e.1.2 then (1 : ℚ) else 0) / ((Y.d x : ℚ) - 1) =
          (1 : ℚ) / ((Y.d x : ℚ) - 1) - (if i = e.1.2 then (1 : ℚ) / ((Y.d x : ℚ) - 1) else 0) := by
        intro i _
        have hc : ∀ h' ∈ (Y.J x).erase i,
            (if x ∈ Y.targets e.1.1.1 ∧ h' = e.1.2 then (1 : ℚ) else 0) / ((Y.d x : ℚ) - 1) =
              if h' = e.1.2 then (1 : ℚ) / ((Y.d x : ℚ) - 1) else 0 := by
          intro h' _
          by_cases hh : h' = e.1.2
          · rw [ite_eq_left (And.intro hx.1 hh), ite_eq_left hh]
          · have hn : ¬ (x ∈ Y.targets e.1.1.1 ∧ h' = e.1.2) := fun h => hh h.2
            rw [ite_eq_right hn, ite_eq_right hh, zero_div]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
        by_cases hie : i = e.1.2
        · have hn : e.1.2 ∉ (Y.J x).erase i := by rw [hie]; exact Finset.notMem_erase _ _
          rw [ite_eq_right hn, ite_eq_left hie, sub_self]
        · have hm : e.1.2 ∈ (Y.J x).erase i := Finset.mem_erase.2 ⟨Ne.symm hie, hx.2⟩
          rw [ite_eq_left hm, ite_eq_right hie, sub_zero]
      rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq',
        ite_eq_left hx.2, nsmul_eq_mul]
      show (Y.d x : ℚ) * (1 / ((Y.d x : ℚ) - 1)) - 1 / ((Y.d x : ℚ) - 1) = 1
      have hne := hpos.ne'
      field_simp
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun h' hh' => ?_
      have hn : ¬ (x ∈ Y.targets e.1.1.1 ∧ h' = e.1.2) := by
        rintro ⟨h1, h2⟩
        exact hx ⟨h1, h2 ▸ (Finset.mem_erase.1 hh').2⟩
      rw [ite_eq_right hn, zero_div]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  rw [Finset.sum_boole, r]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The mean count of the turn `e = (o, k → h)`.** On a branched shape, if `v` solves the equations of
first passage to `e`, the reading summed over a first return to `e` has the mean
`(d o - 1)((d o + 1)(2m - d o - 1) + r(o, h))`. -/
theorem mean_count (hY : Y.Branched) {e : RestEnergy.Turn} (he : e ∈ Y.turns) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ ∈ Y.turns, τ ≠ e → v τ = Y.turnWalk τ e + ∑ σ ∈ Y.turns.erase e, Y.turnWalk τ σ * v σ) :
    ∑ τ ∈ Y.turns.erase e, (Y.reading e τ : ℚ) * v τ + (Y.reading e e : ℚ) = Y.countFormula e := by
  have hstep : ∑ τ ∈ Y.turns.erase e, (Y.reading e τ : ℚ) * v τ + (Y.reading e e : ℚ) =
      ∑ τ ∈ Y.turns, (Y.reading e τ : ℚ) * (((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d τ.1.1.1 : ℚ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ he, reading_self he, Nat.cast_zero, zero_mul, zero_add, add_zero]
    exact Finset.sum_congr rfl fun τ hτ => by
      rw [mean_visits hY he v hv τ (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ)]
  have hsplit : ∀ τ ∈ Y.turns,
      (Y.reading e τ : ℚ) * (((Y.d e.1.1.1 : ℚ) - 1) / ((Y.d τ.1.1.1 : ℚ) - 1)) =
      ((Y.d e.1.1.1 : ℚ) - 1) *
        ((if τ.1.1 ∈ Y.own e then (0 : ℚ) else (Y.d e.1.1.1 : ℚ) + 1) / ((Y.d τ.1.1.1 : ℚ) - 1) +
          (if τ.1.1.1 ∈ Y.targets e.1.1.1 ∧ τ.1.2 = e.1.2 then (1 : ℚ) else 0) /
            ((Y.d τ.1.1.1 : ℚ) - 1)) := by
    intro τ _
    rw [reading_cast]
    ring
  rw [hstep, Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, sum_own_part he,
    sum_target_part, countFormula]

/-- **The mean count does not depend on `k`**: it is a function of the point `o` and the departure `h`. -/
theorem countFormula_indep {e e' : RestEnergy.Turn} (ho : e.1.1.1 = e'.1.1.1) (hh : e.1.2 = e'.1.2) :
    Y.countFormula e = Y.countFormula e' := by
  simp only [countFormula, ho, hh]

/-- Two turns at the same point with the same departure (and any lines of arrival) have the same mean count. -/
theorem mean_count_indep (hY : Y.Branched) {e e' : RestEnergy.Turn} (he : e ∈ Y.turns)
    (he' : e' ∈ Y.turns) (ho : e.1.1.1 = e'.1.1.1) (hh : e.1.2 = e'.1.2) (v v' : RestEnergy.Turn → ℚ)
    (hv : ∀ τ ∈ Y.turns, τ ≠ e → v τ = Y.turnWalk τ e + ∑ σ ∈ Y.turns.erase e, Y.turnWalk τ σ * v σ)
    (hv' : ∀ τ ∈ Y.turns, τ ≠ e' →
      v' τ = Y.turnWalk τ e' + ∑ σ ∈ Y.turns.erase e', Y.turnWalk τ σ * v' σ) :
    ∑ τ ∈ Y.turns.erase e, (Y.reading e τ : ℚ) * v τ + (Y.reading e e : ℚ) =
      ∑ τ ∈ Y.turns.erase e', (Y.reading e' τ : ℚ) * v' τ + (Y.reading e' e' : ℚ) := by
  rw [mean_count hY he v hv, mean_count hY he' v' hv', countFormula_indep ho hh]

end ClosedShape

/-! ## Two neighbourhoods of one step -/

/-- The closed neighbourhood of a point: the point and its five neighbours. -/
def nbhd (y : Vtx) : Finset Vtx := insert y (univ.image (step y))

theorem card_nbhd : ∀ y : Vtx, (nbhd y).card = 6 := by decide +kernel

theorem two_step_not_mem : ∀ (y : Vtx) (i j : Fin 5), j ≠ i → step (step y i) j ∉ nbhd y := by
  decide +kernel

/-- **The two continuations share `6 + [j = h]` points.** Starting one step earlier at `y`, with the
incoming line `i`, the neighbourhoods `B_y ∪ {z_j}` and `B_y ∪ {z_h}`, `z_j = step (step y i) j`, share
`6 + [j = h]` points (`j ≠ i`). -/
theorem shared_neighbourhood (y : Vtx) (i j h : Fin 5) (hji : j ≠ i) :
    ((insert (step (step y i) j) (nbhd y)) ∩ (insert (step (step y i) h) (nbhd y))).card =
      6 + if j = h then 1 else 0 := by
  by_cases hjh : j = h
  · rw [← hjh, Finset.inter_self, Finset.card_insert_of_notMem (two_step_not_mem y i j hji),
      card_nbhd, ite_eq_left rfl]
  · rw [ite_eq_right hjh]
    have hne : step (step y i) j ≠ step (step y i) h := fun e => hjh (step_label_inj e)
    have hint : (insert (step (step y i) j) (nbhd y)) ∩ (insert (step (step y i) h) (nbhd y)) =
        nbhd y := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd (h1.symm.trans h2) hne
        · exact h2
        · exact h1
        · exact h1
      · intro hx
        exact ⟨Or.inr hx, Or.inr hx⟩
    rw [hint, card_nbhd]

theorem targets_univ : ∀ o : Vtx, ((univ : Finset (Fin 5)).image (step o) ∪
    (((univ : Finset (Fin 5)) ×ˢ (univ : Finset (Fin 5))).filter fun p => p.1 < p.2).image
      fun p => step (step o p.1) p.2) = univ.erase o := by
  decide +kernel

theorem ends_card : ∀ e : Flag, (univ.filter fun x : Vtx => x = e.1 ∨ x = step e.1 e.2).card = 2 := by
  decide +kernel

theorem ends_compl_card : ∀ e : Flag,
    (univ.filter fun x : Vtx => ¬ (x = e.1 ∨ x = step e.1 e.2)).card = 14 := by
  decide +kernel

theorem own_origin_iff : ∀ (h : Fin 5) (a : Flag),
    (a.1 = vEmpty ∨ a = (step vEmpty h, h)) ↔ (a.1.1 = ∅ ∨ (a.1.1 = g h ∧ a.2 = h)) := by
  decide +kernel

theorem detection_counts : ∀ h : Fin 5,
    (univ.filter fun τ : RestEnergy.Turn => RestEnergy.detections h τ = 0).card = 24 ∧
    (univ.filter fun τ : RestEnergy.Turn => RestEnergy.detections h τ = 6).card = 236 ∧
    (univ.filter fun τ : RestEnergy.Turn => RestEnergy.detections h τ = 7).card = 60 := by
  intro h
  simp only [RestEnergy.detections_eq]
  revert h
  decide +kernel

namespace ClosedShape

variable {Y : ClosedShape}

/-! ## The whole: `1836` -/

theorem whole_targets (o : Vtx) : whole.targets o = univ.erase o := by
  rw [targets, whole_J]
  exact targets_univ o

theorem whole_r (o : Vtx) (h : Fin 5) : whole.r o h = 15 := by
  rw [r, whole_targets]
  have hf : ((univ.erase o).filter fun x => h ∈ whole.J x) = univ.erase o := by
    ext x
    simp [whole_J]
  rw [hf, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, card_vertices]

theorem whole_countFormula (e : RestEnergy.Turn) : whole.countFormula e = 4 * (6 * 74 + 15) := by
  rw [countFormula, whole_d, whole_r, whole_m]
  norm_num

/-- **On the whole the mean count of every turn is `4 (6 · 74 + 15) = 1836`.** -/
theorem whole_mean_count (e : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ ∈ whole.turns, τ ≠ e →
      v τ = whole.turnWalk τ e + ∑ σ ∈ whole.turns.erase e, whole.turnWalk τ σ * v σ) :
    ∑ τ ∈ whole.turns.erase e, (whole.reading e τ : ℚ) * v τ + (whole.reading e e : ℚ) =
      4 * (6 * 74 + 15) ∧ (4 * (6 * 74 + 15) : ℚ) = 1836 := by
  refine ⟨?_, by norm_num⟩
  rw [mean_count whole_branched (by rw [whole_turns]; exact Finset.mem_univ e) v hv,
    whole_countFormula]

theorem whole_own (h k : Fin 5) (hk : h ≠ k) :
    whole.own (RestEnergy.referenceTurn h k hk) = RestEnergy.sourceArrivals h := by
  ext a
  rw [own, Finset.mem_filter, RestEnergy.sourceArrivals, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, whole_mem_arr a]
  exact own_origin_iff h a

/-- **On the whole the reading of a turn at the origin is `RestEnergy.detections`.** -/
theorem whole_reading_eq_detections (h k : Fin 5) (hk : h ≠ k) (τ : RestEnergy.Turn) :
    whole.reading (RestEnergy.referenceTurn h k hk) τ = RestEnergy.detections h τ := by
  have hsrc : τ.1.1 ∈ RestEnergy.sourceArrivals h ↔
      τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h) := by
    simp only [RestEnergy.sourceArrivals, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [reading, whole_own, whole_targets, whole_d, RestEnergy.detections]
  show (if τ.1.1 ∈ RestEnergy.sourceArrivals h then 0 else 5 + 1) +
      (if τ.1.1.1 ∈ univ.erase vEmpty ∧ τ.1.2 = h then 1 else 0) =
    if τ.1.1 ∈ RestEnergy.sourceArrivals h then 0 else 6 + (if τ.1.2 = h then 1 else 0)
  by_cases hs : τ.1.1 ∈ RestEnergy.sourceArrivals h
  · have hn : ¬ (τ.1.1.1 ∈ univ.erase vEmpty ∧ τ.1.2 = h) := by
      rintro ⟨h1, h2⟩
      rcases hsrc.1 hs with h3 | ⟨-, h4⟩
      · exact (Finset.mem_erase.1 h1).1 (Subtype.ext h3)
      · exact τ.2 (h2.trans h4.symm)
    rw [ite_eq_left hs, ite_eq_left hs, ite_eq_right hn]
  · have hne : τ.1.1.1 ≠ vEmpty := fun h0 => hs (hsrc.2 (Or.inl (congrArg Subtype.val h0)))
    rw [ite_eq_right hs, ite_eq_right hs]
    by_cases hh : τ.1.2 = h
    · rw [ite_eq_left (And.intro (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) hh), ite_eq_left hh]
    · have hn : ¬ (τ.1.1.1 ∈ univ.erase vEmpty ∧ τ.1.2 = h) := fun h' => hh h'.2
      rw [ite_eq_right hn, ite_eq_right hh]

/-- **The counts of the readings on the whole**: 24 turns read `0`, 236 read `6`, 60 read `7`; their sum is
`236 · 6 + 60 · 7 = 1836`. -/
theorem whole_reading_counts (h k : Fin 5) (hk : h ≠ k) :
    (univ.filter fun τ => whole.reading (RestEnergy.referenceTurn h k hk) τ = 0).card = 24 ∧
    (univ.filter fun τ => whole.reading (RestEnergy.referenceTurn h k hk) τ = 6).card = 236 ∧
    (univ.filter fun τ => whole.reading (RestEnergy.referenceTurn h k hk) τ = 7).card = 60 ∧
    ∑ τ, whole.reading (RestEnergy.referenceTurn h k hk) τ = 236 * 6 + 60 * 7 := by
  simp only [whole_reading_eq_detections]
  refine ⟨(detection_counts h).1, (detection_counts h).2.1, (detection_counts h).2.2, ?_⟩
  rw [RestEnergy.sum_detections h]

/-- **The reading is the number of shared points.** On the whole, a turn `τ = (x, i → j)` that does not start
at an own arrival of the turn at the origin reads the number of points shared by the two neighbourhoods
one step earlier, at `y = step x i`. -/
theorem whole_reading_eq_shared (h k : Fin 5) (hk : h ≠ k) (τ : RestEnergy.Turn)
    (hτ : τ.1.1 ∉ whole.own (RestEnergy.referenceTurn h k hk)) :
    whole.reading (RestEnergy.referenceTurn h k hk) τ =
      ((insert (step (step (step τ.1.1.1 τ.1.1.2) τ.1.1.2) τ.1.2) (nbhd (step τ.1.1.1 τ.1.1.2))) ∩
        (insert (step (step (step τ.1.1.1 τ.1.1.2) τ.1.1.2) h) (nbhd (step τ.1.1.1 τ.1.1.2)))).card := by
  rw [whole_own] at hτ
  rw [shared_neighbourhood _ _ _ _ τ.2, whole_reading_eq_detections, RestEnergy.detections, ite_eq_right hτ]

/-! ## Which shape has returned -/

/-- At a maximum of a solution of the homogeneous equations of first arrival at `a`. -/
theorem firstArrival_le (hY : Y.Branched) {a : Flag} (ha : a ∈ Y.arr) (f : Flag → ℚ)
    (hf : ∀ b ∈ Y.arr, f b = ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b') : ∀ b ∈ Y.arr, f b ≤ 0 := by
  obtain ⟨b0, hb0, hmax⟩ := Finset.exists_max_image Y.arr f ⟨a, ha⟩
  suffices h : f b0 ≤ 0 from fun b hb => (hmax b hb).trans h
  by_contra hpos
  push_neg at hpos
  have hkey : ∀ b ∈ Y.arr, f b = f b0 → Y.walk a b = 0 ∧ ∀ b', Y.Next b b' → f b' = f b0 := by
    intro b hb hbM
    have hsum1 : ∑ b' ∈ Y.arr.erase a, Y.walk b' b = 1 - Y.walk a b := by
      rw [← walk_col_sum_arr hb, ← Finset.add_sum_erase _ _ ha]
      ring
    have hdiff : ∑ b' ∈ Y.arr.erase a, Y.walk b' b * (f b0 - f b') = f b0 * (1 - Y.walk a b) - f b := by
      have e1 : ∑ b' ∈ Y.arr.erase a, Y.walk b' b * (f b0 - f b') =
          f b0 * ∑ b' ∈ Y.arr.erase a, Y.walk b' b - ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b' := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b' _ => by ring
      rw [e1, hsum1, ← hf b hb]
    have hnn : ∀ b' ∈ Y.arr.erase a, 0 ≤ Y.walk b' b * (f b0 - f b') := fun b' hb' =>
      mul_nonneg (walk_nonneg _ _) (sub_nonneg.2 (hmax b' (Finset.mem_of_mem_erase hb')))
    have hge := Finset.sum_nonneg hnn
    rw [hdiff, hbM] at hge
    have hw := walk_nonneg (Y := Y) a b
    have hw0 : Y.walk a b = 0 := by nlinarith
    refine ⟨hw0, fun b' hbb' => ?_⟩
    have hzero : ∑ b' ∈ Y.arr.erase a, Y.walk b' b * (f b0 - f b') = 0 := by
      rw [hdiff, hbM, hw0]
      ring
    have hb'A : b' ∈ Y.arr.erase a := by
      refine Finset.mem_erase.2 ⟨fun hba => ?_, next_mem_arr hbb'⟩
      have hpos' := walk_pos_iff.2 hbb'
      rw [hba, hw0] at hpos'
      exact lt_irrefl 0 hpos'
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero b' hb'A
    have hwpos := walk_pos_iff.2 hbb'
    rcases mul_eq_zero.1 hz with h | h
    · linarith
    · linarith
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Flag, S = Y.arr.filter fun b => f b = f b0 := ⟨_, rfl⟩
  have hmem : ∀ b, b ∈ S ↔ b ∈ Y.arr ∧ f b = f b0 := fun b => by rw [hSdef, Finset.mem_filter]
  have hS : Y.Closed S := by
    refine ⟨fun b hb => ((hmem b).1 hb).1, fun b hb b' hbb' => ?_⟩
    obtain ⟨hbA, hbM⟩ := (hmem b).1 hb
    exact (hmem b').2 ⟨next_mem_arr hbb', (hkey b hbA hbM).2 b' hbb'⟩
  have hSA := closed_eq_arr hY hS ⟨b0, (hmem b0).2 ⟨hb0, rfl⟩⟩
  obtain ⟨p, hp⟩ := exists_prev ha
  have hpS : p ∈ S := by rw [hSA]; exact Next.mem_arr hp
  obtain ⟨hpA, hpM⟩ := (hmem p).1 hpS
  have h1 := (hkey p hpA hpM).1
  have h2 := walk_pos_iff.2 hp
  linarith

/-- **The return to an arrival is certain** (branched shapes): a solution of the equations of first arrival
at `a`, `f b = P(a | b) + Σ_{b' ≠ a} P(b' | b) f b'`, is `1` at every arrival. -/
theorem firstArrival_eq_one (hY : Y.Branched) {a : Flag} (ha : a ∈ Y.arr) (f : Flag → ℚ)
    (hf : ∀ b ∈ Y.arr, f b = Y.walk a b + ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b') :
    ∀ b ∈ Y.arr, f b = 1 := by
  have hg : ∀ b ∈ Y.arr, f b - 1 = ∑ b' ∈ Y.arr.erase a, Y.walk b' b * (f b' - 1) := by
    intro b hb
    have h1 : Y.walk a b + ∑ b' ∈ Y.arr.erase a, Y.walk b' b = 1 :=
      (Finset.add_sum_erase Y.arr (fun b' => Y.walk b' b) ha).trans (walk_col_sum_arr hb)
    have h2 : ∑ b' ∈ Y.arr.erase a, Y.walk b' b * (f b' - 1) =
        ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b' - ∑ b' ∈ Y.arr.erase a, Y.walk b' b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b' _ => by ring
    rw [h2, hf b hb]
    linarith
  have hneg : ∀ b ∈ Y.arr, -(f b - 1) = ∑ b' ∈ Y.arr.erase a, Y.walk b' b * (-(f b' - 1)) := by
    intro b hb
    rw [hg b hb, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b' _ => by ring
  intro b hb
  have h1 : f b - 1 ≤ 0 := firstArrival_le hY ha (fun b => f b - 1) hg b hb
  have h2 : -(f b - 1) ≤ 0 := firstArrival_le hY ha (fun b => -(f b - 1)) hneg b hb
  linarith

variable (Y) in
/-- **The stationary mean `C_Y` of the probability of repeating the departure**: each arrival with its
stationary frequency `1/(2m)`, times the probability `1/(d - 1)` that the departure taken there is taken
again at the next return to it (`repeat_prob`). -/
def repeatMean : ℚ := ∑ b ∈ Y.arr, Y.arrivalFreq * (1 / ((Y.d b.1 : ℚ) - 1))

/-- **`C_Y = Σ_x d_x / (2m (d_x - 1))`.** -/
theorem repeatMean_eq : Y.repeatMean = ∑ x, (Y.d x : ℚ) / (2 * Y.m * ((Y.d x : ℚ) - 1)) := by
  rw [repeatMean, sum_arr]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_const, nsmul_eq_mul, arrivalFreq, d]
  rw [one_div_mul_one_div, mul_one_div]

/-- **On the whole, `C = 1/4`.** -/
theorem repeatMean_whole : whole.repeatMean = 1 / 4 := by
  rw [repeatMean_eq]
  simp only [whole_d, whole_m]
  rw [Finset.sum_const, Finset.card_univ, card_vertices]
  norm_num

/-- **`C_Y - 1/4 = (1/(8m)) Σ_x d_x (5 - d_x)/(d_x - 1)`.** -/
theorem repeatMean_excess : Y.repeatMean - 1 / 4 =
    (1 / (8 * (Y.m : ℚ))) * ∑ x, (Y.d x : ℚ) * (5 - Y.d x) / ((Y.d x : ℚ) - 1) := by
  rw [repeatMean_eq]
  have hm : (Y.m : ℚ) ≠ 0 := by exact_mod_cast m_pos.ne'
  have hsum : ∑ x, (Y.d x : ℚ) = 2 * Y.m := by exact_mod_cast sum_d
  have h14 : (1 : ℚ) / 4 = ∑ x, (Y.d x : ℚ) / (8 * Y.m) := by
    rw [← Finset.sum_div, hsum]
    field_simp
    ring
  rw [h14, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Y.d x = 0
  · rw [hx]
    simp
  · have hd := (d_sub_one_pos (Nat.pos_of_ne_zero hx)).ne'
    field_simp
    ring

variable (Y) in
/-- The missing incidences: a point that the shape meets with a line of the graph there that is not in the
shape. -/
def missing : Finset Flag := univ.filter fun b => 0 < Y.d b.1 ∧ b.2 ∉ Y.J b.1

theorem mem_missing {b : Flag} : b ∈ Y.missing ↔ 0 < Y.d b.1 ∧ b.2 ∉ Y.J b.1 := by
  simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **A closed shape other than the whole misses at least two incidences.** -/
theorem two_le_missing (hY : Y.lines ≠ G.edgeFinset) : 2 ≤ Y.missing.card := by
  by_contra hlt
  push_neg at hlt
  have met_step : ∀ x t, t ∈ Y.J x → 0 < Y.d (step x t) := fun x t ht =>
    Finset.card_pos.2 ⟨t, mem_J_step.2 ht⟩
  have hcases : Y.missing.card = 0 ∨ Y.missing.card = 1 := by omega
  rcases hcases with h0 | h1
  · -- every point that the shape meets has all five lines: the shape is the whole
    have hall : ∀ x t, 0 < Y.d x → t ∈ Y.J x := by
      intro x t hx
      by_contra ht
      have hmem : (x, t) ∈ Y.missing := mem_missing.2 ⟨hx, ht⟩
      rw [Finset.card_eq_zero.1 h0] at hmem
      exact Finset.notMem_empty _ hmem
    have hX : ∀ S ∈ {x : Vtx | 0 < Y.d x}, ∀ t : Fin 5, step S t ∈ {x : Vtx | 0 < Y.d x} :=
      fun S hS t => met_step S t (hall S t hS)
    obtain ⟨e0, he0⟩ := Y.nonempty
    obtain ⟨b0, rfl⟩ := exists_lineOf (Y.sub he0)
    have hb0 : 0 < Y.d b0.1 := d_pos_of_mem_arr (mem_arr_lineOf.2 he0)
    rcases (P5d_closed_subsets _).1 hX with h | h
    · have : b0.1 ∈ {x : Vtx | 0 < Y.d x} := hb0
      rw [h] at this
      exact Set.notMem_empty _ this
    · apply hY
      apply Finset.Subset.antisymm Y.sub
      intro e he
      obtain ⟨b, rfl⟩ := exists_lineOf he
      have hb : 0 < Y.d b.1 := by
        have : b.1 ∈ {x : Vtx | 0 < Y.d x} := by rw [h]; exact Set.mem_univ _
        exact this
      exact mem_arr_lineOf.1 (mem_arr.2 (hall b.1 b.2 hb))
  · -- one missing incidence `(u, i)`: following a square reaches its other end
    obtain ⟨⟨u, i⟩, hu⟩ := Finset.card_eq_one.1 h1
    have hmem : ∀ b, b ∈ Y.missing ↔ b = (u, i) := fun b => by rw [hu, Finset.mem_singleton]
    obtain ⟨hupos, hiu⟩ := mem_missing.1 ((hmem (u, i)).2 rfl)
    have hall : ∀ x t, 0 < Y.d x → (x, t) ≠ (u, i) → t ∈ Y.J x := by
      intro x t hx hne
      by_contra ht
      exact hne ((hmem (x, t)).1 (mem_missing.2 ⟨hx, ht⟩))
    by_cases hv : 0 < Y.d (step u i)
    · have hvi : i ∉ Y.J (step u i) := fun h => hiu (mem_J_step.1 h)
      have := (hmem (step u i, i)).1 (mem_missing.2 ⟨hv, hvi⟩)
      exact step_ne u i (congrArg Prod.fst this)
    · obtain ⟨j, hj⟩ := exists_label_ne i
      have hju : j ∈ Y.J u := hall u j hupos (fun h => hj (congrArg Prod.snd h))
      have hz : 0 < Y.d (step u j) := met_step u j hju
      have hzi : i ∈ Y.J (step u j) :=
        hall _ i hz (fun h => step_ne u j (congrArg Prod.fst h))
      have hw : 0 < Y.d (step (step u j) i) := met_step _ i hzi
      have hwj : j ∈ Y.J (step (step u j) i) :=
        hall _ j hw (fun h => hj (congrArg Prod.snd h))
      have hv' := met_step _ j hwj
      rw [step_comm (step u j) i j, step_step] at hv'
      exact hv hv'

theorem m_le_39 (hY : Y.lines ≠ G.edgeFinset) : Y.m ≤ 39 := by
  have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Y.sub, hY⟩)
  rw [card_edges] at h
  show Y.lines.card ≤ 39
  omega

theorem missing_card_eq :
    (Y.missing.card : ℚ) = ∑ x, (if 0 < Y.d x then (5 : ℚ) - Y.d x else 0) := by
  have h1 : (Y.missing.card : ℚ) =
      ∑ b : Flag, (if 0 < Y.d b.1 ∧ b.2 ∉ Y.J b.1 then (1 : ℚ) else 0) := by
    rw [missing, Finset.card_filter]
    push_cast
    rfl
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < Y.d x
  · rw [ite_eq_left hx]
    have h2 : ∀ t : Fin 5, (if 0 < Y.d (x, t).1 ∧ (x, t).2 ∉ Y.J (x, t).1 then (1 : ℚ) else 0) =
        1 - (if t ∈ Y.J x then (1 : ℚ) else 0) := by
      intro t
      by_cases ht : t ∈ Y.J x
      · have hn : ¬ (0 < Y.d (x, t).1 ∧ (x, t).2 ∉ Y.J (x, t).1) := fun h => h.2 ht
        rw [ite_eq_right hn, ite_eq_left ht, sub_self]
      · have hp : 0 < Y.d (x, t).1 ∧ (x, t).2 ∉ Y.J (x, t).1 := ⟨hx, ht⟩
        rw [ite_eq_left hp, ite_eq_right ht, sub_zero]
    rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_sub_distrib, sum_ite_mem_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [d, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hx h.1)

/-- `(4/3) δ ≤ Σ d (5 - d)/(d - 1)`, with `δ` the number of missing incidences. -/
theorem missing_le_sum : (4 / 3 : ℚ) * Y.missing.card ≤
    ∑ x, (Y.d x : ℚ) * (5 - Y.d x) / ((Y.d x : ℚ) - 1) := by
  rw [missing_card_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : 0 < Y.d x
  · rw [ite_eq_left hx]
    have h2 := Y.two_le_d hx
    have h5 := d_le_five (Y := Y) x
    obtain ⟨n, hn⟩ : ∃ n, Y.d x = n := ⟨_, rfl⟩
    rw [hn] at h2 h5 ⊢
    interval_cases n <;> norm_num
  · rw [ite_eq_right hx]
    have : Y.d x = 0 := by omega
    rw [this]
    norm_num

/-- **On every closed shape other than the whole, `C_Y ≥ 1/4 + 1/117`.** -/
theorem repeatMean_ge (hY : Y.lines ≠ G.edgeFinset) : 1 / 4 + 1 / 117 ≤ Y.repeatMean := by
  have hm : (0 : ℚ) < Y.m := by exact_mod_cast m_pos
  have hm39 : (Y.m : ℚ) ≤ 39 := by exact_mod_cast m_le_39 hY
  have hδ : (2 : ℚ) ≤ Y.missing.card := by exact_mod_cast two_le_missing hY
  have hsum := missing_le_sum (Y := Y)
  have hex := repeatMean_excess (Y := Y)
  have hS : (8 / 3 : ℚ) ≤ ∑ x, (Y.d x : ℚ) * (5 - Y.d x) / ((Y.d x : ℚ) - 1) := by linarith
  have h117 : (1 / 117 : ℚ) ≤
      (1 / (8 * (Y.m : ℚ))) * ∑ x, (Y.d x : ℚ) * (5 - Y.d x) / ((Y.d x : ℚ) - 1) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem repeatMean_oneAbsent (e : Flag) : (oneAbsent e).repeatMean = 1 / 4 + 1 / 117 := by
  have hx : ∀ x : Vtx, ((oneAbsent e).d x : ℚ) / (2 * ((oneAbsent e).m : ℚ) * (((oneAbsent e).d x : ℚ) - 1)) =
      if x = e.1 ∨ x = step e.1 e.2 then (4 : ℚ) / 234 else 5 / 312 := by
    intro x
    rw [oneAbsent_d, oneAbsent_m]
    split_ifs <;> norm_num
  rw [repeatMean_eq, Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, ends_card, ends_compl_card]
  norm_num

/-- **Equality exactly for the forty shapes with one line absent.** -/
theorem repeatMean_eq_iff :
    Y.repeatMean = 1 / 4 + 1 / 117 ↔ ∃ e ∈ G.edgeFinset, Y.lines = G.edgeFinset.erase e := by
  constructor
  · intro hC
    have hY : Y.lines ≠ G.edgeFinset := by
      intro h
      have hYw : Y = whole := ClosedShape.ext h
      rw [hYw, repeatMean_whole] at hC
      norm_num at hC
    have hm : (0 : ℚ) < Y.m := by exact_mod_cast m_pos
    have hδ : (2 : ℚ) ≤ Y.missing.card := by exact_mod_cast two_le_missing hY
    have hsum := missing_le_sum (Y := Y)
    have hex := repeatMean_excess (Y := Y)
    rw [hC] at hex
    have hS : (8 / 3 : ℚ) ≤ ∑ x, (Y.d x : ℚ) * (5 - Y.d x) / ((Y.d x : ℚ) - 1) := by linarith
    have h39 : (39 : ℚ) ≤ Y.m := by
      have h1 : (1 / 4 + 1 / 117 - 1 / 4 : ℚ) =
          (∑ x, (Y.d x : ℚ) * (5 - Y.d x) / ((Y.d x : ℚ) - 1)) / (8 * Y.m) := by
        rw [hex]; ring
      rw [eq_div_iff (by positivity)] at h1
      nlinarith
    have hm39 : Y.m = 39 := by
      have := m_le_39 hY
      have : 39 ≤ Y.m := by exact_mod_cast h39
      omega
    have hcard : (G.edgeFinset \ Y.lines).card = 1 := by
      rw [Finset.card_sdiff_of_subset Y.sub, card_edges]
      rw [m] at hm39
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hcard
    have heG : e ∈ G.edgeFinset \ Y.lines := by rw [he]; exact Finset.mem_singleton_self e
    refine ⟨e, (Finset.mem_sdiff.1 heG).1, ?_⟩
    ext l
    constructor
    · intro hl
      refine Finset.mem_erase.2 ⟨fun hle => ?_, Y.sub hl⟩
      rw [hle] at hl
      exact (Finset.mem_sdiff.1 heG).2 hl
    · intro hl
      obtain ⟨hle, hlG⟩ := Finset.mem_erase.1 hl
      by_contra hlY
      have hl' : l ∈ G.edgeFinset \ Y.lines := Finset.mem_sdiff.2 ⟨hlG, hlY⟩
      rw [he, Finset.mem_singleton] at hl'
      exact hle hl'
  · rintro ⟨e, he, hYe⟩
    obtain ⟨b, rfl⟩ := exists_lineOf he
    have hYb : Y = oneAbsent b := ClosedShape.ext hYe
    rw [hYb, repeatMean_oneAbsent]

/-! ## Simple cycles: two classes of arrivals -/

variable (Y) in
open Classical in
/-- The line of the shape at `x` other than `i`, when there is one (on a simple cycle: the other line). -/
noncomputable def other (x : Vtx) (i : Fin 5) : Fin 5 :=
  if h : ∃ j, j ∈ (Y.J x).erase i then Classical.choose h else i

variable (Y) in
/-- The arrival along the other line: on a simple cycle, the one continuation of `b`. -/
noncomputable def next (b : Flag) : Flag := (step b.1 (Y.other b.1 b.2), Y.other b.1 b.2)

theorem d_eq_two (hY : Y.IsCycle) {x : Vtx} (hx : 0 < Y.d x) : Y.d x = 2 :=
  le_antisymm (hY x) (Y.two_le_d hx)

theorem erase_eq_other (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    (Y.J b.1).erase b.2 = {Y.other b.1 b.2} := by
  have hc : ((Y.J b.1).erase b.2).card = 1 := by
    rw [Finset.card_erase_of_mem (mem_arr.1 hb)]
    have := d_eq_two hY (d_pos_of_mem_arr hb)
    simp only [d] at this
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc
  have hmemj : ∀ x, x ∈ (Y.J b.1).erase b.2 ↔ x = j := fun x => by rw [hj, Finset.mem_singleton]
  have hex : ∃ j', j' ∈ (Y.J b.1).erase b.2 := ⟨j, (hmemj j).2 rfl⟩
  have hoj : Y.other b.1 b.2 = j := by
    rw [other, dif_pos hex]
    exact (hmemj _).1 (Classical.choose_spec hex)
  rw [hj, hoj]

theorem next_iff (hY : Y.IsCycle) {b b' : Flag} (hb : b ∈ Y.arr) : Y.Next b b' ↔ b' = Y.next b := by
  have hs := erase_eq_other hY hb
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    have hm : b'.2 ∈ (Y.J b.1).erase b.2 := Finset.mem_erase.2 ⟨h2, h1⟩
    rw [hs, Finset.mem_singleton] at hm
    refine Prod.ext ?_ hm
    show b'.1 = step b.1 (Y.other b.1 b.2)
    rw [h3, hm]
  · rintro rfl
    have hm : Y.other b.1 b.2 ∈ (Y.J b.1).erase b.2 := by
      rw [hs]
      exact Finset.mem_singleton_self _
    exact ⟨hb, (Finset.mem_erase.1 hm).2, (Finset.mem_erase.1 hm).1, rfl⟩

theorem next_mem_arr' (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) : Y.next b ∈ Y.arr :=
  next_mem_arr ((next_iff hY hb).2 rfl)

theorem other_mem (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    Y.other b.1 b.2 ∈ (Y.J b.1).erase b.2 := by
  rw [erase_eq_other hY hb]
  exact Finset.mem_singleton_self _

theorem other_other (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    Y.other b.1 (Y.other b.1 b.2) = b.2 := by
  have h1 := other_mem hY hb
  have hb2 : (b.1, Y.other b.1 b.2) ∈ Y.arr := mem_arr.2 (Finset.mem_of_mem_erase h1)
  have hs : (Y.J b.1).erase (Y.other b.1 b.2) = {Y.other b.1 (Y.other b.1 b.2)} :=
    erase_eq_other hY hb2
  have h2 : b.2 ∈ (Y.J b.1).erase (Y.other b.1 b.2) :=
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase h1).symm, mem_arr.1 hb⟩
  rw [hs, Finset.mem_singleton] at h2
  exact h2.symm

theorem next_rev_next (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    Y.next (rev (Y.next b)) = rev b := by
  have hrn : rev (Y.next b) = (b.1, Y.other b.1 b.2) := by
    simp only [rev, next, step_step]
  rw [hrn]
  show (step b.1 (Y.other b.1 (Y.other b.1 b.2)), Y.other b.1 (Y.other b.1 b.2)) = (step b.1 b.2, b.2)
  rw [other_other hY hb]

theorem next_inj (hY : Y.IsCycle) {b c : Flag} (hb : b ∈ Y.arr) (hc : c ∈ Y.arr)
    (h : Y.next b = Y.next c) : b = c := by
  have h2 : Y.other b.1 b.2 = Y.other c.1 c.2 := congrArg Prod.snd h
  have h1 : step b.1 (Y.other b.1 b.2) = step c.1 (Y.other c.1 c.2) := congrArg Prod.fst h
  rw [h2] at h1
  have hx : b.1 = c.1 := step_point_inj h1
  have hb' := other_other hY hb
  have hc' := other_other hY hc
  rw [h2, hx] at hb'
  exact Prod.ext hx (hb'.symm.trans hc')

theorem next_ne_rev (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) : Y.next b ≠ rev b := by
  intro h
  have h2 : Y.other b.1 b.2 = b.2 := congrArg Prod.snd h
  exact Finset.ne_of_mem_erase (other_mem hY hb) h2

theorem next_ne_self {b : Flag} : Y.next b ≠ b := fun h => step_ne b.1 _ (congrArg Prod.fst h)

theorem iterate_mem_arr (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    ∀ n : ℕ, (Y.next)^[n] b ∈ Y.arr
  | 0 => hb
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact next_mem_arr' hY (iterate_mem_arr hY hb n)

/-- **A simple cycle keeps its sense**: following the walk from an arrival never reaches the same line
traversed the other way. -/
theorem iterate_next_ne_rev (hY : Y.IsCycle) (n : ℕ) : ∀ c ∈ Y.arr, (Y.next)^[n] c ≠ rev c := by
  have key : ∀ n : ℕ, (∀ c ∈ Y.arr, (Y.next)^[n] c ≠ rev c) ∧
      (∀ c ∈ Y.arr, (Y.next)^[n + 1] c ≠ rev c) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun c _ => (rev_ne c).symm, fun c hc => ?_⟩
      exact next_ne_rev hY hc
    | succ n ih =>
      refine ⟨ih.2, fun c hc h => ?_⟩
      have hnc : Y.next c ∈ Y.arr := next_mem_arr' hY hc
      have e1 : (Y.next)^[n + 1 + 1] c = Y.next ((Y.next)^[n] (Y.next c)) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [e1, ← next_rev_next hY hc] at h
      exact ih.1 (Y.next c) hnc (next_inj hY (iterate_mem_arr hY hnc n) (rev_mem_arr.2 hnc) h)
  exact (key n).1

theorem reach_iff_iterate (hY : Y.IsCycle) {b c : Flag} (hb : b ∈ Y.arr) :
    Relation.ReflTransGen Y.Next b c ↔ ∃ n, (Y.next)^[n] b = c := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hcd ih =>
      obtain ⟨n, hn⟩ := ih
      subst hn
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ((next_iff hY (iterate_mem_arr hY hb n)).1 hcd).symm
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail ((next_iff hY (iterate_mem_arr hY hb n)).2 rfl)

variable (Y) in
/-- The class of an arrival: the arrivals reached from it, itself included. -/
noncomputable def cls (b : Flag) : Finset Flag := by
  classical
  exact Y.arr.filter fun c => Relation.ReflTransGen Y.Next b c

theorem mem_cls {b c : Flag} : c ∈ Y.cls b ↔ c ∈ Y.arr ∧ Relation.ReflTransGen Y.Next b c := by
  classical
  unfold cls
  exact Finset.mem_filter

theorem cls_closed (b : Flag) : Y.Closed (Y.cls b) := by
  refine ⟨fun c hc => (mem_cls.1 hc).1, fun c hc c' hcc' => ?_⟩
  exact mem_cls.2 ⟨next_mem_arr hcc', (mem_cls.1 hc).2.tail hcc'⟩

theorem self_mem_cls {b : Flag} (hb : b ∈ Y.arr) : b ∈ Y.cls b :=
  mem_cls.2 ⟨hb, Relation.ReflTransGen.refl⟩

theorem cls_subset {b c : Flag} (hc : c ∈ Y.cls b) : Y.cls c ⊆ Y.cls b := fun x hx =>
  mem_cls.2 ⟨(mem_cls.1 hx).1, (mem_cls.1 hc).2.trans (mem_cls.1 hx).2⟩

theorem rev_not_mem_cls (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) : rev b ∉ Y.cls b := by
  intro h
  obtain ⟨n, hn⟩ := (reach_iff_iterate hY hb).1 (mem_cls.1 h).2
  exact iterate_next_ne_rev hY n b hb hn

set_option maxHeartbeats 1000000 in
/-- On a simple cycle a nonempty closed set of arrivals is all the arrivals or holds exactly one arrival of
each line. -/
theorem cycle_closed (hY : Y.IsCycle) {S : Finset Flag} (hS : Y.Closed S) (hne : S.Nonempty) :
    S = Y.arr ∨ ∀ c ∈ Y.arr, (c ∈ S ↔ rev c ∉ S) := by
  have heq := inCount_eq_outCount hS
  have hpos : ∀ y, 0 < Y.d y → 0 < inCount S y := fun y hy => inCount_pos hS hne hy
  by_cases hT : ∃ y, 0 < Y.d y ∧ inCount S y = 2
  · left
    have hfull : ∀ y, 0 < Y.d y → inCount S y = 2 → ∀ i ∈ Y.J y, (y, i) ∈ S := by
      intro y hy h2 i hi
      have hsub : (univ.filter fun j : Fin 5 => (y, j) ∈ S) ⊆ Y.J y :=
        fun j hj => mem_arr.1 (hS.1 (Finset.mem_filter.1 hj).2)
      have hcard : (Y.J y).card ≤ (univ.filter fun j : Fin 5 => (y, j) ∈ S).card := by
        have := d_eq_two hY hy
        show Y.d y ≤ inCount S y
        omega
      have hst := Finset.eq_of_subset_of_card_le hsub hcard
      have hi' : i ∈ (univ.filter fun j : Fin 5 => (y, j) ∈ S) := by rw [hst]; exact hi
      exact (Finset.mem_filter.1 hi').2
    have hfullout : ∀ y, 0 < Y.d y → outCount S y = 2 → ∀ i ∈ Y.J y, rev (y, i) ∈ S := by
      intro y hy h2 i hi
      have hsub : (univ.filter fun j : Fin 5 => rev (y, j) ∈ S) ⊆ Y.J y := by
        intro j hj
        exact mem_J_step.1 (mem_arr.1 (hS.1 (Finset.mem_filter.1 hj).2))
      have hcard : (Y.J y).card ≤ (univ.filter fun j : Fin 5 => rev (y, j) ∈ S).card := by
        have := d_eq_two hY hy
        show Y.d y ≤ outCount S y
        omega
      have hst := Finset.eq_of_subset_of_card_le hsub hcard
      have hi' : i ∈ (univ.filter fun j : Fin 5 => rev (y, j) ∈ S) := by rw [hst]; exact hi
      exact (Finset.mem_filter.1 hi').2
    obtain ⟨y0, hy0, h20⟩ := hT
    have hall : ∀ y, 0 < Y.d y → inCount S y = 2 := by
      intro y hy
      refine reach_met (fun y => inCount S y = 2) ?_ h20 hy0 hy
      intro x l hx hl
      have hxpos : 0 < Y.d x := Finset.card_pos.2 ⟨l, hl⟩
      have hzl : (step x l, l) ∈ S := hfullout x hxpos ((heq x).symm.trans hx) l hl
      have hzA : (step x l, l) ∈ Y.arr := hS.1 hzl
      have hxl : (x, l) ∈ S := hfull x hxpos hx l hl
      have hzpos : 0 < Y.d (step x l) := d_pos_of_mem_arr hzA
      have hl'mem := other_mem hY hzA
      have hdep1 : rev (step x l, l) ∈ S := by
        have hr : rev (step x l, l) = (x, l) := by simp only [rev, step_step]
        rw [hr]
        exact hxl
      have hdep2 : rev (step x l, Y.other (step x l) l) ∈ S :=
        hS.2 _ hzl _ ⟨hzA, (Finset.mem_erase.1 hl'mem).2, (Finset.mem_erase.1 hl'mem).1, rfl⟩
      have h2 : 2 ≤ outCount S (step x l) := by
        apply Finset.one_lt_card.2
        exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdep1⟩, Y.other (step x l) l,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hdep2⟩, (Finset.ne_of_mem_erase hl'mem).symm⟩
      have hle := inCount_le_d hS.1 (step x l)
      have hd2 := d_eq_two hY hzpos
      have := heq (step x l)
      omega
    apply Finset.Subset.antisymm hS.1
    intro c hc
    exact hfull c.1 (d_pos_of_mem_arr hc) (hall c.1 (d_pos_of_mem_arr hc)) c.2 (mem_arr.1 hc)
  · right
    push_neg at hT
    have hone : ∀ y, 0 < Y.d y → inCount S y = 1 := by
      intro y hy
      have h1 := hpos y hy
      have h2 := inCount_le_d hS.1 y
      have h3 := d_eq_two hY hy
      have h4 := hT y hy
      omega
    intro c hc
    have hy := d_pos_of_mem_arr hc
    have hout1 : outCount S c.1 = 1 := (heq c.1).symm.trans (hone c.1 hy)
    constructor
    · intro hcS hrevS
      have hn := (next_iff hY hc).2 rfl
      have hnS : Y.next c ∈ S := hS.2 c hcS _ hn
      have h2 : 2 ≤ outCount S c.1 := by
        apply Finset.one_lt_card.2
        refine ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrevS⟩, Y.other c.1 c.2,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, (Finset.ne_of_mem_erase (other_mem hY hc)).symm⟩
        exact hnS
      omega
    · intro hrevS
      by_contra hcS
      obtain ⟨i, hi⟩ : ∃ i, (c.1, i) ∈ S := by
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (hpos c.1 hy)
        exact ⟨i, (Finset.mem_filter.1 hi).2⟩
      have hic : i ≠ c.2 := by
        intro h
        apply hcS
        have hc' : c = (c.1, i) := Prod.ext rfl h.symm
        rw [hc']
        exact hi
      have hiA : (c.1, i) ∈ Y.arr := hS.1 hi
      exact hrevS (hS.2 _ hi _ ⟨hiA, mem_arr.1 hc, hic.symm, rfl⟩)

theorem card_of_onePerLine {K : Finset Flag} (hK : K ⊆ Y.arr)
    (h : ∀ c ∈ Y.arr, (c ∈ K ↔ rev c ∉ K)) : K.card = Y.m := by
  have hsd : Y.arr \ K = K.image rev := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hc, hcK⟩
      refine ⟨rev c, ?_, rev_rev c⟩
      by_contra hn
      exact hcK ((h c hc).2 hn)
    · rintro ⟨c', hc'K, rfl⟩
      exact ⟨rev_mem_arr.2 (hK hc'K), (h c' (hK hc'K)).1 hc'K⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hK
  rw [hsd, Finset.card_image_of_injective _ rev_injective, card_arr] at h1
  omega

theorem onePerLine_cls (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    ∀ c ∈ Y.arr, (c ∈ Y.cls b ↔ rev c ∉ Y.cls b) := by
  rcases cycle_closed hY (cls_closed b) ⟨b, self_mem_cls hb⟩ with h | h
  · exfalso
    have hr : rev b ∈ Y.cls b := by rw [h]; exact rev_mem_arr.2 hb
    exact rev_not_mem_cls hY hb hr
  · exact h

theorem card_cls (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) : (Y.cls b).card = Y.m :=
  card_of_onePerLine (cls_closed b).1 (onePerLine_cls hY hb)

theorem cls_eq_of_mem (hY : Y.IsCycle) {b c : Flag} (hb : b ∈ Y.arr) (hc : c ∈ Y.cls b) :
    Y.cls c = Y.cls b :=
  Finset.eq_of_subset_of_card_le (cls_subset hc)
    ((card_cls hY hb).trans (card_cls hY (mem_cls.1 hc).1).symm).le

/-- **On a simple cycle there are two classes of `m` arrivals.** The class of an arrival `b` (the arrivals
reached from it) has `m` arrivals, one of the two arrivals of each line; it and the class of the reversed
arrival are disjoint and together are all `2m` arrivals; within a class every arrival is reached from every
arrival. -/
theorem cycle_classes (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) :
    (Y.cls b).card = Y.m ∧ (∀ c ∈ Y.arr, (c ∈ Y.cls b ↔ rev c ∉ Y.cls b)) ∧
      Disjoint (Y.cls b) (Y.cls (rev b)) ∧ Y.cls b ∪ Y.cls (rev b) = Y.arr ∧
      ∀ c ∈ Y.cls b, ∀ c' ∈ Y.cls b, Relation.ReflTransGen Y.Next c c' := by
  have hrb : rev b ∈ Y.arr := rev_mem_arr.2 hb
  have hdisj : Disjoint (Y.cls b) (Y.cls (rev b)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have e1 := cls_eq_of_mem hY hb hc1
    have e2 := cls_eq_of_mem hY hrb hc2
    have hr : rev b ∈ Y.cls b := by
      rw [← e1, e2]
      exact self_mem_cls hrb
    exact rev_not_mem_cls hY hb hr
  refine ⟨card_cls hY hb, onePerLine_cls hY hb, hdisj, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (cls_closed b).1 (cls_closed (rev b)).1
    · rw [Finset.card_union_eq_card_add_card.2 hdisj, card_cls hY hb, card_cls hY hrb, card_arr]
      omega
  · intro c hc c' hc'
    have e1 := cls_eq_of_mem hY hb hc
    rw [← e1] at hc'
    exact (mem_cls.1 hc').2

theorem walk_cycle (hY : Y.IsCycle) {b : Flag} (hb : b ∈ Y.arr) (b' : Flag) :
    Y.walk b' b = if b' = Y.next b then 1 else 0 := by
  by_cases h : b' = Y.next b
  · rw [ite_eq_left h, walk_of_next ((next_iff hY hb).2 h), d_eq_two hY (d_pos_of_mem_arr hb)]
    norm_num
  · rw [ite_eq_right h, walk_of_not_next (fun hn => h ((next_iff hY hb).1 hn))]

/-- On a simple cycle the walk returns to `a` from its continuation. -/
theorem cycle_firstArrival (hY : Y.IsCycle) {a : Flag} (ha : a ∈ Y.arr) (f : Flag → ℚ)
    (hf : ∀ b ∈ Y.arr, f b = Y.walk a b + ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b') :
    f (Y.next a) = 1 := by
  have hstep : ∀ b ∈ Y.arr, f b = if Y.next b = a then 1 else f (Y.next b) := by
    intro b hb
    have hsum : ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b' =
        if Y.next b = a then 0 else f (Y.next b) := by
      have hc : ∀ b' ∈ Y.arr.erase a, Y.walk b' b * f b' = if b' = Y.next b then f b' else 0 := by
        intro b' _
        rw [walk_cycle hY hb b']
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
      by_cases h : Y.next b = a
      · have hn : Y.next b ∉ Y.arr.erase a := by
          rw [h]
          exact Finset.notMem_erase a Y.arr
        rw [ite_eq_right hn, ite_eq_left h]
      · have hm : Y.next b ∈ Y.arr.erase a := Finset.mem_erase.2 ⟨h, next_mem_arr' hY hb⟩
        rw [ite_eq_left hm, ite_eq_right h]
    rw [hf b hb, hsum, walk_cycle hY hb a]
    by_cases h : Y.next b = a
    · rw [ite_eq_left h.symm, ite_eq_left h, ite_eq_left h, add_zero]
    · rw [ite_eq_right (show ¬ a = Y.next b from fun h' => h h'.symm), ite_eq_right h, ite_eq_right h, zero_add]
  have hiter : ∀ n : ℕ, ∀ b ∈ Y.arr, (Y.next)^[n + 1] b = a → f b = 1 := by
    intro n
    induction n with
    | zero =>
      intro b hb h
      have h' : Y.next b = a := h
      rw [hstep b hb, ite_eq_left h']
    | succ n ih =>
      intro b hb h
      by_cases hba : Y.next b = a
      · rw [hstep b hb, ite_eq_left hba]
      · rw [hstep b hb, ite_eq_right hba]
        refine ih (Y.next b) (next_mem_arr' hY hb) ?_
        rw [← Function.iterate_succ_apply]
        exact h
  have hna : Y.next a ∈ Y.cls a :=
    mem_cls.2 ⟨next_mem_arr' hY ha, Relation.ReflTransGen.single ((next_iff hY ha).2 rfl)⟩
  have ha' : a ∈ Y.cls (Y.next a) := by
    rw [cls_eq_of_mem hY ha hna]
    exact self_mem_cls ha
  obtain ⟨n, hn⟩ := (reach_iff_iterate hY (next_mem_arr' hY ha)).1 (mem_cls.1 ha').2
  cases n with
  | zero => exact absurd hn next_ne_self
  | succ n => exact hiter n _ (next_mem_arr' hY ha) hn

/-- **The probability of repeating the departure.** At an arrival `a` at the point `o`, the departure taken
there is taken again at the next return to `a` with the probability `1/(d o - 1)`: the first departure to
`b'` has the probability `P(b' | a)`, the walk then returns to `a` with the probability `f b'` (`f` a
solution of the equations of first arrival at `a`), and there departs again to `b'` with `P(b' | a)`. -/
theorem repeat_prob {a : Flag} (ha : a ∈ Y.arr) (f : Flag → ℚ)
    (hf : ∀ b ∈ Y.arr, f b = Y.walk a b + ∑ b' ∈ Y.arr.erase a, Y.walk b' b * f b') :
    ∑ b' ∈ Y.arr, Y.walk b' a * f b' * Y.walk b' a = 1 / ((Y.d a.1 : ℚ) - 1) := by
  have hf1 : ∀ b', Y.Next a b' → f b' = 1 := by
    intro b' hb'
    by_cases hY : Y.Branched
    · exact firstArrival_eq_one hY ha f hf b' (next_mem_arr hb')
    · have hc : Y.IsCycle := not_branched_iff.1 hY
      rw [(next_iff hc ha).1 hb']
      exact cycle_firstArrival hc ha f hf
  calc ∑ b' ∈ Y.arr, Y.walk b' a * f b' * Y.walk b' a
      = ∑ b' ∈ Y.arr, Y.walk b' a * (1 / ((Y.d a.1 : ℚ) - 1)) := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases h : Y.Next a b'
        · rw [hf1 b' h, walk_of_next h]
          ring
        · rw [walk_of_not_next h]
          ring
    _ = 1 / ((Y.d a.1 : ℚ) - 1) := by rw [← Finset.sum_mul, walk_col_sum_arr ha, one_mul]

variable (Y) in
/-- **The reading within one sense of a simple cycle** (specified). For the turn `e = (o, k → h)`, the walk
in the sense of `(o, k)`: the two own arrivals of `e` in that sense, `(o, k)` and the arrival at the far end
of `h`, are compared with every other arrival of the sense (reading `2`), and a departure along `h` from
the point one line back along `k` (the target in that sense) adds one. -/
noncomputable def senseReading (e : RestEnergy.Turn) (c : Flag) : ℕ :=
  (if c = e.1.1 ∨ c = e.target then 0 else 2) +
    (if c.1 = step e.1.1.1 e.1.1.2 ∧ (Y.next c).2 = e.1.2 then 1 else 0)

/-- **The count per return within one sense of a simple cycle is `2(m - 2)`.** If `v` solves the equations
of first passage to `(o, k)` within its class, every arrival of the class occurs once per return, and the
reading summed over a return is `2(m - 2)`. -/
theorem cycle_count (hY : Y.IsCycle) {e : RestEnergy.Turn} (he : e ∈ Y.turns) (v : Flag → ℚ)
    (hv : ∀ c ∈ Y.cls e.1.1, c ≠ e.1.1 →
      v c = Y.walk c e.1.1 + ∑ c' ∈ (Y.cls e.1.1).erase e.1.1, Y.walk c c' * v c') :
    ∑ c ∈ (Y.cls e.1.1).erase e.1.1, (Y.senseReading e c : ℚ) * v c + (Y.senseReading e e.1.1 : ℚ) =
      2 * ((Y.m : ℚ) - 2) := by
  have ha : e.1.1 ∈ Y.arr := (mem_turns.1 he).1
  obtain ⟨hcard, hone, hdisj, hunion, hreach⟩ := cycle_classes hY ha
  have hpred : ∀ c ∈ Y.cls e.1.1, ∀ p, Y.Next p c → p ∈ Y.cls e.1.1 := by
    intro c hc p hp
    have hpA : p ∈ Y.arr := Next.mem_arr hp
    rw [← hunion] at hpA
    rcases Finset.mem_union.1 hpA with h | h
    · exact h
    · exfalso
      have hc2 : c ∈ Y.cls (rev e.1.1) := (cls_closed _).2 p h c hp
      exact Finset.disjoint_left.1 hdisj hc hc2
  have hrow : ∀ i ∈ Y.cls e.1.1, ∑ j ∈ Y.cls e.1.1, Y.walk i j * 1 = 1 := by
    intro i hi
    simp only [mul_one]
    calc ∑ j ∈ Y.cls e.1.1, Y.walk i j = ∑ j ∈ Y.arr, Y.walk i j :=
          Finset.sum_subset (cls_closed _).1 fun j _ hj =>
            walk_of_not_next fun hn => hj (hpred i hi j hn)
      _ = 1 := walk_row_sum_arr (mem_cls.1 hi).1
  have hcol : ∀ j ∈ Y.cls e.1.1, ∑ i ∈ Y.cls e.1.1, Y.walk i j = 1 := by
    intro j hj
    calc ∑ i ∈ Y.cls e.1.1, Y.walk i j = ∑ i ∈ Y.arr, Y.walk i j :=
          Finset.sum_subset (cls_closed _).1 fun i _ hi =>
            walk_of_not_next fun hn => hi ((cls_closed _).2 j hj i hn)
      _ = 1 := walk_col_sum_arr (mem_cls.1 hj).1
  have hirr : ∀ S ⊆ Y.cls e.1.1, S.Nonempty →
      (∀ j ∈ S, ∀ i ∈ Y.cls e.1.1, 0 < Y.walk i j → i ∈ S) → S = Y.cls e.1.1 := by
    intro S hS hne hcl
    apply Finset.Subset.antisymm hS
    obtain ⟨s, hs⟩ := hne
    intro x hx
    have key : ∀ y, Relation.ReflTransGen Y.Next s y → y ∈ Y.cls e.1.1 → y ∈ S := by
      intro y hy
      induction hy with
      | refl => exact fun _ => hs
      | tail _ hyz ih =>
        intro hz
        have hyc := hpred _ hz _ hyz
        exact hcl _ (ih hyc) _ hz (walk_pos_iff.2 hyz)
    exact key x (hreach s (hS hs) x hx) hx
  have hv1 : ∀ c ∈ Y.cls e.1.1, c ≠ e.1.1 → v c = 1 := by
    intro c hc hce
    have h := firstPassage_eq (Y.cls e.1.1) Y.walk (fun _ => (1 : ℚ)) walk_nonneg
      (fun _ _ => one_pos) hrow hirr hcol (self_mem_cls ha) v hv c hc hce
    rw [h]
    norm_num
  have hna : e.target ∈ Y.cls e.1.1 := by
    have ht : e.target = Y.next e.1.1 := (next_iff hY ha).1 (mem_turns_iff_next.1 he)
    rw [ht]
    exact mem_cls.2 ⟨next_mem_arr' hY ha, Relation.ReflTransGen.single ((next_iff hY ha).2 rfl)⟩
  have hne : e.target ≠ e.1.1 := fun h => step_ne e.1.1.1 e.1.2 (congrArg Prod.fst h)
  have hsum1 : ∑ c ∈ (Y.cls e.1.1).erase e.1.1, (Y.senseReading e c : ℚ) * v c +
      (Y.senseReading e e.1.1 : ℚ) = ∑ c ∈ Y.cls e.1.1, (Y.senseReading e c : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (self_mem_cls ha), add_comm]
    congr 1
    exact Finset.sum_congr rfl fun c hc => by
      rw [hv1 c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc), mul_one]
  have hsplit : ∀ c ∈ Y.cls e.1.1, (Y.senseReading e c : ℚ) =
      2 - (if c = e.1.1 ∨ c = e.target then (2 : ℚ) else 0) := by
    intro c hc
    have h0 : ¬ (c.1 = step e.1.1.1 e.1.1.2 ∧ (Y.next c).2 = e.1.2) := by
      rintro ⟨h1, h2⟩
      have hcA : c ∈ Y.arr := (mem_cls.1 hc).1
      have hck : c.2 ≠ e.1.1.2 := by
        intro hk
        have hcr : c = rev e.1.1 := Prod.ext h1 hk
        exact ((hone e.1.1 ha).1 (self_mem_cls ha)) (hcr ▸ hc)
      have hkJ : e.1.1.2 ∈ Y.J c.1 := by
        rw [h1]
        exact mem_J_step.2 (mem_arr.1 ha)
      have hm : e.1.1.2 ∈ (Y.J c.1).erase c.2 := Finset.mem_erase.2 ⟨Ne.symm hck, hkJ⟩
      rw [erase_eq_other hY hcA, Finset.mem_singleton] at hm
      exact e.2 (h2.symm.trans hm.symm)
    simp only [senseReading, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      ite_eq_right h0, add_zero]
    split_ifs <;> norm_num
  have hf : (Y.cls e.1.1).filter (fun c => c = e.1.1 ∨ c = e.target) = {e.1.1, e.target} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨self_mem_cls ha, Or.inl rfl⟩
      · exact ⟨hna, Or.inr rfl⟩
  rw [hsum1, Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, hcard,
    ← Finset.sum_filter, hf, Finset.sum_const, Finset.card_pair_eq_two_iff.2 hne.symm, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

end ClosedShape

/-! ## The relabellings -/

theorem even_symmDiff_even : ∀ s t : Finset (Fin 5), Even s.card → Even t.card →
    Even (symmDiff s t).card := by
  decide +kernel

/-- A relabelling of the sixteen points: a permutation `σ` of the five labels followed by the translation
by the point `a`, `x ↦ σ(x) △ a`. -/
def relabel (σ : Equiv.Perm (Fin 5)) (a : Vtx) (x : Vtx) : Vtx :=
  ⟨symmDiff (x.1.map σ.toEmbedding) a.1,
    even_symmDiff_even _ _ (by rw [Finset.card_map]; exact x.2) a.2⟩

/-- A relabelling carries the step along `i` to the step along `σ i`. -/
theorem relabel_step (σ : Equiv.Perm (Fin 5)) (a x : Vtx) (i : Fin 5) :
    relabel σ a (step x i) = step (relabel σ a x) (σ i) := by
  apply Subtype.ext
  show symmDiff ((symmDiff x.1 (g i)).map σ.toEmbedding) a.1 =
    symmDiff (symmDiff (x.1.map σ.toEmbedding) a.1) (g (σ i))
  ext t
  have hσ : σ.symm t = i ↔ t = σ i := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp only [Finset.mem_symmDiff, Finset.mem_map_equiv, g, Finset.mem_erase, Finset.mem_univ,
    and_true, ne_eq, hσ]
  tauto

theorem relabel_injective (σ : Equiv.Perm (Fin 5)) (a : Vtx) : Function.Injective (relabel σ a) := by
  intro x y h
  have h1 : symmDiff (x.1.map σ.toEmbedding) a.1 = symmDiff (y.1.map σ.toEmbedding) a.1 :=
    congrArg Subtype.val h
  exact Subtype.ext (Finset.map_injective σ.toEmbedding (symmDiff_left_inj.1 h1))

theorem map_lineOf (σ : Equiv.Perm (Fin 5)) (a : Vtx) (b : Flag) :
    Sym2.map (relabel σ a) (lineOf b) = lineOf (relabel σ a b.1, σ b.2) := by
  rw [lineOf, lineOf, Sym2.map_mk, relabel_step]

/-- A relabelling carries the forty lines onto themselves. -/
theorem image_edgeFinset (σ : Equiv.Perm (Fin 5)) (a : Vtx) :
    G.edgeFinset.image (Sym2.map (relabel σ a)) = G.edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨b, rfl⟩ := exists_lineOf he0
    rw [map_lineOf]
    exact lineOf_mem_edgeFinset _
  · exact (Finset.card_image_of_injective _ (Sym2.map.injective (relabel_injective σ a))).ge

/-- **The forty shapes with one line absent are carried into one another by the relabellings**: for any two
lines `e`, `e'` there is a permutation `σ` of the five labels and a point `a` such that the relabelling
`x ↦ σ(x) △ a` carries the whole without `e` onto the whole without `e'`. -/
theorem oneAbsent_relabel {e e' : Sym2 Vtx} (he : e ∈ G.edgeFinset) (he' : e' ∈ G.edgeFinset) :
    ∃ (σ : Equiv.Perm (Fin 5)) (a : Vtx),
      (G.edgeFinset.erase e).image (Sym2.map (relabel σ a)) = G.edgeFinset.erase e' := by
  obtain ⟨b, rfl⟩ := exists_lineOf he
  obtain ⟨b', rfl⟩ := exists_lineOf he'
  obtain ⟨a, ha⟩ : ∃ a : Vtx, a.1 = symmDiff (b.1.1.map (Equiv.swap b.2 b'.2).toEmbedding) b'.1.1 :=
    ⟨⟨_, even_symmDiff_even _ _ (by rw [Finset.card_map]; exact b.1.2) b'.1.2⟩, rfl⟩
  refine ⟨Equiv.swap b.2 b'.2, a, ?_⟩
  have hb1 : relabel (Equiv.swap b.2 b'.2) a b.1 = b'.1 := by
    apply Subtype.ext
    show symmDiff (b.1.1.map (Equiv.swap b.2 b'.2).toEmbedding) a.1 = b'.1.1
    rw [ha, symmDiff_symmDiff_cancel_left]
  have hσ : (Equiv.swap b.2 b'.2) b.2 = b'.2 := Equiv.swap_apply_left _ _
  have hmap : Sym2.map (relabel (Equiv.swap b.2 b'.2) a) (lineOf b) = lineOf b' := by
    rw [map_lineOf, hb1, hσ]
  rw [Finset.image_erase (Sym2.map.injective (relabel_injective _ a)), image_edgeFinset, hmap]

/-- Distinct lines leave distinct shapes: the shapes with one line absent are forty, one for each line. -/
theorem erase_edgeFinset_inj {e e' : Sym2 Vtx} (he : e ∈ G.edgeFinset)
    (h : G.edgeFinset.erase e = G.edgeFinset.erase e') : e = e' := by
  by_contra hne
  have hm : e ∈ G.edgeFinset.erase e' := Finset.mem_erase.2 ⟨hne, he⟩
  rw [← h] at hm
  exact Finset.notMem_erase e _ hm

theorem card_oneAbsent : (G.edgeFinset).card = 40 := card_edges

end ClosedDescription.ClosedShapes

