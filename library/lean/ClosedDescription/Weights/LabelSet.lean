import Mathlib
import Problem.Graph
import ClosedDescription.Turns.TurnWalk

/-!
# The labels of an end

The joint outcomes are the sixteen sets of an even number of the five lines (`Problem.Graph.Vtx`); the line `t`
carries an outcome `y` to the outcome `step y t`. A set `Y` of joint outcomes, the labels of an end, is read in
two ways.

* On the walk: each of the arrivals `(S, t)` at an outcome `S ∈ Y` has the weight `1 / (5 |Y|)`, and it leaves
  along each line `s ≠ t` with the entry of the matrix of the turns, one over the number of the other lines
  (`turnWalk_entry`); the same weights are the matrix of the turns applied to the weights of the arrivals
  (`nextWeight_eq_turnWalk`). The next outcome is `y` with the weight `linesInto Y y / (5 |Y|)`, where
  `linesInto Y y` counts the lines that carry `y` to an outcome of `Y` (`nextWeight_eq`); two such arrivals give
  the same outcome of `Y` with `walkReading Y`, the sum over `y ∈ Y` of the square of that weight
  (`walkReading_eq`).
* At the endpoint: what stays at the junction of the five lines, squared, over the number of the labels
  (`endReading`); the diagonal entry of the junction is the same on every line (`endReading_eq_line`), and
  `endReading Y = (9/25) / |Y|` (`endReading_eq`).

* **The unknown**: the set `Y` of the labels of an end.
* **The equation**: `Y` is kept by every renaming of the five lines, `Y.image (rename π) = Y` for all `π`, and
  the two readings agree, `walkReading Y = endReading Y`.
* **The solution**: a set that every renaming keeps is a union of the classes by the number of lines, none, two
  or four (`kept_iff_union`, `eq_byLines_of_kept`); of the seven such sets that are not empty, the readings agree
  on the ten outcomes with two lines and on no other (`labels_unique`): `3` lines into the set from each of
  them (`linesInto_twoLine`), and both readings `9/250` (`walkReading_twoLine`, `endReading_twoLine`).

The control: without the renamings the equation does not fix the set. The eight outcomes on which two given
lines answer alike solve it as well, with both readings `9/200`, and they are not the ten
(`not_unique_without_renamings`); they are not kept by every renaming (`alike_not_kept`).

Thing: the sixteen joint outcomes with their five lines (`Problem.Graph`), the renamings of the five lines, the matrix of the turns and the junction of the five lines (`TurnWalk`).
Unknown: the set of the joint outcomes that are the labels of an end.
Uses: `Problem.Graph` (`Vtx`, `Flag`, `g`, `step`, `exists_g_iff`); `TurnWalk.Turn`, `TurnWalk.Turn.target`, `TurnWalk.sum_turn`, `TurnWalk.otherLines`, `TurnWalk.card_otherLines`, `TurnWalk.turnWalk`, `TurnWalk.turnWalk_apply`, `TurnWalk.turnWalk_row_sum`, `TurnWalk.mulVec_apply_eq`, `TurnWalk.junctionFive`, `TurnWalk.junctionFive_apply`; Mathlib.
Gives: `rename`, `card_rename`, `rename_step`, `linesInto`, `nextWeight`, `nextWeight_eq_turnWalk`, `nextWeight_eq`, `walkReading`, `walkReading_eq`, `endReading`, `endReading_eq`, `twoLine`, `card_twoLine`, `kept_iff_union`, `labels_unique`, `linesInto_twoLine`, `walkReading_twoLine`, `endReading_twoLine`, `alike`, `not_unique_without_renamings`, `alike_not_kept`.
-/

namespace ClosedDescription.LabelSet

open Problem.Graph

/-! ## The renamings of the lines on the joint outcomes -/

/-- The image of a joint outcome under a renaming of the lines. -/
def rename (π : Equiv.Perm (Fin 5)) (S : Vtx) : Vtx :=
  ⟨S.1.image π, by rw [Finset.card_image_of_injective _ π.injective]; exact S.2⟩

theorem rename_val (π : Equiv.Perm (Fin 5)) (S : Vtx) : (rename π S).1 = S.1.image π := rfl

/-- **A renaming keeps the number of lines.** -/
theorem card_rename (π : Equiv.Perm (Fin 5)) (S : Vtx) : (rename π S).1.card = S.1.card :=
  Finset.card_image_of_injective _ π.injective

/-- A renaming carries the four lines other than `t` to the four lines other than `π t`. -/
theorem image_g (π : Equiv.Perm (Fin 5)) (t : Fin 5) : (g t).image π = g (π t) := by
  ext x
  simp only [g, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact fun e => hy (π.injective e)
  · intro hx
    refine ⟨π.symm x, fun e => hx ?_, π.apply_symm_apply x⟩
    rw [← e, π.apply_symm_apply]

/-- **A renaming commutes with the steps**: the image of the outcome to which the line `t` carries `S` is the
outcome to which the line `π t` carries the image of `S`. -/
theorem rename_step (π : Equiv.Perm (Fin 5)) (S : Vtx) (t : Fin 5) :
    rename π (step S t) = step (rename π S) (π t) := by
  apply Subtype.ext
  show (symmDiff S.1 (g t)).image π = symmDiff (S.1.image π) (g (π t))
  rw [Finset.image_symmDiff _ _ π.injective, image_g]

/-- The renaming by the inverse undoes a renaming. -/
theorem rename_symm (π : Equiv.Perm (Fin 5)) (S : Vtx) : rename π (rename π.symm S) = S := by
  apply Subtype.ext
  show (S.1.image π.symm).image π = S.1
  rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

/-- A renaming is undone by the renaming by its inverse. -/
theorem rename_symm_left (π : Equiv.Perm (Fin 5)) (S : Vtx) : rename π.symm (rename π S) = S := by
  apply Subtype.ext
  show (S.1.image π).image π.symm = S.1
  rw [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]

/-! ## The steps -/

/-- The step along a line is its own inverse. -/
theorem step_step (S : Vtx) (t : Fin 5) : step (step S t) t = S :=
  Subtype.ext (by simp only [step, symmDiff_symmDiff_cancel_right])

theorem step_eq_iff {S y : Vtx} {t : Fin 5} : step S t = y ↔ S = step y t := by
  constructor
  · rintro rfl
    exact (step_step S t).symm
  · rintro rfl
    exact step_step y t

/-! ## The reading on the walk -/

/-- The number of the lines that carry the outcome `y` to an outcome of `Y`. -/
def linesInto (Y : Finset Vtx) (y : Vtx) : ℕ :=
  (Finset.univ.filter fun t : Fin 5 => step y t ∈ Y).card

/-- **The reading on the walk**: the sum over the outcomes `y ∈ Y` of the square of the number of the lines
that carry `y` into `Y`, over the number of the lines times the number of the outcomes of `Y`. -/
def walkReading (Y : Finset Vtx) : ℚ :=
  ∑ y ∈ Y, ((linesInto Y y : ℚ) / (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)) ^ 2

/-- The weight of an arrival `x = (S, t)`: one over the number of the lines times the number of the outcomes
of `Y` when the outcome `S` lies in `Y`, and zero otherwise. -/
def arrivalWeight (Y : Finset Vtx) (x : Flag) : ℚ :=
  if x.1 ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0

/-- The weight with which the next outcome is `y`: every turn `τ`, an arrival `τ.1.1 = (S, t)` and a line of
departure `τ.1.2 ≠ t`, carries the weight of its arrival times one over the number of the lines other than `t`,
the entry of the matrix of the turns (`turnWalk_entry`), and leads to the outcome `step S τ.1.2`. -/
def nextWeight (Y : Finset Vtx) (y : Vtx) : ℚ :=
  ∑ τ : TurnWalk.Turn, if (TurnWalk.Turn.target τ).1 = y then
    arrivalWeight Y τ.1.1 * ((TurnWalk.otherLines τ.1.1.2).card : ℚ)⁻¹ else 0

/-- **The entry of the matrix of the turns** on a turn `τ'` that starts at the arrival to which the turn `τ`
leads is one over the number of the lines other than the line of that arrival. -/
theorem turnWalk_entry (τ' τ : TurnWalk.Turn) (h : τ'.1.1 = TurnWalk.Turn.target τ) :
    TurnWalk.turnWalk τ' τ = ((TurnWalk.otherLines τ'.1.1.2).card : ℚ)⁻¹ := by
  rw [TurnWalk.turnWalk_apply, ite_eq_left h, TurnWalk.card_otherLines]
  norm_num

/-- The weight of the arrival to which a turn leads, shared equally among the turns that lead there (one for
each line other than the line of that arrival). -/
def turnWeight (Y : Finset Vtx) (τ : TurnWalk.Turn) : ℚ :=
  arrivalWeight Y (TurnWalk.Turn.target τ) * ((TurnWalk.otherLines τ.1.2).card : ℚ)⁻¹

/-- **The next outcome by the matrix of the turns**: the weight with which the next outcome is `y` is the sum,
over the turns that lead to `y`, of the matrix of the turns applied to the weights of the arrivals shared among
the turns that lead to them (the rows of the matrix add up to one). -/
theorem nextWeight_eq_turnWalk (Y : Finset Vtx) (y : Vtx) :
    nextWeight Y y = ∑ τ' : TurnWalk.Turn,
      if (TurnWalk.Turn.target τ').1 = y then (TurnWalk.turnWalk.mulVec (turnWeight Y)) τ' else 0 := by
  rw [nextWeight]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  by_cases hy : (TurnWalk.Turn.target τ').1 = y
  · rw [ite_eq_left hy, ite_eq_left hy, TurnWalk.mulVec_apply_eq]
    have hterm : ∀ τ : TurnWalk.Turn, TurnWalk.turnWalk τ' τ * turnWeight Y τ =
        TurnWalk.turnWalk τ' τ * (arrivalWeight Y τ'.1.1 * ((TurnWalk.otherLines τ'.1.1.2).card : ℚ)⁻¹) := by
      intro τ
      by_cases h : τ'.1.1 = TurnWalk.Turn.target τ
      · rw [turnWeight, ← h, TurnWalk.card_otherLines, TurnWalk.card_otherLines]
      · rw [TurnWalk.turnWalk_apply, ite_eq_right h, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.sum_mul, TurnWalk.turnWalk_row_sum, one_mul]
  · rw [ite_eq_right hy, ite_eq_right hy]

/-- From every arrival the other lines are taken with probabilities that add up to one. -/
theorem sum_other_lines (s : Fin 5) (K : ℚ) :
    (∑ t : Fin 5, if s ≠ t then K * ((TurnWalk.otherLines t).card : ℚ)⁻¹ else 0) = K := by
  have hq : ∀ t : Fin 5, ((TurnWalk.otherLines t).card : ℚ)⁻¹ = 1 / 4 := fun t => by
    rw [TurnWalk.card_otherLines]
    norm_num
  have hcount : ∀ s : Fin 5, (Finset.univ.filter fun t : Fin 5 => s ≠ t).card = 4 := by
    decide +kernel
  simp only [hq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcount]
  push_cast
  ring

/-- A sum over the turns of a function of the outcome of the arrival and of the line of departure, weighted with
the entry of the matrix of the turns, is the sum over the outcomes and the lines. -/
theorem sum_turn_departure (G : Vtx → Fin 5 → ℚ) :
    ∑ τ : TurnWalk.Turn, G τ.1.1.1 τ.1.2 * ((TurnWalk.otherLines τ.1.1.2).card : ℚ)⁻¹ =
      ∑ S : Vtx, ∑ s : Fin 5, G S s := by
  calc ∑ τ : TurnWalk.Turn, G τ.1.1.1 τ.1.2 * ((TurnWalk.otherLines τ.1.1.2).card : ℚ)⁻¹
      = ∑ x : Flag, ∑ s : Fin 5,
          if s ≠ x.2 then G x.1 s * ((TurnWalk.otherLines x.2).card : ℚ)⁻¹ else 0 :=
        TurnWalk.sum_turn (fun x s => G x.1 s * ((TurnWalk.otherLines x.2).card : ℚ)⁻¹)
    _ = ∑ S : Vtx, ∑ t : Fin 5, ∑ s : Fin 5,
          if s ≠ t then G S s * ((TurnWalk.otherLines t).card : ℚ)⁻¹ else 0 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ S : Vtx, ∑ s : Fin 5, ∑ t : Fin 5,
          if s ≠ t then G S s * ((TurnWalk.otherLines t).card : ℚ)⁻¹ else 0 :=
        Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S : Vtx, ∑ s : Fin 5, G S s :=
        Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun s _ => sum_other_lines s (G S s)

/-- **The weight of the next outcome**: with the weight `1 / (5 |Y|)` on each arrival at an outcome of `Y` and
the entry of the matrix of the turns on each line of departure, the next outcome is `y` with the weight
`linesInto Y y / (5 |Y|)`. -/
theorem nextWeight_eq (Y : Finset Vtx) (y : Vtx) :
    nextWeight Y y = (linesInto Y y : ℚ) / (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card) := by
  have h3 : ∀ s : Fin 5, (∑ S : Vtx, if step S s = y then
      (if S ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0) else 0) =
      if step y s ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0 := by
    intro s
    rw [Fintype.sum_eq_single (step y s)]
    · rw [step_step, ite_eq_left rfl]
    · intro S hS
      exact ite_eq_right fun e => hS (step_eq_iff.1 e)
  calc nextWeight Y y
      = ∑ τ : TurnWalk.Turn, (if step τ.1.1.1 τ.1.2 = y then
          (if τ.1.1.1 ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0) else 0) *
          ((TurnWalk.otherLines τ.1.1.2).card : ℚ)⁻¹ := by
        rw [nextWeight]
        refine Finset.sum_congr rfl fun τ _ => ?_
        show (if step τ.1.1.1 τ.1.2 = y then
          arrivalWeight Y τ.1.1 * ((TurnWalk.otherLines τ.1.1.2).card : ℚ)⁻¹ else 0) = _
        rw [arrivalWeight]
        split_ifs <;> ring
    _ = ∑ S : Vtx, ∑ s : Fin 5, if step S s = y then
          (if S ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0) else 0 :=
        sum_turn_departure (fun S s => if step S s = y then
          (if S ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0) else 0)
    _ = ∑ s : Fin 5, ∑ S : Vtx, if step S s = y then
          (if S ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ s : Fin 5, if step y s ∈ Y then (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)⁻¹ else 0 :=
        Finset.sum_congr rfl fun s _ => h3 s
    _ = (linesInto Y y : ℚ) / (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        rfl

/-- **The reading on the walk is what it is called**: the weight of the next outcome `y` is
`linesInto Y y / (5 |Y|)`, and `walkReading Y` is the sum over `y ∈ Y` of its square, the probability that
two such arrivals give the same outcome of `Y`. -/
theorem walkReading_eq (Y : Finset Vtx) :
    (∀ y, nextWeight Y y = (linesInto Y y : ℚ) / (((Finset.univ : Finset (Fin 5)).card : ℚ) * Y.card)) ∧
      walkReading Y = ∑ y ∈ Y, nextWeight Y y ^ 2 :=
  ⟨nextWeight_eq Y, by
    rw [walkReading]
    exact Finset.sum_congr rfl fun y _ => by rw [nextWeight_eq]⟩

/-- The reading on the walk as one fraction: the sum of the squares of the counts over `25 |Y|²`. -/
theorem walkReading_eq_sum (Y : Finset Vtx) :
    walkReading Y = (∑ y ∈ Y, (linesInto Y y : ℚ) ^ 2) / (25 * (Y.card : ℚ) ^ 2) := by
  rw [walkReading, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.card_univ, Fintype.card_fin, div_pow, mul_pow]
  norm_num

/-! ## The reading at the endpoint -/

/-- **The reading at the endpoint**: what stays at the junction of the five lines, squared, over the number of
the labels. -/
noncomputable def endReading (Y : Finset Vtx) : ℝ :=
  Complex.normSq (TurnWalk.junctionFive 0 0) / Y.card

/-- What stays at the junction is `-3/5` on every line; its square is `9/25`. -/
theorem normSq_junctionFive_self (t : Fin 5) : Complex.normSq (TurnWalk.junctionFive t t) = 9 / 25 := by
  rw [TurnWalk.junctionFive_apply, ite_eq_left rfl]
  have e : (-3 / 5 : ℂ) = ((-3 / 5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.normSq_ofReal]
  norm_num

/-- The reading at the endpoint is the same with the diagonal entry of the junction on any line. -/
theorem endReading_eq_line (Y : Finset Vtx) (t : Fin 5) :
    endReading Y = Complex.normSq (TurnWalk.junctionFive t t) / Y.card := by
  rw [endReading, normSq_junctionFive_self, normSq_junctionFive_self]

/-- The reading at the endpoint as a rational number: `(9/25) / |Y|`. -/
theorem endReading_eq (Y : Finset Vtx) : endReading Y = (((9 / 25 : ℚ) / Y.card : ℚ) : ℝ) := by
  rw [endReading, normSq_junctionFive_self]
  push_cast
  ring

/-- **The equation in the counts**: for a nonempty set the two readings agree exactly when the squares of the
numbers of the lines into the set add up to nine times the number of its outcomes. -/
theorem readings_eq_iff {Y : Finset Vtx} (hne : Y.Nonempty) :
    (walkReading Y : ℝ) = endReading Y ↔ ∑ y ∈ Y, linesInto Y y ^ 2 = 9 * Y.card := by
  have hn : (Y.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne'
  rw [endReading_eq, Rat.cast_inj, walkReading_eq_sum,
    div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)) hn]
  constructor
  · intro h
    have h1 : (∑ y ∈ Y, (linesInto Y y : ℚ) ^ 2) * Y.card = (9 * Y.card) * Y.card := by
      linear_combination h
    have h2 : (∑ y ∈ Y, (linesInto Y y : ℚ) ^ 2) = 9 * Y.card := mul_right_cancel₀ hn h1
    exact_mod_cast h2
  · intro h
    have h2 : (∑ y ∈ Y, (linesInto Y y : ℚ) ^ 2) = 9 * Y.card := by exact_mod_cast h
    rw [h2]
    ring

/-! ## The sets that every renaming keeps -/

/-- The outcomes with two lines. -/
def twoLine : Finset Vtx := Finset.univ.filter fun y => y.1.card = 2

/-- **Ten labels.** -/
theorem card_twoLine : twoLine.card = 10 := by decide +kernel

/-- Every outcome has none, two or four of the five lines. -/
theorem card_cases : ∀ y : Vtx, y.1.card = 0 ∨ y.1.card = 2 ∨ y.1.card = 4 := by decide +kernel

/-- Two exchanges that carry two different lines `a`, `b` to two different lines `c`, `d`. -/
theorem two_swaps : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
    (Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c) a = c ∧
      (Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c) b = d := by
  decide +kernel

/-- **A renaming carries an outcome to every outcome with as many lines.** -/
theorem exists_rename (y y' : Vtx) (h : y.1.card = y'.1.card) :
    ∃ π : Equiv.Perm (Fin 5), rename π y = y' := by
  rcases card_cases y with h0 | h2 | h4
  · refine ⟨1, Subtype.ext ?_⟩
    rw [rename_val, Finset.card_eq_zero.1 h0, Finset.card_eq_zero.1 (h.symm.trans h0), Finset.image_empty]
  · obtain ⟨a, b, hab, hy⟩ := Finset.card_eq_two.1 h2
    obtain ⟨c, d, hcd, hy'⟩ := Finset.card_eq_two.1 (h.symm.trans h2)
    obtain ⟨hac, hbd⟩ := two_swaps a b c d hab hcd
    refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, Subtype.ext ?_⟩
    rw [rename_val, hy, hy', Finset.image_insert, Finset.image_singleton, hac, hbd]
  · obtain ⟨a, ha⟩ := (exists_g_iff y.1).2 h4
    obtain ⟨b, hb⟩ := (exists_g_iff y'.1).2 (h.symm.trans h4)
    refine ⟨Equiv.swap a b, Subtype.ext ?_⟩
    rw [rename_val, ha, hb, image_g, Equiv.swap_apply_left]

/-- **A set that every renaming keeps is a union of the three classes by the number of lines** (none, two,
four), and every such union is kept by every renaming. -/
theorem kept_iff_union (Y : Finset Vtx) :
    (∀ π : Equiv.Perm (Fin 5), Y.image (rename π) = Y) ↔
      ∀ y y' : Vtx, y.1.card = y'.1.card → (y ∈ Y ↔ y' ∈ Y) := by
  constructor
  · intro hY y y' h
    obtain ⟨π, hπ⟩ := exists_rename y y' h
    have hmem : ∀ σ : Equiv.Perm (Fin 5), ∀ z, z ∈ Y → rename σ z ∈ Y := fun σ z hz => by
      rw [← hY σ]
      exact Finset.mem_image_of_mem _ hz
    constructor
    · intro hy
      rw [← hπ]
      exact hmem π y hy
    · intro hy'
      have e : rename π.symm y' = y := by
        rw [← hπ]
        exact rename_symm_left π y
      rw [← e]
      exact hmem π.symm y' hy'
  · intro hcl π
    ext z
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hcl y (rename π y) (card_rename π y).symm).1 hy
    · intro hz
      exact ⟨rename π.symm z, (hcl z (rename π.symm z) (card_rename π.symm z).symm).1 hz,
        rename_symm π z⟩

/-- The outcomes whose number of lines lies in `K`: a union of the classes by the number of lines. -/
def byLines (K : Finset ℕ) : Finset Vtx := Finset.univ.filter fun y => y.1.card ∈ K

/-- A set that every renaming keeps is the union of the classes of the numbers of lines that occur in it. -/
theorem eq_byLines_of_kept {Y : Finset Vtx} (hY : ∀ π : Equiv.Perm (Fin 5), Y.image (rename π) = Y) :
    Y = byLines (Y.image fun y : Vtx => y.1.card) := by
  have hcl := (kept_iff_union Y).1 hY
  ext y
  simp only [byLines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y', hy', hc⟩
    exact (hcl y' y hc).1 hy'

/-- Of the unions of the classes by the number of lines that are not empty, only the outcomes with two lines
satisfy the equation in the counts. -/
theorem byLines_solves_iff : ∀ K ∈ ({0, 2, 4} : Finset ℕ).powerset, (byLines K).Nonempty →
    (∑ y ∈ byLines K, linesInto (byLines K) y ^ 2 = 9 * (byLines K).card ↔ byLines K = twoLine) := by
  decide +kernel

/-- **The labels of an end are the ten outcomes with two lines.** Of the nonempty sets of joint outcomes that
every renaming of the lines keeps, the reading on the walk equals the reading at the endpoint exactly for the
outcomes with two lines. -/
theorem labels_unique {Y : Finset Vtx} (hne : Y.Nonempty)
    (hY : ∀ π : Equiv.Perm (Fin 5), Y.image (rename π) = Y) :
    (walkReading Y : ℝ) = endReading Y ↔ Y = twoLine := by
  have hK : Y = byLines (Y.image fun y : Vtx => y.1.card) := eq_byLines_of_kept hY
  have hKsub : (Y.image fun y : Vtx => y.1.card) ∈ ({0, 2, 4} : Finset ℕ).powerset := by
    rw [Finset.mem_powerset]
    intro n hn
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    rcases card_cases y with e | e | e <;> simp [e]
  have key := byLines_solves_iff _ hKsub (by rw [← hK]; exact hne)
  rw [← hK] at key
  rw [readings_eq_iff hne]
  exact key

/-! ## The values -/

/-- Three lines carry each outcome with two lines to an outcome with two lines. -/
theorem linesInto_twoLine {y : Vtx} (hy : y ∈ twoLine) : linesInto twoLine y = 3 := by
  have key : ∀ y : Vtx, y ∈ twoLine → linesInto twoLine y = 3 := by decide +kernel
  exact key y hy

/-- The reading on the walk of the ten outcomes with two lines: `9/250`. -/
theorem walkReading_twoLine : walkReading twoLine = 9 / 250 := by
  have e : ∀ y ∈ twoLine, ((linesInto twoLine y : ℚ) /
      (((Finset.univ : Finset (Fin 5)).card : ℚ) * twoLine.card)) ^ 2 = (3 / 50) ^ 2 := by
    intro y hy
    rw [linesInto_twoLine hy, card_twoLine, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [walkReading, Finset.sum_congr rfl e, Finset.sum_const, card_twoLine, nsmul_eq_mul]
  norm_num

/-- The reading at the endpoint of the ten outcomes with two lines: `9/250`. -/
theorem endReading_twoLine : endReading twoLine = 9 / 250 := by
  rw [endReading, normSq_junctionFive_self, card_twoLine]
  norm_num

/-! ## The control: without the renamings -/

/-- The outcomes on which the lines `h` and `k` answer alike: those that hold both or neither. -/
def alike (h k : Fin 5) : Finset Vtx := Finset.univ.filter fun y => (h ∈ y.1 ↔ k ∈ y.1)

/-- **The control.** The eight outcomes on which two given lines answer alike are not the ten outcomes with two
lines, and they solve the equation: both readings are `9/200`. Without the renamings the equation does not fix
the set. -/
theorem not_unique_without_renamings {h k : Fin 5} (hhk : h ≠ k) :
    (alike h k).card = 8 ∧ alike h k ≠ twoLine ∧ walkReading (alike h k) = 9 / 200 ∧
      endReading (alike h k) = 9 / 200 ∧ (walkReading (alike h k) : ℝ) = endReading (alike h k) := by
  have hcard : ∀ h k : Fin 5, h ≠ k → (alike h k).card = 8 := by decide +kernel
  have hlines : ∀ h k : Fin 5, h ≠ k → ∀ y ∈ alike h k, linesInto (alike h k) y = 3 := by decide +kernel
  have hne : ∀ h k : Fin 5, h ≠ k → alike h k ≠ twoLine := by decide +kernel
  have hw : walkReading (alike h k) = 9 / 200 := by
    have e : ∀ y ∈ alike h k, ((linesInto (alike h k) y : ℚ) /
        (((Finset.univ : Finset (Fin 5)).card : ℚ) * (alike h k).card)) ^ 2 = (3 / 40) ^ 2 := by
      intro y hy
      rw [hlines h k hhk y hy, hcard h k hhk, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [walkReading, Finset.sum_congr rfl e, Finset.sum_const, hcard h k hhk, nsmul_eq_mul]
    norm_num
  have he : endReading (alike h k) = 9 / 200 := by
    rw [endReading, normSq_junctionFive_self, hcard h k hhk]
    norm_num
  refine ⟨hcard h k hhk, hne h k hhk, hw, he, ?_⟩
  rw [hw, he]
  norm_num

/-- The eight outcomes on which two lines answer alike are not kept by every renaming. -/
theorem alike_not_kept {h k : Fin 5} (hhk : h ≠ k) :
    ¬ ∀ π : Equiv.Perm (Fin 5), (alike h k).image (rename π) = alike h k := by
  intro hkept
  obtain ⟨hcard, hne, -, -, heq⟩ := not_unique_without_renamings hhk
  have hnon : (alike h k).Nonempty := by
    rw [← Finset.card_pos, hcard]
    norm_num
  exact hne ((labels_unique hnon hkept).1 heq)

end ClosedDescription.LabelSet
