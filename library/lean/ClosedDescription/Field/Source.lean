import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy

/-!
# The field of a source

A change of line produces a signed difference between two joint outcomes: a source. Its field is derived
from the balance of the passages along the lines.

**The passage balance.** On a graph with `d` lines at every point a source `b` is spread equally over the
`d` first lines; every later change of line has `d - 1` exits, each with the weight `z/(d - 1)`. With
`f x y` what passes along the line from `x` to `y` and `a x` what arrives at `x`,

  `f x y = b x / d + z/(d - 1) (a x - f y x)`          (`PassageBalance`).

For `0 ≤ z < 1` it has exactly one solution (`passage_exists`, `passage_unique`).

**The source equation.** Eliminating the directed passages leaves one equation on the points,

  `(L - s) φ = b`,   `L = d - A`,   `s = d - (d - 1)/z - z`          (`source_equation`),

and the net passage along a line is the difference of the field, `f x y - f y x = (d - 1 + z)/(d z)
(φ x - φ y)` (`passage_flow`); at `z = 1` the net passage out of any set of points is the source inside
it (`passage_gauss`). A second source reads the field of the first as the first reads the field of the
second (`reading_reciprocal`).

**The two readings on the graph of the sixteen joint outcomes** (`d = 5`, `s = 5 - 4/z - z`). For the source
of a turn, `b = δ_F - δ_o`, every solution of the source equation reads at the turn's own two points
`(3/2)/(4 - s) + (1/2)/(8 - s)` (`reading_emitting_turn`), and at a turn on two of the three other lines
`2/((4 - s)(8 - s))` (`reading_second_turn`): at `s = 0` they are `7/16` and `1/16`.

Thing: a change of line as a source, read by a second change of line.
Unknown: the field of a source.
Uses: `Problem.Graph.G`, `RestEnergy.laplacian`, `RestEnergy.source`, `RestEnergy.response`.
Gives: `PassageBalance`, `source_equation`, `passage_flow`, `passage_gauss`, `reading_reciprocal`,
`reading_emitting_turn`, `reading_second_turn`.
-/

namespace ClosedDescription.Source

open Finset Matrix Problem.Graph ClosedDescription.RestEnergy

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- What arrives at `x`: the passages along the lines into `x`. -/
def arrivals (f : V → V → ℝ) (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, f y x

/-- **The passage balance** on a graph with `d` lines at every point. -/
def PassageBalance (d : ℕ) (b : V → ℝ) (z : ℝ) (f : V → V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → f x y = b x / d + z / (d - 1) * (arrivals G f x - f y x)

/-- The potential of the passages. -/
noncomputable def potential (d : ℕ) (b : V → ℝ) (z : ℝ) (f : V → V → ℝ) (x : V) : ℝ :=
  ((d - 1) * b x + d * z * arrivals G f x) / (d * (d - 1 - z))

/-- The field of the source: the potential rescaled. -/
noncomputable def field (d : ℕ) (b : V → ℝ) (z : ℝ) (f : V → V → ℝ) (x : V) : ℝ :=
  d * z / (d - 1 + z) * potential G d b z f x

/-- The passage balance as one linear map on the functions on pairs of points, `g ↦ g - T g`: `T`
carries what arrives at `x` on to the line from `x` to `y`, with the weight `z/(d - 1)`, leaving out
the line back from `y`; on pairs that are not joined `T g` vanishes. -/
noncomputable def balanceMap (d : ℕ) (z : ℝ) : (V → V → ℝ) →ₗ[ℝ] (V → V → ℝ) where
  toFun g x y := g x y - if G.Adj x y then z / (d - 1) * (arrivals G g x - g y x) else 0
  map_add' g g' := by
    funext x y
    simp only [Pi.add_apply, arrivals, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c g := by
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, arrivals, ← Finset.mul_sum]
    split_ifs <;> ring

variable {G} {d : ℕ} {b : V → ℝ} {z : ℝ} {f f' : V → V → ℝ}

omit [DecidableEq V] in
/-- A neighbour is joined. -/
theorem adj_of_mem_nbr {x y : V} (h : y ∈ G.neighborFinset x) : G.Adj x y := by
  simpa using h

omit [DecidableEq V] in
/-- A joined point is a neighbour. -/
theorem mem_nbr_of_adj {x y : V} (h : G.Adj x y) : y ∈ G.neighborFinset x := by
  simpa using h

omit [DecidableEq V] in
/-- With `d` lines at every point, every point has `d` neighbours. -/
theorem card_nbr (hreg : G.IsRegularOfDegree d) (x : V) : (G.neighborFinset x).card = d := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact hreg.degree_eq x

/-- What arrives at `x` along the lines other than the line from `y`. -/
theorem arrivals_sub (f : V → V → ℝ) {x y : V} (hxy : G.Adj x y) :
    arrivals G f x - f y x = ∑ w ∈ (G.neighborFinset x).erase y, f w x := by
  rw [Finset.sum_erase_eq_sub (mem_nbr_of_adj hxy)]
  rfl

omit [DecidableEq V] in
/-- The map of the balance at a pair of points. -/
theorem balanceMap_apply (g : V → V → ℝ) (x y : V) :
    balanceMap G d z g x y =
      g x y - if G.Adj x y then z / (d - 1) * (arrivals G g x - g y x) else 0 := rfl

/-- For `0 ≤ z < 1` the passage balance has at most one solution on the lines. -/
theorem passage_unique (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hf : PassageBalance G d b z f) (hf' : PassageBalance G d b z f') :
    ∀ x y, G.Adj x y → f x y = f' x y := by
  intro x y hxy
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hd1' : (d : ℝ) - 1 ≠ 0 := hd1.ne'
  -- the joined pairs, and among them one with the greatest difference
  obtain ⟨p, hpE, hp⟩ := Finset.exists_max_image (univ.filter fun q : V × V => G.Adj q.1 q.2)
    (fun q => |f q.1 q.2 - f' q.1 q.2|) ⟨(x, y), by simpa using hxy⟩
  have memE : ∀ u v, G.Adj u v → (u, v) ∈ univ.filter fun q : V × V => G.Adj q.1 q.2 :=
    fun u v h => by simpa using h
  have hpadj : G.Adj p.1 p.2 := by simpa using hpE
  -- every difference along a line is at most `z` times the greatest
  have hle : ∀ u v, G.Adj u v → |f u v - f' u v| ≤ z * |f p.1 p.2 - f' p.1 p.2| := by
    intro u v huv
    have e : f u v - f' u v =
        z / (d - 1) * ∑ w ∈ (G.neighborFinset u).erase v, (f w u - f' w u) := by
      rw [hf u v huv, hf' u v huv, Finset.sum_sub_distrib, ← arrivals_sub f huv,
        ← arrivals_sub f' huv]
      ring
    have hc : (((G.neighborFinset u).erase v).card : ℝ) = d - 1 := by
      rw [Finset.card_erase_of_mem (mem_nbr_of_adj huv), card_nbr hreg u,
        Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hsum : |∑ w ∈ (G.neighborFinset u).erase v, (f w u - f' w u)| ≤
        (d - 1) * |f p.1 p.2 - f' p.1 p.2| :=
      calc |∑ w ∈ (G.neighborFinset u).erase v, (f w u - f' w u)|
          ≤ ∑ w ∈ (G.neighborFinset u).erase v, |f w u - f' w u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ w ∈ (G.neighborFinset u).erase v, |f p.1 p.2 - f' p.1 p.2| :=
            Finset.sum_le_sum fun w hw =>
              hp (w, u) (memE w u (adj_of_mem_nbr (Finset.mem_of_mem_erase hw)).symm)
        _ = (d - 1) * |f p.1 p.2 - f' p.1 p.2| := by
            rw [Finset.sum_const, nsmul_eq_mul, hc]
    have hk : 0 ≤ z / (d - 1) := div_nonneg hz0 hd1.le
    calc |f u v - f' u v|
        = z / (d - 1) * |∑ w ∈ (G.neighborFinset u).erase v, (f w u - f' w u)| := by
          rw [e, abs_mul, abs_of_nonneg hk]
      _ ≤ z / (d - 1) * ((d - 1) * |f p.1 p.2 - f' p.1 p.2|) :=
          mul_le_mul_of_nonneg_left hsum hk
      _ = z * |f p.1 p.2 - f' p.1 p.2| := by
          linear_combination (z * |f p.1 p.2 - f' p.1 p.2|) * div_self hd1'
  -- the greatest difference is at most `z` times itself, hence zero
  have hM := hle p.1 p.2 hpadj
  have hM0 : |f p.1 p.2 - f' p.1 p.2| ≤ 0 := by
    by_contra hcon
    have hpos : 0 < |f p.1 p.2 - f' p.1 p.2| := not_le.1 hcon
    have h1 : 0 < (1 - z) * |f p.1 p.2 - f' p.1 p.2| := mul_pos (by linarith) hpos
    have h2 : (1 - z) * |f p.1 p.2 - f' p.1 p.2| =
        |f p.1 p.2 - f' p.1 p.2| - z * |f p.1 p.2 - f' p.1 p.2| := by ring
    linarith
  have hxy0 : |f x y - f' x y| ≤ 0 := le_trans (hp (x, y) (memE x y hxy)) hM0
  have h0 : f x y - f' x y = 0 := abs_nonpos_iff.1 hxy0
  linarith

/-- For `0 ≤ z < 1` the passage balance has a solution. -/
theorem passage_exists (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (b : V → ℝ) : ∃ f : V → V → ℝ, PassageBalance G d b z f := by
  -- `g ↦ g - T g` is injective: a balance without source vanishes on the lines
  have hker : ∀ g : V → V → ℝ, balanceMap G d z g = 0 → g = 0 := by
    intro g hg
    have hg' : ∀ x y, g x y = if G.Adj x y then z / (d - 1) * (arrivals G g x - g y x) else 0 := by
      intro x y
      have h := congrFun (congrFun hg x) y
      simp only [balanceMap_apply, Pi.zero_apply] at h
      linarith
    have hbal : PassageBalance G d (fun _ => 0) z g := by
      intro x y hxy
      rw [hg' x y, ite_eq_left hxy]
      simp
    have hbal0 : PassageBalance G d (fun _ => 0) z (fun _ _ => 0) := by
      intro x y _
      simp [arrivals]
    funext x y
    by_cases hxy : G.Adj x y
    · exact passage_unique hreg hd hz0 hz1 hbal hbal0 x y hxy
    · have h := hg' x y
      rw [ite_eq_right hxy] at h
      exact h
  have hinj : Function.Injective (balanceMap G d z) := by
    intro g g' hgg
    have h : balanceMap G d z (g - g') = 0 := by
      rw [map_sub, hgg, sub_self]
    exact sub_eq_zero.1 (hker _ h)
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 hinj)
    (fun x y => if G.Adj x y then b x / d else 0)
  refine ⟨f, fun x y hxy => ?_⟩
  have h := congrFun (congrFun hf x) y
  rw [balanceMap_apply] at h
  simp only [ite_eq_left hxy] at h
  linarith

/-- What leaves a point: `b x + z a x`. -/
theorem sum_passage (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hf : PassageBalance G d b z f)
    (x : V) : ∑ y ∈ G.neighborFinset x, f x y = b x + z * arrivals G f x := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hcard : ((G.neighborFinset x).card : ℝ) = d := by rw [card_nbr hreg x]
  calc ∑ y ∈ G.neighborFinset x, f x y
      = ∑ y ∈ G.neighborFinset x, (b x / d + z / (d - 1) * (arrivals G f x - f y x)) :=
        Finset.sum_congr rfl fun y hy => hf x y (adj_of_mem_nbr hy)
    _ = ((G.neighborFinset x).card : ℝ) * (b x / d) +
          z / (d - 1) * (((G.neighborFinset x).card : ℝ) * arrivals G f x - arrivals G f x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        rfl
    _ = b x + z * arrivals G f x := by
        rw [hcard]
        linear_combination (b x) * div_self hd0 + (z * arrivals G f x) * div_self hd1

/-- The net passage along a line is the difference of the potential. -/
theorem passage_curl (hd : 2 ≤ d) (hz : (d : ℝ) - 1 - z ≠ 0) (hf : PassageBalance G d b z f) {x y : V}
    (hxy : G.Adj x y) : f x y - f y x = potential G d b z f x - potential G d b z f y := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℝ) * (d - 1) * f x y = (d - 1) * b x + d * z * (arrivals G f x - f y x) := by
    rw [hf x y hxy]
    linear_combination ((d - 1) * b x) * div_self hd0 +
      (d * z * (arrivals G f x - f y x)) * div_self hd1
  have h2 : (d : ℝ) * (d - 1) * f y x = (d - 1) * b y + d * z * (arrivals G f y - f x y) := by
    rw [hf y x hxy.symm]
    linear_combination ((d - 1) * b y) * div_self hd0 +
      (d * z * (arrivals G f y - f x y)) * div_self hd1
  unfold potential
  rw [div_sub_div_same, eq_div_iff (mul_ne_zero hd0 hz)]
  linear_combination h1 - h2

/-- **The source equation**: `(L - s) φ = b` with `L = d - A` and `s = d - (d - 1)/z - z`. -/
theorem source_equation (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hz0 : z ≠ 0)
    (hz : (d : ℝ) - 1 - z ≠ 0) (hz' : (d : ℝ) - 1 + z ≠ 0) (hf : PassageBalance G d b z f) (x : V) :
    d * field G d b z f x - ∑ y ∈ G.neighborFinset x, field G d b z f y -
        (d - (d - 1) / z - z) * field G d b z f x = b x := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hcard : ((G.neighborFinset x).card : ℝ) = d := by rw [card_nbr hreg x]
  -- the curl summed over the lines at `x`, with what leaves `x`
  have hsum : ∑ y ∈ G.neighborFinset x, potential G d b z f y =
      d * potential G d b z f x - b x + (1 - z) * arrivals G f x := by
    have h1 : ∑ y ∈ G.neighborFinset x, (f x y - f y x) =
        ∑ y ∈ G.neighborFinset x, (potential G d b z f x - potential G d b z f y) :=
      Finset.sum_congr rfl fun y hy => passage_curl hd hz hf (adj_of_mem_nbr hy)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_passage hreg hd hf x, Finset.sum_const,
      nsmul_eq_mul, hcard] at h1
    have h2 : ∑ y ∈ G.neighborFinset x, f y x = arrivals G f x := rfl
    rw [h2] at h1
    linear_combination h1
  simp only [field]
  rw [← Finset.mul_sum, hsum]
  simp only [potential]
  field_simp
  ring

/-- The net passage along a line is the difference of the field. -/
theorem passage_flow (hd : 2 ≤ d) (hz0 : z ≠ 0) (hz : (d : ℝ) - 1 - z ≠ 0) (hz' : (d : ℝ) - 1 + z ≠ 0)
    (hf : PassageBalance G d b z f) {x y : V} (hxy : G.Adj x y) :
    f x y - f y x = (d - 1 + z) / (d * z) * (field G d b z f x - field G d b z f y) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : (d - 1 + z) / (d * z) * (d * z / (d - 1 + z)) = (1 : ℝ) := by
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd0 hz0) hz')]
    ring
  rw [passage_curl hd hz hf hxy]
  simp only [field]
  linear_combination (-(potential G d b z f x - potential G d b z f y)) * key

/-- At `z = 1` the net passage out of any set of points is the source inside it. -/
theorem passage_gauss (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hf : PassageBalance G d b 1 f)
    (X : Finset V) :
    ∑ x ∈ X, ∑ y ∈ G.neighborFinset x \ X, (f x y - f y x) = ∑ x ∈ X, b x := by
  -- at every point the net passage out along all its lines is the source there
  have hnet : ∀ x, ∑ y ∈ G.neighborFinset x, (f x y - f y x) = b x := by
    intro x
    rw [Finset.sum_sub_distrib, sum_passage hreg hd hf x]
    show b x + 1 * arrivals G f x - arrivals G f x = b x
    ring
  -- the lines inside `X` carry no net passage out of `X`
  have hin : ∑ x ∈ X, ∑ y ∈ G.neighborFinset x ∩ X, (f x y - f y x) = 0 := by
    have e : ∀ x, ∑ y ∈ G.neighborFinset x ∩ X, (f x y - f y x) =
        ∑ y ∈ X, if G.Adj x y then f x y - f y x else 0 := by
      intro x
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp [and_comm]
    simp only [e]
    have hswap : ∑ x ∈ X, ∑ y ∈ X, (if G.Adj x y then f x y - f y x else 0) =
        ∑ y ∈ X, ∑ x ∈ X, (if G.Adj x y then f x y - f y x else 0) := Finset.sum_comm
    have hneg : ∑ y ∈ X, ∑ x ∈ X, (if G.Adj x y then f x y - f y x else 0) =
        -∑ x ∈ X, ∑ y ∈ X, (if G.Adj x y then f x y - f y x else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : G.Adj x y
      · rw [ite_eq_left h, ite_eq_left h.symm]
        ring
      · have h' : ¬ G.Adj y x := fun h'' => h h''.symm
        rw [ite_eq_right h, ite_eq_right h', neg_zero]
    linarith
  have hsplit : ∀ x, ∑ y ∈ G.neighborFinset x \ X, (f x y - f y x) =
      ∑ y ∈ G.neighborFinset x, (f x y - f y x) -
        ∑ y ∈ G.neighborFinset x ∩ X, (f x y - f y x) := by
    intro x
    rw [eq_sub_iff_add_eq, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_sub_distrib, hin, sub_zero]
  exact Finset.sum_congr rfl fun x _ => hnet x

/-- For `0 < z < 1` the level `s` is negative. -/
theorem level_neg (hd : 2 ≤ d) (hz0 : 0 < z) (hz1 : z < 1) : (d : ℝ) - (d - 1) / z - z < 0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hz : z ≠ 0 := hz0.ne'
  have key : (d : ℝ) - (d - 1) / z - z = -((1 - z) * (d - 1 - z)) / z := by
    rw [eq_div_iff hz]
    linear_combination (-((d : ℝ) - 1)) * div_self hz
  rw [key]
  refine div_neg_of_neg_of_pos ?_ hz0
  have : 0 < (1 - z) * (d - 1 - z) := mul_pos (by linarith) (by linarith)
  linarith

/-- **Reciprocity of the reading.** A second source reads the field of the first as the first reads the
field of the second. -/
theorem reading_reciprocal (s : ℝ) (b b' φ φ' : V → ℝ)
    (hφ : ∀ x, G.degree x * φ x - ∑ y ∈ G.neighborFinset x, φ y - s * φ x = b x)
    (hφ' : ∀ x, G.degree x * φ' x - ∑ y ∈ G.neighborFinset x, φ' y - s * φ' x = b' x) :
    ∑ x, b' x * φ x = ∑ x, b x * φ' x := by
  -- the double sum over the lines is symmetric
  have e : ∀ u : V → V → ℝ, ∑ x, ∑ y ∈ G.neighborFinset x, u x y =
      ∑ x, ∑ y, if G.Adj x y then u x y else 0 := by
    intro u
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp
  have hsym : ∑ x, ∑ y ∈ G.neighborFinset x, φ' y * φ x =
      ∑ x, ∑ y ∈ G.neighborFinset x, φ y * φ' x := by
    have e1 : ∑ x, ∑ y ∈ G.neighborFinset x, φ' y * φ x =
        ∑ x, ∑ y, if G.Adj x y then φ' y * φ x else 0 := e fun x y => φ' y * φ x
    have e2 : ∑ x, ∑ y ∈ G.neighborFinset x, φ y * φ' x =
        ∑ x, ∑ y, if G.Adj x y then φ y * φ' x else 0 := e fun x y => φ y * φ' x
    rw [e1, e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj x y
    · rw [ite_eq_left h.symm, ite_eq_left h]
      ring
    · have h' : ¬ G.Adj y x := fun h'' => h h''.symm
      rw [ite_eq_right h', ite_eq_right h]
  have e1 : ∑ x, b' x * φ x = ∑ x, ((G.degree x : ℝ) * φ' x * φ x -
      ∑ y ∈ G.neighborFinset x, φ' y * φ x - s * (φ' x * φ x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hφ' x, ← Finset.sum_mul]
    ring
  have e2 : ∑ x, b x * φ' x = ∑ x, ((G.degree x : ℝ) * φ x * φ' x -
      ∑ y ∈ G.neighborFinset x, φ y * φ' x - s * (φ x * φ' x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hφ x, ← Finset.sum_mul]
    ring
  have h3 : ∑ x, (G.degree x : ℝ) * φ' x * φ x = ∑ x, (G.degree x : ℝ) * φ x * φ' x :=
    Finset.sum_congr rfl fun x _ => by ring
  have h4 : ∑ x, s * (φ' x * φ x) = ∑ x, s * (φ x * φ' x) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]
  simp only [Finset.sum_sub_distrib]
  linarith

end General

/-! ## The two readings on the graph of the sixteen joint outcomes -/

/-- The graph of the joint outcomes has five lines at every point. -/
theorem isRegularOfDegree_five : G.IsRegularOfDegree 5 := by
  intro S
  exact P5a.2.2.1 S

/-- On a vector that adds up to zero, `A² c = 3 c - 2 A c` (from `A² = 3 - 2 A + 2 J`). -/
theorem adj_sq_mulVec (c : Vtx → ℚ) (hc : ∑ x, c x = 0) (S : Vtx) :
    (G.adjMatrix ℚ).mulVec ((G.adjMatrix ℚ).mulVec c) S =
      3 * c S - 2 * (G.adjMatrix ℚ).mulVec c S := by
  have h1 : (G.adjMatrix ℚ).mulVec ((G.adjMatrix ℚ).mulVec c) S =
      ∑ U, (3 * (if S = U then (1 : ℚ) else 0) - 2 * G.adjMatrix ℚ S U + 2) * c U := by
    rw [Matrix.mulVec_mulVec, RestEnergy.mulVec_apply_eq]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Matrix.mul_apply, RestEnergy.adj_sq_sum]
  have h2 : ∑ U, (3 * (if S = U then (1 : ℚ) else 0) - 2 * G.adjMatrix ℚ S U + 2) * c U =
      3 * c S - 2 * ∑ U, G.adjMatrix ℚ S U * c U + 2 * ∑ U, c U := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1, h2, hc, RestEnergy.mulVec_apply_eq]
  ring

/-- On vectors that add up to zero, `(L - s)((7 - s) + A) = (4 - s)(8 - s)`. -/
theorem resolvent_sum_zero (c : Vtx → ℚ) (hc : ∑ x, c x = 0) (s : ℚ) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec ((7 - s) • c + (G.adjMatrix ℚ).mulVec c) =
      ((4 - s) * (8 - s)) • c := by
  funext S
  have hA := adj_sq_mulVec c hc S
  simp only [laplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hA]
  ring

/-- `L - s` is symmetric. -/
theorem shifted_transpose (s : ℚ) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℚ))ᵀ = laplacian - s • (1 : Matrix Vtx Vtx ℚ) := by
  simp only [laplacian, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    SimpleGraph.transpose_adjMatrix]

/-- `L - s` moves across the dot product. -/
theorem shifted_dot (s : ℚ) (u v : Vtx → ℚ) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec u ⬝ᵥ v =
      u ⬝ᵥ (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, shifted_transpose]

/-- `A` moves across the dot product. -/
theorem adj_dot (u v : Vtx → ℚ) :
    (G.adjMatrix ℚ).mulVec u ⬝ᵥ v = u ⬝ᵥ (G.adjMatrix ℚ).mulVec v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, SimpleGraph.transpose_adjMatrix]

/-- **A reading in general.** If `c` adds up to zero and `(L - s) φ = b`, then
`(4 - s)(8 - s) c·φ = (7 - s) c·b + c·A b`. -/
theorem reading_general (c : Vtx → ℚ) (hc : ∑ x, c x = 0) (s : ℚ) (φ b : Vtx → ℚ)
    (hφ : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec φ = b) :
    (4 - s) * (8 - s) * (c ⬝ᵥ φ) = (7 - s) * (c ⬝ᵥ b) + c ⬝ᵥ (G.adjMatrix ℚ).mulVec b := by
  have h1 : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec
      ((7 - s) • c + (G.adjMatrix ℚ).mulVec c) ⬝ᵥ φ =
        ((7 - s) • c + (G.adjMatrix ℚ).mulVec c) ⬝ᵥ b := by
    rw [shifted_dot, hφ]
  rw [resolvent_sum_zero c hc s, smul_dotProduct, smul_eq_mul, add_dotProduct, smul_dotProduct,
    smul_eq_mul] at h1
  rw [h1, adj_dot]

/-- **The reading at the emitting turn.** Every solution of the source equation of a turn reads, at the
turn's own two points, `(3/2)/(4 - s) + (1/2)/(8 - s) = 2(7 - s)/((4 - s)(8 - s))`. -/
theorem reading_emitting_turn (F : Vtx) (hF : F.1.card = 2) (s : ℚ) (hs4 : s ≠ 4) (hs8 : s ≠ 8)
    (φ : Vtx → ℚ) (hφ : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec φ = source F) :
    φ F - φ vEmpty = 2 * (7 - s) / ((4 - s) * (8 - s)) := by
  have h48 : (4 - s) * (8 - s) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hs4)) (sub_ne_zero.2 (Ne.symm hs8))
  have h1 : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec
      ((7 - s) • source F + (G.adjMatrix ℚ).mulVec (source F)) ⬝ᵥ φ =
        ((7 - s) • source F + (G.adjMatrix ℚ).mulVec (source F)) ⬝ᵥ source F := by
    rw [shifted_dot, hφ]
  rw [resolvent_source F s, smul_dotProduct, smul_eq_mul, source_dotProduct, dotProduct_comm,
    response_source F hF s] at h1
  rw [eq_div_iff h48]
  linear_combination h1

/-- A difference of two unit vectors against a vector. -/
theorem pair_dotProduct (Y Z : Vtx) (v : Vtx → ℚ) :
    (Pi.single Y 1 - Pi.single Z 1 : Vtx → ℚ) ⬝ᵥ v = v Y - v Z := by
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two disjoint sets of two lines are joined: their symmetric difference has four lines. -/
theorem disjoint_pairs_adj : ∀ F Y : Vtx, F.1.card = 2 → Y.1.card = 2 → Y.1 ∩ F.1 = ∅ →
    G.Adj Y F := by
  decide +kernel

/-- The union `Z = F ∪ Y` of two disjoint sets of two lines is joined to the origin and not to `F`. -/
theorem union_pairs_adj : ∀ F Y Z : Vtx, F.1.card = 2 → Y.1.card = 2 → Y.1 ∩ F.1 = ∅ →
    Z.1 = F.1 ∪ Y.1 → G.Adj Z vEmpty ∧ ¬ G.Adj Z F := by
  decide +kernel

/-- A turn on two of the three other lines, `Y`, and `Z = F ∪ Y`: `Y` and `Z` differ from `F` and from
the origin; `Y` is joined to `F` and not to the origin; `Z` is joined to the origin and not to `F`. -/
theorem second_turn_facts (F Y Z : Vtx) (hF : F.1.card = 2) (hY : Y.1.card = 2)
    (hYF : Disjoint Y.1 F.1) (hZ : Z.1 = F.1 ∪ Y.1) :
    Y ≠ F ∧ Y ≠ vEmpty ∧ Z ≠ F ∧ Z ≠ vEmpty ∧ G.Adj Y F ∧ ¬ G.Adj Y vEmpty ∧ ¬ G.Adj Z F ∧
      G.Adj Z vEmpty := by
  have hi : Y.1 ∩ F.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hYF
  have hAYF := disjoint_pairs_adj F Y hF hY hi
  obtain ⟨hAZo, hAZF⟩ := union_pairs_adj F Y Z hF hY hi hZ
  obtain ⟨hYo, hAYo⟩ := two_set_facts Y hY
  obtain ⟨-, hAFo⟩ := two_set_facts F hF
  exact ⟨hAYF.ne, hYo, fun h => hAFo (h ▸ hAZo), hAZo.ne, hAYF, hAYo, hAZF, hAZo⟩

/-- **The reading at a second turn**, on two of the three other lines: `2/((4 - s)(8 - s))`. -/
theorem reading_second_turn (F Y Z : Vtx) (hF : F.1.card = 2) (hY : Y.1.card = 2)
    (hYF : Disjoint Y.1 F.1) (hZ : Z.1 = F.1 ∪ Y.1) (s : ℚ) (hs4 : s ≠ 4) (hs8 : s ≠ 8)
    (φ : Vtx → ℚ) (hφ : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec φ = source F) :
    φ Y - φ Z = 2 / ((4 - s) * (8 - s)) := by
  obtain ⟨hYF', hYo, hZF, hZo, hAYF, hAYo, hAZF, hAZo⟩ := second_turn_facts F Y Z hF hY hYF hZ
  have h48 : (4 - s) * (8 - s) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hs4)) (sub_ne_zero.2 (Ne.symm hs8))
  have hc : ∑ x, (Pi.single Y 1 - Pi.single Z 1 : Vtx → ℚ) x = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self]
  have key := reading_general (Pi.single Y 1 - Pi.single Z 1) hc s φ (source F) hφ
  rw [pair_dotProduct, pair_dotProduct, pair_dotProduct, mulVec_source, mulVec_source] at key
  have e1 : source F Y = 0 := by simp [source, hYF', hYo]
  have e2 : source F Z = 0 := by simp [source, hZF, hZo]
  simp only [SimpleGraph.adjMatrix_apply, hAYF, hAYo, hAZF, hAZo, ite_true, ite_false, e1,
    e2] at key
  rw [eq_div_iff h48]
  linear_combination key

/-- At `s = 0` the two readings are `7/16` and `1/16`. -/
theorem readings_at_zero : response 0 = 7 / 16 ∧ (2 : ℚ) / ((4 - 0) * (8 - 0)) = 1 / 16 := by
  refine ⟨?_, by norm_num⟩
  unfold response
  norm_num

/-- On the complete graph on four points (the four joint outcomes of two systems with two amplitudes
each) a source reads `2/(4 - s)` at its own two points. -/
theorem reading_complete_four (x₀ y₀ : Fin 4) (hxy : x₀ ≠ y₀) (s : ℚ) (hs : s ≠ 4) (φ : Fin 4 → ℚ)
    (hφ : ∀ x, 3 * φ x - ∑ y ∈ univ.erase x, φ y - s * φ x =
      (if x = x₀ then 1 else 0) - (if x = y₀ then 1 else 0)) :
    φ x₀ - φ y₀ = 2 / (4 - s) := by
  have h1 := hφ x₀
  have h2 := hφ y₀
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ite_eq_left (rfl : x₀ = x₀), ite_eq_right hxy]
    at h1
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ite_eq_right (Ne.symm hxy),
    ite_eq_left (rfl : y₀ = y₀)] at h2
  have h4 : (4 : ℚ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  rw [eq_div_iff h4]
  linear_combination h1 - h2

end ClosedDescription.Source
