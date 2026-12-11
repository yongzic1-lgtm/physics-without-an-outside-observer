import Mathlib
import ClosedDescription.Field.Source

/-!
# The source that keeps its outgoing direction

The chapter `Source` eliminates the directed passages for a source that leaves a point equally along its
`d` lines. Here the source is any emission `j x y` given on the directed lines, without and with a
transport on every line.

**The directed balance.** On a graph with `d` lines at every point, with `f x y` what passes along the
line from `x` to `y` and `a x` what arrives at `x`: `f x y = j x y + u (a x - f y x)`, `u = z/(d - 1)`
(`DirectedBalance`); for `j x y = b x / d` it is the passage balance (`passageBalance_iff`). The two
directions of a line give `(1 - u²) f x y = j x y - u j y x + u a x - u² a y` (`directed_two_ways`);
summed over the lines into a point, `(1 + (d - 1) u²) a - u A a = i - u q` (`arrivals_equation`), where
`q` is what a point emits and `i` what it receives.

**The field at the points.** `φ = u (q + d u a)/(1 - u²)` solves `(L - s) φ = q + u/(1 - u²) (d i - A q)`,
`L = d - A`, `s = d - (d - 1)/z - z` (`point_equation`). The source at the points depends on the direction
of the emission (`direction_matters`); its total does not: `(-s) Σ φ = Σ q`, the sum of what is emitted
(`total_emission`), which fixes the unit of flux of the response. For a point source the field is the
field of `Source` and the equation is its source equation (`pointField_of_point_source`,
`source_equation_of_point_equation`).

**A transport on every line.** For vectors of dimension `n` and a matrix `U y x` that carries a vector
at `x` to `y`, with `U x y U y x = 1`: `(d - A_U - s) φ = Q + u/(1 - u²) (d I - A_U Q)`,
`s = d - 1/u - (d - 1) u` (`transported_point_equation`), and `(d - A_U - s) φ = b` for the point source
`(1/d) U y x b x` (`transported_point_source`). For a unitary transport the form of `d - A_U` is half the
sum over the directed lines of `‖φ y - U y x φ x‖²` (`transported_form`), so for real `s < 0` the
equation has at most one solution (`transported_unique`).

**The point operator in two parametrizations.** `((5/2)(ξ + 1/ξ) - 5 D)⁻¹ = (2ξ/(5(1 - ξ²)))(2C - 1)`
with `C = (1 - ξ D)(1 - 2ξ D + ξ²)⁻¹`, and every `z ≠ 0` with `z² - a z + 4 = 0`, `a = (5/2)(ξ + 1/ξ)`,
has `4/z + z = a`: the operators `(4/z + z) - A` and `(5/2)(ξ + 1/ξ) - A` are one (`two_readings`).

Thing: a source given on the directed lines of a graph with `d` lines at every point, without and with a
transport on every line.
Unknown: the field at the points and its total.
Uses: `Source.arrivals`, `Source.PassageBalance`, `Source.potential`, `Source.field`,
`Source.adj_of_mem_nbr`, `Source.mem_nbr_of_adj`, `Source.card_nbr`.
Gives: `DirectedBalance`, `directed_two_ways`, `arrivals_equation`, `point_equation`, `total_emission`,
`direction_matters`, `transported_point_equation`, `transported_point_source`, `transported_form`,
`transported_unique`, `two_readings`.
-/

namespace ClosedDescription.DirectedSource

open Finset Matrix

/-! ## The directed balance with any emission -/

section Directed

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weight `u = z/(d - 1)` of each of the `d - 1` exits of a change of line. -/
noncomputable def exitWeight (d : ℕ) (z : ℝ) : ℝ := z / (d - 1)

/-- **The directed balance**: what passes along the line from `x` to `y` is what is emitted on it,
`j x y`, and the weight `z/(d - 1)` of what arrives at `x` along the other lines. -/
def DirectedBalance (d : ℕ) (j : V → V → ℝ) (z : ℝ) (f : V → V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → f x y = j x y + z / (d - 1) * (Source.arrivals G f x - f y x)

/-- What a point emits along its lines (`q`). -/
def emitted (j : V → V → ℝ) (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, j x y

/-- What a point receives along its lines (`i`). -/
def received (j : V → V → ℝ) (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, j y x

/-- The field at the points, `φ = u (q + d u a)/(1 - u²)`. -/
noncomputable def pointField (d : ℕ) (j : V → V → ℝ) (z : ℝ) (f : V → V → ℝ) (x : V) : ℝ :=
  exitWeight d z * (emitted G j x + d * exitWeight d z * Source.arrivals G f x) /
    (1 - exitWeight d z ^ 2)

/-- The source at the points, the right side of the point equation: `q + u/(1 - u²) (d i - A q)`. -/
noncomputable def pointSource (d : ℕ) (j : V → V → ℝ) (z : ℝ) (x : V) : ℝ :=
  emitted G j x + exitWeight d z / (1 - exitWeight d z ^ 2) *
    (d * received G j x - ∑ y ∈ G.neighborFinset x, emitted G j y)

/-- One unit emitted along the one line from `x₀` to `y₀`. -/
def lineEmission (x₀ y₀ : V) : V → V → ℝ := fun x y => if x = x₀ ∧ y = y₀ then 1 else 0

/-- One unit emitted from `x₀`, `1/d` along each of its lines: the point source `δ_{x₀}` of `Source`. -/
noncomputable def spreadEmission (d : ℕ) (x₀ : V) : V → V → ℝ :=
  fun x _ => (if x = x₀ then 1 else 0) / d

omit [DecidableEq V] in
/-- **1.** The passage balance of a source `b` is the directed balance of the emission `b x / d` on
every line out of `x`. -/
theorem passageBalance_iff (d : ℕ) (b : V → ℝ) (z : ℝ) (f : V → V → ℝ) :
    Source.PassageBalance G d b z f ↔ DirectedBalance G d (fun x _ => b x / d) z f :=
  Iff.rfl

omit [DecidableEq V] in
/-- A double sum over the directed lines may be read from either end. -/
theorem sum_lines_swap {M : Type*} [AddCommMonoid M] (F : V → V → M) :
    ∑ x, ∑ y ∈ G.neighborFinset x, F x y = ∑ x, ∑ y ∈ G.neighborFinset x, F y x :=
  Finset.sum_comm' fun x y => by
    simp only [Finset.mem_univ, true_and, and_true, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- What all points receive is what all points emit. -/
theorem sum_received (j : V → V → ℝ) : ∑ x, received G j x = ∑ x, emitted G j x :=
  (sum_lines_swap G j).symm

variable {G} {d : ℕ} {j : V → V → ℝ} {z : ℝ} {f : V → V → ℝ}

/-- With `d` lines at every point, a sum over the neighbours of every point counts every point `d`
times. -/
theorem sum_nbr_regular (hreg : G.IsRegularOfDegree d) (g : V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, g y = d * ∑ x, g x := by
  have h : ∑ x, ∑ y ∈ G.neighborFinset x, g y = ∑ x, ∑ y ∈ G.neighborFinset x, g x :=
    sum_lines_swap G fun _ y => g y
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_const, Source.card_nbr hreg x, nsmul_eq_mul]

omit [DecidableEq V] in
/-- **2. The two directions of a line**: `(1 - u²) f x y = j x y - u j y x + u a x - u² a y`. -/
theorem directed_two_ways (hf : DirectedBalance G d j z f) {x y : V} (hxy : G.Adj x y) :
    (1 - exitWeight d z ^ 2) * f x y = j x y - exitWeight d z * j y x +
      exitWeight d z * Source.arrivals G f x - exitWeight d z ^ 2 * Source.arrivals G f y := by
  have h1 := hf x y hxy
  have h2 := hf y x hxy.symm
  rw [exitWeight]
  linear_combination h1 - z / (d - 1) * h2

/-- **3. The arrivals**: `(1 + (d - 1) u²) a x - u Σ_{y ~ x} a y = i x - u q x`. -/
theorem arrivals_equation (hreg : G.IsRegularOfDegree d) (hf : DirectedBalance G d j z f) (x : V) :
    (1 + (d - 1) * exitWeight d z ^ 2) * Source.arrivals G f x -
        exitWeight d z * ∑ y ∈ G.neighborFinset x, Source.arrivals G f y =
      received G j x - exitWeight d z * emitted G j x := by
  have key : ∑ y ∈ G.neighborFinset x, (1 - exitWeight d z ^ 2) * f y x =
      ∑ y ∈ G.neighborFinset x, (j y x - exitWeight d z * j x y +
        exitWeight d z * Source.arrivals G f y - exitWeight d z ^ 2 * Source.arrivals G f x) :=
    Finset.sum_congr rfl fun y hy => directed_two_ways hf (Source.adj_of_mem_nbr hy).symm
  have hcard : ((G.neighborFinset x).card : ℝ) = d := by rw [Source.card_nbr hreg x]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum, ← Finset.mul_sum] at key
  have ha : ∑ y ∈ G.neighborFinset x, f y x = Source.arrivals G f x := rfl
  have hi : ∑ y ∈ G.neighborFinset x, j y x = received G j x := rfl
  have hq : ∑ y ∈ G.neighborFinset x, j x y = emitted G j x := rfl
  rw [ha, hi, hq] at key
  linear_combination key

/-- `1 - u² ≠ 0` for `u = z/(d - 1)` when `d - 1 - z ≠ 0` and `d - 1 + z ≠ 0`. -/
theorem one_sub_exitWeight_sq_ne_zero (hd1 : (d : ℝ) - 1 ≠ 0) (hz : (d : ℝ) - 1 - z ≠ 0)
    (hz' : (d : ℝ) - 1 + z ≠ 0) : 1 - exitWeight d z ^ 2 ≠ 0 := by
  intro h
  have e : (1 - exitWeight d z ^ 2) * ((d : ℝ) - 1) ^ 2 = ((d : ℝ) - 1 - z) * ((d : ℝ) - 1 + z) := by
    have hz1 : z / ((d : ℝ) - 1) * ((d : ℝ) - 1) = z := div_mul_cancel₀ z hd1
    rw [exitWeight]
    linear_combination (-(z / ((d : ℝ) - 1) * ((d : ℝ) - 1) + z)) * hz1
  rw [h, zero_mul] at e
  exact mul_ne_zero hz hz' e.symm

/-- The algebra of the elimination at one point. -/
theorem point_algebra {d u w c s q a A Q i : ℝ}
    (h3 : (1 + (d - 1) * u ^ 2) * a - u * A = i - u * q) (huw : u * w = 1)
    (hc : c * (1 - u ^ 2) = u) (hs : s = d - w - (d - 1) * u) :
    d * (c * q + c * d * u * a) - (c * Q + c * d * u * A) - s * (c * q + c * d * u * a) =
      q + c * (d * i - Q) := by
  subst hs
  linear_combination (c * d) * h3 + (c * d * a + q * c * u + q) * huw + q * w * hc

/-- **4. The point equation**: `(L - s) φ = q + u/(1 - u²) (d i - A q)`, `s = d - (d - 1)/z - z`. -/
theorem point_equation (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hz0 : z ≠ 0)
    (hz : (d : ℝ) - 1 - z ≠ 0) (hz' : (d : ℝ) - 1 + z ≠ 0) (hf : DirectedBalance G d j z f) (x : V) :
    d * pointField G d j z f x - ∑ y ∈ G.neighborFinset x, pointField G d j z f y -
        (d - (d - 1) / z - z) * pointField G d j z f x =
      emitted G j x + exitWeight d z / (1 - exitWeight d z ^ 2) *
        (d * received G j x - ∑ y ∈ G.neighborFinset x, emitted G j y) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hD : 1 - exitWeight d z ^ 2 ≠ 0 := one_sub_exitWeight_sq_ne_zero hd1 hz hz'
  have hφ : ∀ y, pointField G d j z f y =
      exitWeight d z / (1 - exitWeight d z ^ 2) * emitted G j y +
        exitWeight d z / (1 - exitWeight d z ^ 2) * d * exitWeight d z * Source.arrivals G f y := by
    intro y
    unfold pointField
    ring
  have hsum : ∑ y ∈ G.neighborFinset x, pointField G d j z f y =
      exitWeight d z / (1 - exitWeight d z ^ 2) * ∑ y ∈ G.neighborFinset x, emitted G j y +
        exitWeight d z / (1 - exitWeight d z ^ 2) * d * exitWeight d z *
          ∑ y ∈ G.neighborFinset x, Source.arrivals G f y := by
    simp only [hφ, Finset.sum_add_distrib, ← Finset.mul_sum]
  have huw : exitWeight d z * ((d - 1) / z) = 1 := by
    rw [exitWeight, div_mul_div_comm, mul_comm z, div_self (mul_ne_zero hd1 hz0)]
  have hc : exitWeight d z / (1 - exitWeight d z ^ 2) * (1 - exitWeight d z ^ 2) = exitWeight d z :=
    div_mul_cancel₀ _ hD
  have hs : (d : ℝ) - (d - 1) / z - z = d - (d - 1) / z - (d - 1) * exitWeight d z := by
    rw [exitWeight, mul_div_cancel₀ z hd1]
  rw [hsum, hφ x]
  exact point_algebra (arrivals_equation hreg hf x) huw hc hs

/-- **5. The total**: `(-s) Σ φ = Σ q`, the sum of what is emitted, whatever its direction. -/
theorem total_emission (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hz0 : z ≠ 0)
    (hz : (d : ℝ) - 1 - z ≠ 0) (hz' : (d : ℝ) - 1 + z ≠ 0) (hf : DirectedBalance G d j z f) :
    (-(d - (d - 1) / z - z)) * ∑ x, pointField G d j z f x = ∑ x, emitted G j x := by
  have key : ∑ x, (d * pointField G d j z f x - ∑ y ∈ G.neighborFinset x, pointField G d j z f y -
        (d - (d - 1) / z - z) * pointField G d j z f x) =
      ∑ x, (emitted G j x + exitWeight d z / (1 - exitWeight d z ^ 2) *
        (d * received G j x - ∑ y ∈ G.neighborFinset x, emitted G j y)) :=
    Finset.sum_congr rfl fun x _ => point_equation hreg hd hz0 hz hz' hf x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at key
  rw [sum_nbr_regular hreg, sum_nbr_regular hreg, sum_received] at key
  linear_combination key

/-- The algebra of the field of a point source: the two fields agree for every `z`. -/
theorem field_algebra {d1 dd z b a : ℝ} (h1 : d1 ≠ 0) (h0 : dd ≠ 0) :
    z / d1 * (b + dd * (z / d1) * a) / (1 - (z / d1) ^ 2) =
      dd * z / (d1 + z) * ((d1 * b + dd * z * a) / (dd * (d1 - z))) := by
  by_cases hm : d1 - z = 0
  · have hu : z / d1 = 1 := by rw [show z = d1 by linarith, div_self h1]
    rw [hm, mul_zero, div_zero, mul_zero, hu]
    norm_num
  by_cases hp : d1 + z = 0
  · have hu : z / d1 = -1 := by rw [show z = -d1 by linarith, neg_div, div_self h1]
    rw [hp, div_zero, zero_mul, hu]
    norm_num
  have hD : 1 - (z / d1) ^ 2 = (d1 - z) * (d1 + z) / d1 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1)]
    have hz1 : z / d1 * d1 = z := div_mul_cancel₀ z h1
    linear_combination (-(z / d1 * d1 + z)) * hz1
  rw [hD]
  field_simp

omit [DecidableEq V] in
/-- **6. A point source**: for the emission `b x / d` the field at the points is the field of
`Source`, the emission at every point is `b`, and the source at the points is `b`. -/
theorem pointField_of_point_source (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (b : V → ℝ) (z : ℝ)
    (f : V → V → ℝ) :
    pointField G d (fun x _ => b x / d) z f = Source.field G d b z f ∧
      (∀ x, emitted G (fun x _ => b x / d) x = b x) ∧
      (∀ x, pointSource G d (fun x _ => b x / d) z x = b x) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hq : ∀ x, emitted G (fun x _ => b x / d) x = b x := by
    intro x
    simp only [emitted]
    rw [Finset.sum_const, Source.card_nbr hreg x, nsmul_eq_mul]
    field_simp
  have hr : ∀ x, (d : ℝ) * received G (fun x _ => b x / d) x = ∑ y ∈ G.neighborFinset x, b y := by
    intro x
    simp only [received]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
  refine ⟨?_, hq, fun x => ?_⟩
  · funext x
    simp only [pointField, Source.field, Source.potential, hq x, exitWeight]
    exact field_algebra hd1 hd0
  · simp only [pointSource, hq, hr, sub_self, mul_zero, add_zero]

/-- For a point source the point equation is the source equation of `Source`. -/
theorem source_equation_of_point_equation (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) {b : V → ℝ}
    (hz0 : z ≠ 0) (hz : (d : ℝ) - 1 - z ≠ 0) (hz' : (d : ℝ) - 1 + z ≠ 0)
    (hf : Source.PassageBalance G d b z f) (x : V) :
    d * Source.field G d b z f x - ∑ y ∈ G.neighborFinset x, Source.field G d b z f y -
        (d - (d - 1) / z - z) * Source.field G d b z f x = b x := by
  obtain ⟨hφ, -, hR⟩ := pointField_of_point_source hreg hd b z f
  have h := point_equation hreg hd hz0 hz hz' ((passageBalance_iff G d b z f).mp hf) x
  rw [hφ] at h
  exact h.trans (hR x)

/-- What the emission along one line emits at every point. -/
theorem emitted_lineEmission {x₀ y₀ : V} (hxy : G.Adj x₀ y₀) (w : V) :
    emitted G (lineEmission x₀ y₀) w = if w = x₀ then 1 else 0 := by
  by_cases hw : w = x₀
  · subst hw
    simp [emitted, lineEmission, hxy]
  · simp [emitted, lineEmission, hw]

/-- What the spread emission emits at every point. -/
theorem emitted_spreadEmission (hreg : G.IsRegularOfDegree d) (hd : d ≠ 0) (x₀ w : V) :
    emitted G (spreadEmission d x₀) w = if w = x₀ then 1 else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [emitted, spreadEmission]
  rw [Finset.sum_const, Source.card_nbr hreg w, nsmul_eq_mul]
  field_simp

/-- **7. The direction matters.** For a line from `x₀` to `y₀`, one unit emitted along that line and
the same unit spread over the lines of `x₀` emit the same at every point and have the same total; their
sources at the points differ at `y₀` by `u (d - 1)/(1 - u²)`. -/
theorem direction_matters (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) {x₀ y₀ : V}
    (hxy : G.Adj x₀ y₀) (z : ℝ) :
    emitted G (lineEmission x₀ y₀) = emitted G (spreadEmission d x₀) ∧
      pointSource G d (lineEmission x₀ y₀) z y₀ - pointSource G d (spreadEmission d x₀) z y₀ =
        exitWeight d z * (d - 1) / (1 - exitWeight d z ^ 2) ∧
      ∑ x, emitted G (lineEmission x₀ y₀) x = 1 ∧ ∑ x, emitted G (spreadEmission d x₀) x = 1 := by
  have hd0 : d ≠ 0 := by omega
  have hd0' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have h1 := emitted_lineEmission hxy
  have h2 := emitted_spreadEmission hreg hd0 x₀
  have hne : y₀ ≠ x₀ := hxy.ne.symm
  have hmem : x₀ ∈ G.neighborFinset y₀ := Source.mem_nbr_of_adj hxy.symm
  have hδ : ∑ w ∈ G.neighborFinset y₀, (if w = x₀ then (1 : ℝ) else 0) = 1 := by
    simp [hmem]
  have hr1 : received G (lineEmission x₀ y₀) y₀ = 1 := by
    simp [received, lineEmission, hmem]
  have hr2 : received G (spreadEmission d x₀) y₀ = 1 / d := by
    simp only [received, spreadEmission]
    rw [← Finset.sum_div, hδ]
  have hsum1 : ∑ x, (if x = x₀ then (1 : ℝ) else 0) = 1 := by simp
  refine ⟨funext fun w => by rw [h1, h2], ?_, by simp only [h1, hsum1], by simp only [h2, hsum1]⟩
  simp only [pointSource, h1, h2, hδ, hr1, hr2, ite_eq_right hne, mul_one, mul_one_div_cancel hd0',
    sub_self, mul_zero, add_zero, zero_add, sub_zero]
  rw [div_mul_eq_mul_div]

/-- The totals of the two emissions of `direction_matters` against `-s` are both `1`. -/
theorem direction_matters_total (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) {x₀ y₀ : V}
    (hxy : G.Adj x₀ y₀) (hz0 : z ≠ 0) (hz : (d : ℝ) - 1 - z ≠ 0) (hz' : (d : ℝ) - 1 + z ≠ 0)
    {f₁ f₂ : V → V → ℝ} (hf₁ : DirectedBalance G d (lineEmission x₀ y₀) z f₁)
    (hf₂ : DirectedBalance G d (spreadEmission d x₀) z f₂) :
    (-(d - (d - 1) / z - z)) * ∑ x, pointField G d (lineEmission x₀ y₀) z f₁ x = 1 ∧
      (-(d - (d - 1) / z - z)) * ∑ x, pointField G d (spreadEmission d x₀) z f₂ x = 1 := by
  obtain ⟨-, -, h1, h2⟩ := direction_matters hreg hd hxy z
  exact ⟨(total_emission hreg hd hz0 hz hz' hf₁).trans h1,
    (total_emission hreg hd hz0 hz hz' hf₂).trans h2⟩

end Directed

/-! ## With a transport on every line -/

section Transported

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}

/-- What arrives at `x`: the passages along the lines into `x`, vectors at `x`. -/
def arrivalsU (f : V → V → Fin n → ℂ) (x : V) : Fin n → ℂ := ∑ w ∈ G.neighborFinset x, f w x

/-- **The transported balance**: `Uto y x` carries a vector at `x` to `y`; what passes from `x` to `y`
is what is emitted on that line and the weight `u` of what arrives at `x` along the other lines,
carried to `y`. -/
def TransportedBalance (Uto : V → V → Matrix (Fin n) (Fin n) ℂ) (j : V → V → Fin n → ℂ) (u : ℂ)
    (f : V → V → Fin n → ℂ) : Prop :=
  ∀ x y, G.Adj x y → f x y = j x y + u • (Uto y x *ᵥ (arrivalsU G f x - f y x))

/-- What a point receives (`I`). -/
def receivedU (j : V → V → Fin n → ℂ) (y : V) : Fin n → ℂ := ∑ x ∈ G.neighborFinset y, j x y

/-- What a point emits, carried back to the point (`Q`). -/
def emittedU (Uto : V → V → Matrix (Fin n) (Fin n) ℂ) (j : V → V → Fin n → ℂ) (y : V) : Fin n → ℂ :=
  ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ j y x

/-- The field at the points, `φ = u/(1 - u²) (Q + d u a)`. -/
noncomputable def fieldU (d : ℕ) (Uto : V → V → Matrix (Fin n) (Fin n) ℂ) (j : V → V → Fin n → ℂ)
    (u : ℂ) (f : V → V → Fin n → ℂ) (y : V) : Fin n → ℂ :=
  (u / (1 - u ^ 2)) • (emittedU G Uto j y + ((d : ℂ) * u) • arrivalsU G f y)

/-- The source at the points: the right side of the transported point equation. -/
noncomputable def sourceU (d : ℕ) (Uto : V → V → Matrix (Fin n) (Fin n) ℂ) (j : V → V → Fin n → ℂ)
    (u : ℂ) (y : V) : Fin n → ℂ :=
  emittedU G Uto j y + (u / (1 - u ^ 2)) •
    (d • receivedU G j y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ emittedU G Uto j x)

/-- The point source `b` with a transport: `(1/d) U y x b x` on the line from `x` to `y`. -/
noncomputable def spreadEmissionU (d : ℕ) (Uto : V → V → Matrix (Fin n) (Fin n) ℂ)
    (b : V → Fin n → ℂ) : V → V → Fin n → ℂ :=
  fun x y => (1 / (d : ℂ)) • (Uto y x *ᵥ b x)

/-- The squared Euclidean norm of a complex vector is `star v ⬝ᵥ v`. -/
theorem euclidean_norm_sq (v : Fin n → ℂ) :
    (‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ : ℂ) ^ 2 = star v ⬝ᵥ v := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h.symm

variable {G} {d : ℕ} {Uto : V → V → Matrix (Fin n) (Fin n) ℂ} {j f : V → V → Fin n → ℂ} {u : ℂ}

omit [DecidableEq V] in
/-- **8. The two directions of a line**, with a transport:
`(1 - u²) f x y = j x y - u U y x j y x + u U y x a x - u² a y`. -/
theorem transported_two_ways (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1)
    (hf : TransportedBalance G Uto j u f) {x y : V} (hxy : G.Adj x y) :
    (1 - u ^ 2) • f x y = j x y - u • (Uto y x *ᵥ j y x) + u • (Uto y x *ᵥ arrivalsU G f x) -
      u ^ 2 • arrivalsU G f y := by
  have h1 := hf x y hxy
  have hback : Uto y x *ᵥ f y x = Uto y x *ᵥ j y x + u • (arrivalsU G f y - f x y) := by
    rw [hf y x hxy.symm, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hU y x hxy.symm, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, hback] at h1
  linear_combination (norm := module) h1

/-- The arrivals with a transport: `(1 + (d - 1) u²) a y - u (A_U a)(y) = I y - u Q y`. -/
theorem transported_arrivals (hreg : G.IsRegularOfDegree d)
    (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1) (hf : TransportedBalance G Uto j u f) (y : V) :
    (1 + ((d : ℂ) - 1) * u ^ 2) • arrivalsU G f y -
        u • ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ arrivalsU G f x =
      receivedU G j y - u • emittedU G Uto j y := by
  have key : ∑ x ∈ G.neighborFinset y, (1 - u ^ 2) • f x y =
      ∑ x ∈ G.neighborFinset y, (j x y - u • (Uto y x *ᵥ j y x) +
        u • (Uto y x *ᵥ arrivalsU G f x) - u ^ 2 • arrivalsU G f y) :=
    Finset.sum_congr rfl fun x hx => transported_two_ways hU hf (Source.adj_of_mem_nbr hx).symm
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Source.card_nbr hreg y, ← Finset.smul_sum, ← Finset.smul_sum] at key
  have ha : ∑ x ∈ G.neighborFinset y, f x y = arrivalsU G f y := rfl
  have hi : ∑ x ∈ G.neighborFinset y, j x y = receivedU G j y := rfl
  have hq : ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ j y x = emittedU G Uto j y := rfl
  rw [ha, hi, hq] at key
  linear_combination (norm := module) key

/-- **9. The transported point equation**: `(d - A_U - s) φ = Q + u/(1 - u²) (d I - A_U Q)`,
`s = d - 1/u - (d - 1) u`. -/
theorem transported_point_equation (hreg : G.IsRegularOfDegree d)
    (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1) (hu0 : u ≠ 0) (hu1 : u ^ 2 ≠ 1)
    (hf : TransportedBalance G Uto j u f) (y : V) :
    d • fieldU G d Uto j u f y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ fieldU G d Uto j u f x -
        ((d : ℂ) - 1 / u - ((d : ℂ) - 1) * u) • fieldU G d Uto j u f y =
      emittedU G Uto j y + (u / (1 - u ^ 2)) •
        (d • receivedU G j y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ emittedU G Uto j x) := by
  have hD : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have hA := transported_arrivals hreg hU hf y
  have hsum : ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ fieldU G d Uto j u f x =
      (u / (1 - u ^ 2)) • (∑ x ∈ G.neighborFinset y, Uto y x *ᵥ emittedU G Uto j x +
        ((d : ℂ) * u) • ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ arrivalsU G f x) := by
    simp only [fieldU, Matrix.mulVec_smul, Matrix.mulVec_add, smul_add, Finset.smul_sum,
      Finset.sum_add_distrib]
  have hQ : u / (1 - u ^ 2) * (1 / u - u) = 1 := by
    have e : 1 / u - u = (1 - u ^ 2) / u := by
      rw [eq_div_iff hu0, sub_mul, one_div_mul_cancel hu0]
      ring
    rw [e, div_mul_div_comm, mul_comm u, div_self (mul_ne_zero hD hu0)]
  have ha : u / (1 - u ^ 2) * d * (1 / u * u) = u / (1 - u ^ 2) * d := by
    rw [one_div_mul_cancel hu0, mul_one]
  rw [hsum]
  simp only [fieldU]
  linear_combination (norm := module) (u / (1 - u ^ 2) * d) • hA + hQ • emittedU G Uto j y +
    ha • arrivalsU G f y

omit [DecidableEq V] in
/-- **10. A point source with a transport**: for the emission `(1/d) U y x b x` on every line, `Q = b`
and the source at the points is `b`. -/
theorem transported_point_source (hreg : G.IsRegularOfDegree d) (hd : d ≠ 0)
    (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1) (b : V → Fin n → ℂ) (u : ℂ) :
    emittedU G Uto (spreadEmissionU d Uto b) = b ∧ sourceU G d Uto (spreadEmissionU d Uto b) u = b := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hQ : emittedU G Uto (spreadEmissionU d Uto b) = b := by
    funext y
    simp only [emittedU, spreadEmissionU]
    have hterm : ∀ x ∈ G.neighborFinset y,
        Uto y x *ᵥ ((1 / (d : ℂ)) • (Uto x y *ᵥ b y)) = (1 / (d : ℂ)) • b y := by
      intro x hx
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU y x (Source.adj_of_mem_nbr hx),
        Matrix.one_mulVec]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Source.card_nbr hreg y,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div_cancel hd', one_smul]
  have hI : ∀ y, d • receivedU G (spreadEmissionU d Uto b) y =
      ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ b x := by
    intro y
    simp only [receivedU, spreadEmissionU, ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div_cancel hd', one_smul]
  refine ⟨hQ, funext fun y => ?_⟩
  simp only [sourceU, hQ, hI, sub_self, smul_zero, add_zero]

/-- **10.** With the balance, `(d - A_U - s) φ = b` for the point source with a transport. -/
theorem transported_point_source_equation (hreg : G.IsRegularOfDegree d) (hd : d ≠ 0)
    (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1) (hu0 : u ≠ 0) (hu1 : u ^ 2 ≠ 1)
    (b : V → Fin n → ℂ) (hf : TransportedBalance G Uto (spreadEmissionU d Uto b) u f) (y : V) :
    d • fieldU G d Uto (spreadEmissionU d Uto b) u f y -
        ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ fieldU G d Uto (spreadEmissionU d Uto b) u f x -
        ((d : ℂ) - 1 / u - ((d : ℂ) - 1) * u) • fieldU G d Uto (spreadEmissionU d Uto b) u f y =
      b y := by
  rw [transported_point_equation hreg hU hu0 hu1 hf y]
  exact congrFun (transported_point_source hreg hd hU b u).2 y

/-- **11. The form of the transported operator**: for a unitary transport,
`Σ_y ⟨φ y, d φ y - (A_U φ)(y)⟩ = (1/2) Σ_y Σ_{x ~ y} ‖φ y - U y x φ x‖²`. -/
theorem transported_form (hreg : G.IsRegularOfDegree d)
    (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1)
    (hUH : ∀ x y, G.Adj x y → Uto y x = (Uto x y)ᴴ) (φ : V → Fin n → ℂ) :
    ∑ y, star (φ y) ⬝ᵥ (d • φ y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ φ x) =
      (1 / 2 : ℂ) * ∑ y, ∑ x ∈ G.neighborFinset y,
        (‖(WithLp.toLp 2 (φ y - Uto y x *ᵥ φ x) : EuclideanSpace ℂ (Fin n))‖ : ℂ) ^ 2 := by
  have hline : ∀ y, ∀ x ∈ G.neighborFinset y,
      (‖(WithLp.toLp 2 (φ y - Uto y x *ᵥ φ x) : EuclideanSpace ℂ (Fin n))‖ : ℂ) ^ 2 =
        star (φ y) ⬝ᵥ φ y + star (φ x) ⬝ᵥ φ x - star (φ y) ⬝ᵥ (Uto y x *ᵥ φ x) -
          star (φ x) ⬝ᵥ (Uto x y *ᵥ φ y) := by
    intro y x hx
    have hxy : G.Adj x y := (Source.adj_of_mem_nbr hx).symm
    have hH : (Uto y x)ᴴ = Uto x y := by rw [hUH x y hxy, Matrix.conjTranspose_conjTranspose]
    rw [euclidean_norm_sq, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, hH,
      Matrix.mulVec_mulVec, hU x y hxy, Matrix.one_mulVec]
    ring
  have hR : ∑ y, ∑ x ∈ G.neighborFinset y,
      (‖(WithLp.toLp 2 (φ y - Uto y x *ᵥ φ x) : EuclideanSpace ℂ (Fin n))‖ : ℂ) ^ 2 =
        ∑ y, ∑ x ∈ G.neighborFinset y, (star (φ y) ⬝ᵥ φ y + star (φ x) ⬝ᵥ φ x -
          star (φ y) ⬝ᵥ (Uto y x *ᵥ φ x) - star (φ x) ⬝ᵥ (Uto x y *ᵥ φ y)) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => hline y x hx
  have hL : ∑ y, star (φ y) ⬝ᵥ (d • φ y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ φ x) =
      ∑ y, (d : ℂ) * (star (φ y) ⬝ᵥ φ y) -
        ∑ y, ∑ x ∈ G.neighborFinset y, star (φ y) ⬝ᵥ (Uto y x *ᵥ φ x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dotProduct_sub, dotProduct_sum, dotProduct_smul, nsmul_eq_mul]
  have hA : ∑ y, ∑ x ∈ G.neighborFinset y, star (φ x) ⬝ᵥ φ x =
      ∑ y, ∑ x ∈ G.neighborFinset y, star (φ y) ⬝ᵥ φ y :=
    (sum_lines_swap G fun y _ => star (φ y) ⬝ᵥ φ y).symm
  have hB : ∑ y, ∑ x ∈ G.neighborFinset y, star (φ x) ⬝ᵥ (Uto x y *ᵥ φ y) =
      ∑ y, ∑ x ∈ G.neighborFinset y, star (φ y) ⬝ᵥ (Uto y x *ᵥ φ x) :=
    (sum_lines_swap G fun y x => star (φ y) ⬝ᵥ (Uto y x *ᵥ φ x)).symm
  have hconst : ∑ y, ∑ x ∈ G.neighborFinset y, star (φ y) ⬝ᵥ φ y =
      ∑ y, (d : ℂ) * (star (φ y) ⬝ᵥ φ y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_const, Source.card_nbr hreg y, nsmul_eq_mul]
  rw [hR, hL]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linear_combination (-1 : ℂ) * hconst - (1 / 2 : ℂ) * hA + (1 / 2 : ℂ) * hB

/-- **11.** For a unitary transport and real `s < 0` the equation `(d - A_U - s) φ = r` has at most one
solution. -/
theorem transported_unique (hreg : G.IsRegularOfDegree d)
    (hU : ∀ x y, G.Adj x y → Uto x y * Uto y x = 1)
    (hUH : ∀ x y, G.Adj x y → Uto y x = (Uto x y)ᴴ) {s : ℝ} (hs : s < 0)
    {φ φ' r : V → Fin n → ℂ}
    (hφ : ∀ y, d • φ y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ φ x - (s : ℂ) • φ y = r y)
    (hφ' : ∀ y, d • φ' y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ φ' x - (s : ℂ) • φ' y = r y) :
    φ = φ' := by
  have hψ : ∀ y, d • (φ - φ') y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ (φ - φ') x =
      (s : ℂ) • (φ - φ') y := by
    intro y
    have h := hφ y
    have h' := hφ' y
    simp only [Pi.sub_apply, Matrix.mulVec_sub, Finset.sum_sub_distrib]
    linear_combination (norm := module) h - h'
  have hform := transported_form hreg hU hUH (φ - φ')
  have hL : ∑ y, star ((φ - φ') y) ⬝ᵥ
        (d • (φ - φ') y - ∑ x ∈ G.neighborFinset y, Uto y x *ᵥ (φ - φ') x) =
      (s : ℂ) * ∑ y, (‖(WithLp.toLp 2 ((φ - φ') y) : EuclideanSpace ℂ (Fin n))‖ : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hψ y, dotProduct_smul, smul_eq_mul, euclidean_norm_sq]
  rw [hL] at hform
  have hreal : s * ∑ y, ‖(WithLp.toLp 2 ((φ - φ') y) : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
      1 / 2 * ∑ y, ∑ x ∈ G.neighborFinset y,
        ‖(WithLp.toLp 2 ((φ - φ') y - Uto y x *ᵥ (φ - φ') x) : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination hform
  have hR : 0 ≤ ∑ y, ∑ x ∈ G.neighborFinset y,
      ‖(WithLp.toLp 2 ((φ - φ') y - Uto y x *ᵥ (φ - φ') x) : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hP : 0 ≤ ∑ y, ‖(WithLp.toLp 2 ((φ - φ') y) : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hP0 : ∑ y, ‖(WithLp.toLp 2 ((φ - φ') y) : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 0 := by
    nlinarith
  funext y
  have hy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hP0 y (Finset.mem_univ y)
  have h0 : (WithLp.toLp 2 ((φ - φ') y) : EuclideanSpace ℂ (Fin n)) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hy)
  have h1 : (φ - φ') y = 0 := by
    have := congrArg WithLp.ofLp h0
    simpa using this
  exact sub_eq_zero.mp h1

end Transported

/-! ## The point operator in two parametrizations -/

/-- From `z² - a z + 4 = 0` and `z ≠ 0`: `4/z + z = a`. -/
theorem count_of_root (a z : ℂ) (hz : z ^ 2 - a * z + 4 = 0) (hz0 : z ≠ 0) : 4 / z + z = a := by
  apply mul_right_cancel₀ hz0
  have h4 : 4 / z * z = 4 := div_mul_cancel₀ 4 hz0
  linear_combination hz + h4

/-- **12. The point operator in two parametrizations.** With `M = 1 - 2ξ D + ξ²` a unit and
`C = (1 - ξ D) M⁻¹`: `(5/2)(ξ + 1/ξ) - 5 D` is a unit with inverse `(2ξ/(5(1 - ξ²)))(2C - 1)`; and every
`z ≠ 0` with `z² - (5/2)(ξ + 1/ξ) z + 4 = 0` has `4/z + z = (5/2)(ξ + 1/ξ)`. -/
theorem two_readings {κ : Type*} [Fintype κ] [DecidableEq κ] (ξ : ℂ) (hξ0 : ξ ≠ 0) (hξ1 : ξ ^ 2 ≠ 1)
    (Dm : Matrix κ κ ℂ) (hM : IsUnit (1 - (2 * ξ) • Dm + (ξ ^ 2) • (1 : Matrix κ κ ℂ))) :
    IsUnit (((5 / 2) * (ξ + ξ⁻¹)) • (1 : Matrix κ κ ℂ) - (5 : ℂ) • Dm) ∧
      (2 * ξ / (5 * (1 - ξ ^ 2))) •
          (2 • ((1 - ξ • Dm) * (1 - (2 * ξ) • Dm + (ξ ^ 2) • (1 : Matrix κ κ ℂ))⁻¹) - 1) =
        (((5 / 2) * (ξ + ξ⁻¹)) • (1 : Matrix κ κ ℂ) - (5 : ℂ) • Dm)⁻¹ ∧
      ∀ z : ℂ, z ^ 2 - (5 / 2) * (ξ + ξ⁻¹) * z + 4 = 0 → z ≠ 0 →
        4 / z + z = (5 / 2) * (ξ + ξ⁻¹) := by
  have hD : (1 : ℂ) - ξ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ1)
  have h2ξ : (2 : ℂ) * ξ ≠ 0 := mul_ne_zero two_ne_zero hξ0
  have hN : ((5 / 2) * (ξ + ξ⁻¹)) • (1 : Matrix κ κ ℂ) - (5 : ℂ) • Dm =
      (5 / (2 * ξ)) • (1 - (2 * ξ) • Dm + (ξ ^ 2) • (1 : Matrix κ κ ℂ)) := by
    have h1 : 5 / (2 * ξ) * (2 * ξ) = 5 := div_mul_cancel₀ 5 h2ξ
    have h2 : (5 / 2) * (ξ + ξ⁻¹) = 5 / (2 * ξ) + 5 / (2 * ξ) * ξ ^ 2 := by
      have hinv : ξ⁻¹ * ξ = 1 := inv_mul_cancel₀ hξ0
      linear_combination (-(5 / 2) * ξ) * hinv
    linear_combination (norm := module) h1 • Dm + h2 • (1 : Matrix κ κ ℂ)
  have hdet : IsUnit (1 - (2 * ξ) • Dm + (ξ ^ 2) • (1 : Matrix κ κ ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hk : IsUnit (5 / (2 * ξ)) := isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) h2ξ)
  refine ⟨?_, ?_, fun z hz hz0 => count_of_root _ z hz hz0⟩
  · rw [hN, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (hk.pow _).mul hdet
  · set M := 1 - (2 * ξ) • Dm + (ξ ^ 2) • (1 : Matrix κ κ ℂ) with hMdef
    have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
    have hMinv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
    have e : 2 • (1 - ξ • Dm) - M = (1 - ξ ^ 2) • (1 : Matrix κ κ ℂ) := by
      rw [hMdef]
      module
    have h2C : 2 • ((1 - ξ • Dm) * M⁻¹) - 1 = (1 - ξ ^ 2) • M⁻¹ := by
      calc 2 • ((1 - ξ • Dm) * M⁻¹) - 1 = 2 • ((1 - ξ • Dm) * M⁻¹) - M * M⁻¹ := by rw [hMinv]
        _ = (2 • (1 - ξ • Dm) - M) * M⁻¹ := by rw [sub_mul (2 • (1 - ξ • Dm)) M M⁻¹, smul_mul_assoc]
        _ = (1 - ξ ^ 2) • M⁻¹ := by rw [e, smul_mul_assoc, one_mul]
    have hscalar : 2 * ξ / (5 * (1 - ξ ^ 2)) * (1 - ξ ^ 2) * (5 / (2 * ξ)) = 1 := by
      rw [div_mul_eq_mul_div, div_mul_div_comm,
        div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (by norm_num) hD) h2ξ)]
      ring
    symm
    apply Matrix.inv_eq_left_inv
    rw [h2C, hN, smul_smul, smul_mul_smul_comm, hMinv', hscalar, one_smul]

end ClosedDescription.DirectedSource
