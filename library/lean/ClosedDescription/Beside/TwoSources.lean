import Mathlib
import ClosedDescription.Field.Propagation
import ClosedDescription.Field.StaticField
import ClosedDescription.Field.FarField

/-!
# Sources of finite support, and the energy of two point sources

Two sources at relative rest are joined by the walk on the transverse graph: a vertex is a lattice point `y`
(three integers, in units of half the step) and a sheet `a`. A source of finite support puts the weight `b x₀`
at each vertex `x₀` of a finite set `S`; its field is the sum of the fields of unit sources at these vertices,
`φ = Σ_{x₀ ∈ S} b(x₀) φ_{x₀}` (`sourceField`). It is linear in the weights and solves the static equation
`5 φ - Σ_s φ(step s) = b` on `S` and `0` elsewhere (`sourceField_equation`).

* The far field of a unit source at `x₀`, measured from the origin: `|y| φ_{x₀}(y, a) → 1/(4π)` on the lattice
  of one parity when `x₀` lies on it. The length from the origin and the length from `x₀` differ by at most
  `|x₀|`, and the field falls off, so the shift of the centre does not change the limit
  (`fieldFrom_far_centered`).
* Hence the far field of a source of finite support is that of its total weight: `|y| φ(y, a) → (Σ b)/(4π)`
  (`sourceField_far`). In the units of the step `e` the distance is `r = (e/2)|y|` and `r φ → (e/(8π)) Σ b`;
  its flux `4π (e/(8π)) Σ b = e Σ b/2` is the total weight in units of the unit flux
  (`sourceField_far_step`). A source of total weight zero has `|y| φ → 0`: the two ends of a step, with the
  weights `+1` and `-1`, have no far field of the order `1/|y|` (`sourceField_far_zero`, `step_ends_far`). The
  parity of the points of the source is needed: a point that is not of one parity with `y` gives nothing at `y`.
* The energy `W(q) = (1/e) qᵀ K q` of the charge `Q₁` at `x₁` and `Q₂` at `x₂` exceeds the energies of the two
  charges alone by the cross term `(2/e) Q₁ Q₂ K(x₁, x₂)`, also when `x₁ = x₂` (`cross_term`); with `Q₁ = 1`,
  `Q₂ = -1` it is the work of two opposite unit fluxes (`cross_term_opposite`). At the distance `r` it is
  `Q₁ Q₂/(4π r)` in the limit (`cross_term_far`); an energy that is `4πC` times the energy of the fluxes has
  the cross term `C Q₁ Q₂/r` in the limit (`cross_term_far_coefficient`). `two_sources` states the far field of
  a source, the far field of a source of total weight zero, and the two limits of the cross term together.

Thing: sources of finite support on the graph across the common displacement of two sources at relative rest.
Unknown: the far field of a source; the part of the energy of two point sources that depends on both.
Uses: `Propagation` (`TVtx`, `tStep`, `nbrSum`, `energy`, `fieldOf`, `energy_polarization`, `unit_flux`);
`StaticField` (`OneParity`, `origin`, `staticField`, `fin2_cases`, `tStep_sheet_zero`, `tStep_sheet_one`,
`oneParity_add_tWz`, `oneParity_sub_tWz`); `FarField` (`fieldFrom`, `fieldFrom_origin`, `fieldFrom_sheet_zero`,
`fieldFrom_sheet_one`, `fieldFrom_symm`, `fieldFrom_equation`, `fieldFrom_far`, `static_field_unconditional`,
`staticField_far_step`, `sqrt_sum_sq_le`, `work_opposite_fluxes`); Mathlib.
Gives: `sourceField`, `sourceField_empty`, `sourceField_singleton`, `sourceField_add` (1); `sourceField_equation`
(2); `fieldFrom_far_centered` (3); `sourceField_far` (4); `sourceField_far_step` (5); `sourceField_far_zero`,
`tStep_ne`, `step_ends_far` (6); `cross_term` (7); `cross_term_far` (8); `cross_term_far_coefficient` (9);
`two_sources` (10).
-/

namespace ClosedDescription.TwoSources

open ClosedDescription.Propagation (TVtx tStep nbrSum)
open ClosedDescription.StaticField (OneParity origin staticField)
open ClosedDescription.FarField (fieldFrom)

noncomputable section

/-! ## 1. A source of finite support -/

/-- **The field of a source of finite support**: the weight `b x₀` at each vertex `x₀` of the finite set `S`,
each weight with the field of a unit source at its vertex. -/
def sourceField (S : Finset TVtx) (b : TVtx → ℝ) (x : TVtx) : ℝ :=
  ∑ x₀ ∈ S, b x₀ * fieldFrom x₀ x

/-- No source, no field. -/
theorem sourceField_empty (b : TVtx → ℝ) (x : TVtx) : sourceField ∅ b x = 0 := by
  simp only [sourceField, Finset.sum_empty]

/-- **A point source**: the field of the weight `b x₀` at the vertex `x₀`. -/
theorem sourceField_singleton (x₀ : TVtx) (b : TVtx → ℝ) (x : TVtx) :
    sourceField {x₀} b x = b x₀ * fieldFrom x₀ x := by
  simp only [sourceField, Finset.sum_singleton]

/-- **The field is additive in the weights.** -/
theorem sourceField_add (S : Finset TVtx) (b b' : TVtx → ℝ) (x : TVtx) :
    sourceField S (b + b') x = sourceField S b x + sourceField S b' x := by
  simp only [sourceField, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The field is homogeneous in the weights. -/
theorem sourceField_smul (S : Finset TVtx) (c : ℝ) (b : TVtx → ℝ) (x : TVtx) :
    sourceField S (c • b) x = c * sourceField S b x := by
  simp only [sourceField, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-! ## 2. The static equation of a source of finite support -/

/-- The sum over the five neighbours of the field of a source is the weighted sum of the neighbour sums of the
fields of its points. -/
theorem nbrSum_sourceField (S : Finset TVtx) (b : TVtx → ℝ) (x : TVtx) :
    nbrSum tStep (sourceField S b) x = ∑ x₀ ∈ S, b x₀ * nbrSum tStep (fieldFrom x₀) x := by
  simp only [Propagation.nbrSum, sourceField, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The field of a source of finite support solves the static equation with that source**:
`5 φ - Σ_s φ(step s) = b` on `S`, and `0` off `S`. -/
theorem sourceField_equation (S : Finset TVtx) (b : TVtx → ℝ) (x : TVtx) :
    5 * sourceField S b x - nbrSum tStep (sourceField S b) x = if x ∈ S then b x else 0 := by
  rw [nbrSum_sourceField]
  have h : ∀ x₀ ∈ S, b x₀ * (5 * fieldFrom x₀ x - nbrSum tStep (fieldFrom x₀) x) =
      if x = x₀ then b x₀ else 0 := by
    intro x₀ _
    rw [FarField.fieldFrom_equation]
    split_ifs <;> ring
  calc 5 * sourceField S b x - ∑ x₀ ∈ S, b x₀ * nbrSum tStep (fieldFrom x₀) x
      = ∑ x₀ ∈ S, b x₀ * (5 * fieldFrom x₀ x - nbrSum tStep (fieldFrom x₀) x) := by
        rw [sourceField, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x₀ _ => by ring
    _ = ∑ x₀ ∈ S, if x = x₀ then b x₀ else 0 := Finset.sum_congr rfl h
    _ = if x ∈ S then b x else 0 := Finset.sum_ite_eq S x b

/-! ## 3. The far field of a unit source, measured from the origin -/

/-- **The field of a unit source is not negative.** -/
theorem fieldFrom_nonneg (x₀ x : TVtx) : 0 ≤ fieldFrom x₀ x := by
  obtain ⟨y₀, b₀⟩ := x₀
  obtain ⟨y, a⟩ := x
  have hK : ∀ z : TVtx, 0 ≤ staticField z := FarField.static_field_unconditional.2.2.2.2.1
  rcases StaticField.fin2_cases b₀ with rfl | rfl
  · rw [FarField.fieldFrom_sheet_zero]
    exact hK _
  · rw [FarField.fieldFrom_sheet_one]
    exact hK _

/-- The difference of two lattice points of one parity is of one parity. -/
theorem oneParity_sub_of {y y₀ : Fin 3 → ℤ} (hy : OneParity y) (h₀ : OneParity y₀) :
    OneParity (y - y₀) := by
  simp only [StaticField.OneParity, Pi.sub_apply] at hy h₀ ⊢
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨h3, h4⟩ := h₀
  exact ⟨by omega, by omega⟩

/-- **A shift of the centre changes the length by at most the length of the shift**:
`| |y| - |y - y₀| | ≤ |y₀|`. -/
theorem length_shift_le (y y₀ : Fin 3 → ℤ) :
    |Real.sqrt (∑ i, (y i : ℝ) ^ 2) - Real.sqrt (∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2)| ≤
      Real.sqrt (∑ i, (y₀ i : ℝ) ^ 2) := by
  have m1 : Real.sqrt (∑ i, (y i : ℝ) ^ 2) ≤
      Real.sqrt (∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2) + Real.sqrt (∑ i, (y₀ i : ℝ) ^ 2) :=
    FarField.sqrt_sum_sq_le fun i => by ring
  have m2 : Real.sqrt (∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2) ≤
      Real.sqrt (∑ i, (y i : ℝ) ^ 2) + Real.sqrt (∑ i, (-(y₀ i : ℝ)) ^ 2) :=
    FarField.sqrt_sum_sq_le fun i => by ring
  have e : ∑ i, (-(y₀ i : ℝ)) ^ 2 = ∑ i, (y₀ i : ℝ) ^ 2 := by simp only [neg_sq]
  rw [e] at m2
  rw [abs_le]
  constructor <;> linarith

/-- The algebra of a shifted centre: if `b k` is near `L`, `k ≥ 0`, `|a - b| ≤ d` and `b` is large, then `a k`
is near `L`. -/
theorem far_shift_algebra {a b d k L ε : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hab : |a - b| ≤ d)
    (hbd : 2 * d * (L + ε / 2) ≤ b * ε) (hF : |b * k - L| < ε / 2) : |a * k - L| < ε := by
  obtain ⟨f1, f2⟩ := abs_lt.1 hF
  have f3 : b * k ≤ L + ε / 2 := by linarith
  have hd : 0 ≤ d := le_trans (abs_nonneg _) hab
  have h1 : d * (b * k) ≤ d * (L + ε / 2) := mul_le_mul_of_nonneg_left f3 hd
  have h2 : b * (2 * d * k) ≤ b * ε := by nlinarith
  have h3 : 2 * d * k ≤ ε := le_of_mul_le_mul_left h2 hb
  have h4 : |(a - b) * k| ≤ d * k := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_right hab hk
  obtain ⟨g1, g2⟩ := abs_le.1 h4
  have e : a * k - L = (a - b) * k + (b * k - L) := by ring
  rw [e, abs_lt]
  constructor <;> linarith

/-- **The far field of a unit source at `x₀`, measured from the origin**: `|y| φ_{x₀}(y, a) → 1/(4π)` on the
lattice of one parity, on both sheets, when `x₀` lies on that lattice. -/
theorem fieldFrom_far_centered (x₀ : TVtx) (h₀ : OneParity x₀.1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * fieldFrom x₀ (y, a) - 1 / (4 * Real.pi)| < ε := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := FarField.fieldFrom_far x₀ (ε / 2) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, Real.sqrt (∑ i, (x₀.1 i : ℝ) ^ 2) = d := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ Real.sqrt_nonneg _
  obtain ⟨B, hB1, hBR, hBc⟩ : ∃ B : ℝ, 1 ≤ B ∧ R₁ ≤ B ∧ 2 * d * (1 / (4 * Real.pi) + ε / 2) ≤ B * ε := by
    refine ⟨max (max R₁ 1) (2 * d * (1 / (4 * Real.pi) + ε / 2) / ε),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
    have h := mul_le_mul_of_nonneg_right
      (le_max_right (max R₁ 1) (2 * d * (1 / (4 * Real.pi) + ε / 2) / ε)) hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at h
  refine ⟨(B + d) ^ 2, fun y a hy hR => ?_⟩
  have hsy : B + d ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) := by
    calc B + d = Real.sqrt ((B + d) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) := Real.sqrt_le_sqrt hR
  have hab := length_shift_le y x₀.1
  rw [hd] at hab
  have hb : B ≤ Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) := by
    have := (abs_le.1 hab).2
    linarith
  have hsq : Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) ^ 2 =
      ∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hb1 : 1 ≤ Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) := le_trans hB1 hb
  have hbb : Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) ≤
      Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) ^ 2 := by nlinarith
  have hz : R₁ ≤ ∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2 := by linarith
  have hF := hR₁ y a (oneParity_sub_of hy h₀) hz
  have hbε : 2 * d * (1 / (4 * Real.pi) + ε / 2) ≤
      Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) * ε :=
    le_trans hBc (mul_le_mul_of_nonneg_right hb hε.le)
  exact far_shift_algebra (fieldFrom_nonneg x₀ (y, a)) (by linarith) hab hbε hF

/-! ## 4. Limits far away on the lattice of one parity -/

/-- **A limit far away on the lattice of one parity**: for every `ε > 0` there is a radius beyond which
`|F y a - L| < ε` at every lattice point `y` of one parity, on both sheets. -/
def FarLimit (F : (Fin 3 → ℤ) → Fin 2 → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
    |F y a - L| < ε

/-- A constant factor multiplies the limit. -/
theorem FarLimit.const_mul {F : (Fin 3 → ℤ) → Fin 2 → ℝ} {L : ℝ} (h : FarLimit F L) (c : ℝ) :
    FarLimit (fun y a => c * F y a) (c * L) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨R, hR⟩ := h (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨R, fun y a hy hRy => ?_⟩
  have h1 : |F y a - L| < ε / (|c| + 1) := hR y a hy hRy
  have h2 : |c| * |F y a - L| ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left h1.le (abs_nonneg c)
  have h3 : |c| * (ε / (|c| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hc]
    nlinarith [abs_nonneg c]
  show |c * F y a - c * L| < ε
  rw [← mul_sub, abs_mul]
  linarith

/-- The limit of a sum is the sum of the limits. -/
theorem FarLimit.add {F G : (Fin 3 → ℤ) → Fin 2 → ℝ} {L M : ℝ} (hF : FarLimit F L) (hG : FarLimit G M) :
    FarLimit (fun y a => F y a + G y a) (L + M) := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := hF (ε / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := hG (ε / 2) (by positivity)
  refine ⟨max R₁ R₂, fun y a hy hR => ?_⟩
  obtain ⟨p1, p2⟩ := abs_lt.1 (hR₁ y a hy (le_trans (le_max_left _ _) hR))
  obtain ⟨q1, q2⟩ := abs_lt.1 (hR₂ y a hy (le_trans (le_max_right _ _) hR))
  show |F y a + G y a - (L + M)| < ε
  rw [abs_lt]
  constructor <;> linarith

/-- **The limit of a finite sum is the sum of the limits.** -/
theorem farLimit_sum {ι : Type*} (S : Finset ι) (F : ι → (Fin 3 → ℤ) → Fin 2 → ℝ) (L : ι → ℝ) :
    (∀ i ∈ S, FarLimit (F i) (L i)) → FarLimit (fun y a => ∑ i ∈ S, F i y a) (∑ i ∈ S, L i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ ε hε
    refine ⟨0, fun y a _ _ => ?_⟩
    simpa using hε
  | @insert i S hi ih =>
    intro h
    have h3 := (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h3

/-- The far field of a unit source at a vertex of one parity, as a limit far away. -/
theorem farLimit_fieldFrom (x₀ : TVtx) (h₀ : OneParity x₀.1) :
    FarLimit (fun y a => Real.sqrt (∑ i, (y i : ℝ) ^ 2) * fieldFrom x₀ (y, a)) (1 / (4 * Real.pi)) :=
  fieldFrom_far_centered x₀ h₀

/-! ## 5. The far field of a source of finite support -/

/-- **The far field of a source of finite support is that of its total weight**: `|y| φ(y, a) → (Σ b)/(4π)` on
the lattice of one parity, on both sheets, when every point of the source lies on that lattice. -/
theorem sourceField_far (S : Finset TVtx) (b : TVtx → ℝ) (hS : ∀ x₀ ∈ S, OneParity x₀.1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a) - (∑ x₀ ∈ S, b x₀) / (4 * Real.pi)| < ε := by
  have h : FarLimit (fun y a => ∑ x₀ ∈ S, b x₀ * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * fieldFrom x₀ (y, a)))
      (∑ x₀ ∈ S, b x₀ * (1 / (4 * Real.pi))) :=
    farLimit_sum S (fun x₀ y a => b x₀ * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * fieldFrom x₀ (y, a)))
      (fun x₀ => b x₀ * (1 / (4 * Real.pi)))
      (fun x₀ hx₀ => (farLimit_fieldFrom x₀ (hS x₀ hx₀)).const_mul (b x₀))
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun y a hy hRy => ?_⟩
  have e1 : Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a) =
      ∑ x₀ ∈ S, b x₀ * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * fieldFrom x₀ (y, a)) := by
    rw [sourceField, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₀ _ => by ring
  have e2 : (∑ x₀ ∈ S, b x₀) / (4 * Real.pi) = ∑ x₀ ∈ S, b x₀ * (1 / (4 * Real.pi)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x₀ _ => by ring
  rw [e1, e2]
  exact hR y a hy hRy

/-- **The far field of a source in the units of the step `e`**: with the distance `r = (e/2)|y|`,
`r φ(y, a) → (e/(8π)) Σ b`; the flux, `4π` times this constant, is `e Σ b/2`: the total weight in units of the
unit flux `2/e`. -/
theorem sourceField_far_step (S : Finset TVtx) (b : TVtx → ℝ) (hS : ∀ x₀ ∈ S, OneParity x₀.1) (e : ℝ)
    (he : 0 < e) :
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a) -
        e / (8 * Real.pi) * ∑ x₀ ∈ S, b x₀| < ε) ∧
    4 * Real.pi * (e / (8 * Real.pi) * ∑ x₀ ∈ S, b x₀) = e * (∑ x₀ ∈ S, b x₀) / 2 := by
  refine ⟨?_, ?_⟩
  · have h : FarLimit (fun y a => Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a))
        ((∑ x₀ ∈ S, b x₀) / (4 * Real.pi)) := sourceField_far S b hS
    intro ε hε
    obtain ⟨R, hR⟩ := h.const_mul (e / 2) ε hε
    refine ⟨R, fun y a hy hRy => ?_⟩
    have e1 : e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a) -
        e / (8 * Real.pi) * ∑ x₀ ∈ S, b x₀ =
        e / 2 * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a)) -
          e / 2 * ((∑ x₀ ∈ S, b x₀) / (4 * Real.pi)) := by ring
    rw [e1]
    exact hR y a hy hRy
  · rw [mul_comm (e / (8 * Real.pi))]
    exact (Propagation.unit_flux he.ne' _).1

/-! ## 6. A source of total weight zero; the two ends of a step -/

/-- **A source of total weight zero has no far field of the order `1/|y|`**: `|y| φ(y, a) → 0`. -/
theorem sourceField_far_zero (S : Finset TVtx) (b : TVtx → ℝ) (hS : ∀ x₀ ∈ S, OneParity x₀.1)
    (hb : ∑ x₀ ∈ S, b x₀ = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a)| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := sourceField_far S b hS ε hε
  refine ⟨R, fun y a hy hRy => ?_⟩
  have h := hR y a hy hRy
  rwa [hb, zero_div, sub_zero] at h

/-- **A step changes the sheet**, so it never ends where it starts. -/
theorem tStep_ne (s : Fin 5) (x : TVtx) : tStep s x ≠ x := by
  obtain ⟨y, a⟩ := x
  rcases StaticField.fin2_cases a with rfl | rfl
  · rw [StaticField.tStep_sheet_zero]
    intro h
    exact absurd (Prod.mk.inj h).2 (by decide)
  · rw [StaticField.tStep_sheet_one]
    intro h
    exact absurd (Prod.mk.inj h).2 (by decide)

/-- A step keeps the lattice of one parity. -/
theorem oneParity_tStep (s : Fin 5) (x : TVtx) (hx : OneParity x.1) : OneParity (tStep s x).1 := by
  obtain ⟨y, a⟩ := x
  rcases StaticField.fin2_cases a with rfl | rfl
  · rw [StaticField.tStep_sheet_zero]
    exact (StaticField.oneParity_add_tWz y s).2 hx
  · rw [StaticField.tStep_sheet_one]
    exact (StaticField.oneParity_sub_tWz y s).2 hx

/-- **The two ends of a step have no far field of the order `1/|y|`**: the weight `1` at `x` and `-1` at
`step s x` give `|y| φ(y, a) → 0`. -/
theorem step_ends_far (x : TVtx) (hx : OneParity x.1) (s : Fin 5) (b : TVtx → ℝ) (h1 : b x = 1)
    (h2 : b (tStep s x) = -1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField {x, tStep s x} b (y, a)| < ε := by
  have hne : x ≠ tStep s x := fun h => tStep_ne s x h.symm
  refine sourceField_far_zero {x, tStep s x} b ?_ ?_
  · intro x₀ hx₀
    rcases Finset.mem_insert.1 hx₀ with rfl | h
    · exact hx
    · rw [Finset.mem_singleton.1 h]
      exact oneParity_tStep s x hx
  · rw [Finset.sum_pair hne, h1, h2]
    norm_num

/-! ## 7. The cross term of the energy of two point sources -/

/-- **The cross term of the energy of two point sources**: with the charge `Q₁` at `x₁` and `Q₂` at `x₂`, the
energy beyond what the two charges have alone is `(2/e) Q₁ Q₂` times the field of the one at the other; it
holds also for `x₁ = x₂`. -/
theorem cross_term {X : Type*} [Fintype X] [DecidableEq X] (v : X → TVtx) (e Q₁ Q₂ : ℝ) (x₁ x₂ : X) :
    Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e
        (Q₁ • Pi.single x₁ 1 + Q₂ • Pi.single x₂ 1) -
      Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (Q₁ • Pi.single x₁ 1) -
      Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (Q₂ • Pi.single x₂ 1) =
      2 / e * Q₁ * Q₂ * fieldFrom (v x₁) (v x₂) := by
  have hK : Matrix.transpose (Matrix.of fun x x' => fieldFrom (v x) (v x')) =
      Matrix.of fun x x' => fieldFrom (v x) (v x') := by
    ext i k
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact FarField.fieldFrom_symm (v k) (v i)
  rw [(Propagation.energy_polarization _ hK e _ _).1]
  simp [Propagation.fieldOf, Matrix.mulVec, dotProduct, Pi.single_apply]
  ring

/-- With the charges `1` and `-1` the cross term is the work of two opposite unit fluxes. -/
theorem cross_term_opposite {X : Type*} [Fintype X] [DecidableEq X] (v : X → TVtx) (e : ℝ) (x₁ x₂ : X) :
    Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e
        ((1 : ℝ) • Pi.single x₁ 1 + (-1 : ℝ) • Pi.single x₂ 1) -
      Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e ((1 : ℝ) • Pi.single x₁ 1) -
      Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e ((-1 : ℝ) • Pi.single x₂ 1) =
    Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (Pi.single x₁ 1 + -Pi.single x₂ 1) -
      Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (Pi.single x₁ 1) -
      Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (-Pi.single x₂ 1) := by
  rw [cross_term, FarField.work_opposite_fluxes]
  ring

/-! ## 8. The cross term far apart, also with a coefficient -/

/-- A constant factor multiplies a limit far away on one sheet. -/
theorem sheet_const_mul {G : (Fin 3 → ℤ) → ℝ} {L : ℝ} (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |G y - L| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |c * G y - c * L| < ε := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨R, hR⟩ := h (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨R, fun y hy hRy => ?_⟩
  have h1 : |G y - L| < ε / (|c| + 1) := hR y hy hRy
  have h2 : |c| * |G y - L| ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left h1.le (abs_nonneg c)
  have h3 : |c| * (ε / (|c| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hc]
    nlinarith [abs_nonneg c]
  rw [← mul_sub, abs_mul]
  linarith

/-- **The cross term of two point sources far apart**: at the distance `r = (e/2)|y|`,
`r (2/e) Q₁ Q₂ K → Q₁ Q₂/(4π)`, so the cross term is `Q₁ Q₂/(4π r)` in the limit. -/
theorem cross_term_far (e : ℝ) (he : 0 < e) (Q₁ Q₂ : ℝ) (a : Fin 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a)) -
        Q₁ * Q₂ / (4 * Real.pi)| < ε := by
  have h := sheet_const_mul (Q₁ * Q₂) (FarField.staticField_far_step e he a).2
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun y hy hRy => ?_⟩
  have key : e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a)) -
      Q₁ * Q₂ / (4 * Real.pi) =
      Q₁ * Q₂ * (e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * staticField (y, a))) -
        Q₁ * Q₂ * (1 / (4 * Real.pi)) := by
    rw [FarField.fieldFrom_origin]
    ring
  rw [key]
  exact hR y hy hRy

/-- **The cross term with a coefficient**: an energy that is `4πC` times the energy of the fluxes has, between
two point sources at the distance `r = (e/2)|y|`, the cross term `C Q₁ Q₂/r` in the limit:
`r · 4πC (2/e) Q₁ Q₂ K → C Q₁ Q₂`. -/
theorem cross_term_far_coefficient (e : ℝ) (he : 0 < e) (C Q₁ Q₂ : ℝ) (a : Fin 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) *
          (4 * Real.pi * C * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a))) - C * Q₁ * Q₂| < ε := by
  have h := sheet_const_mul (4 * Real.pi * C) (cross_term_far e he Q₁ Q₂ a)
  have h4 : 4 * Real.pi * (4 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun y hy hRy => ?_⟩
  have e1 : 4 * Real.pi * C * (Q₁ * Q₂ / (4 * Real.pi)) =
      C * Q₁ * Q₂ * (4 * Real.pi * (4 * Real.pi)⁻¹) := by ring
  have key : e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) *
        (4 * Real.pi * C * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a))) - C * Q₁ * Q₂ =
      4 * Real.pi * C *
          (e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a))) -
        4 * Real.pi * C * (Q₁ * Q₂ / (4 * Real.pi)) := by
    rw [e1, h4]
    ring
  rw [key]
  exact hR y hy hRy

/-! ## 9. Two sources -/

/-- **Two sources at relative rest**: the far field of a source of finite support is that of its total weight;
a source of total weight zero has no far field of the order `1/|y|`; the cross term of the energy of two point
sources is `Q₁ Q₂/(4π r)` at the distance `r` in the limit, and `C Q₁ Q₂/r` for an energy with the
coefficient `4πC`. -/
theorem two_sources :
    (∀ (S : Finset TVtx) (b : TVtx → ℝ), (∀ x₀ ∈ S, OneParity x₀.1) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
        |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a) - (∑ x₀ ∈ S, b x₀) / (4 * Real.pi)| < ε) ∧
    (∀ (S : Finset TVtx) (b : TVtx → ℝ), (∀ x₀ ∈ S, OneParity x₀.1) → ∑ x₀ ∈ S, b x₀ = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
        |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * sourceField S b (y, a)| < ε) ∧
    (∀ e : ℝ, 0 < e → ∀ (Q₁ Q₂ : ℝ) (a : Fin 2),
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
        |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a)) -
          Q₁ * Q₂ / (4 * Real.pi)| < ε) ∧
    (∀ e : ℝ, 0 < e → ∀ (C Q₁ Q₂ : ℝ) (a : Fin 2),
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
        |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) *
            (4 * Real.pi * C * (2 / e * Q₁ * Q₂ * fieldFrom origin (y, a))) - C * Q₁ * Q₂| < ε) :=
  ⟨sourceField_far, sourceField_far_zero, cross_term_far, cross_term_far_coefficient⟩

end

end ClosedDescription.TwoSources
