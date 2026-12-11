import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Field.Source

/-!
# The field as the variable

A source `j` on a finite set of points, with a symmetric kernel `K` and its inverse `Kinv`
(`K * Kinv = 1`), has the field `φ = g Kinv j` (`fieldOfSource`) and the work `W[j] = (g/2) j·Kinv j`
(`work`); the derivative of the work along every line of sources is the field (`hasDerivAt_work_line`).

Taking the field as the variable, the form `Γ[φ] = (1/(2g)) φ·K φ` (`action`) is the work with the
square completed (`completing_square`). For `g > 0` and a positive kernel, `Γ[φ]` is the greatest value of
`φ·j - W[j]` over the sources (`transform`), and `W[j]` is the greatest value of `j·φ - Γ[φ]` over the
fields, attained at the field of the source (`transform_back`): each form is the Legendre transform of the
other. The derivative of `Γ` along a line of fields is `(1/g) dφ·K φ` (`hasDerivAt_action_line`), and the
field equation `K φ = g j` says exactly that `Γ[φ] - j·φ` is stationary along every line
(`stationary_iff_field_equation`). The energy of two sources beyond what each has alone is the same number
`j₁·φ₂` in either variable (`two_sources_work`, `two_sources_action`). For a work of the opposite sign the
transform is a least value (`transform_neg`).

On the sixteen joint outcomes, `L = 5 - A` is the Laplacian of their graph (`lap`). The form `φ·L φ` is half
the sum, over every point and each of its five lines, of the squared difference of the field along the line
(`dot_lap`), and `L (L - 4)(L - 8) = 0` (`lap_cubic`): the spectrum lies in `{0, 4, 8}`. For `s < 0` the
kernel `L - s` is bounded below by `-s` (`shifted_lower`), has an inverse on both sides (`shifted_mul_inv`,
`shifted_inv_mul`), and the inverse is positive (`shifted_inv_pos`); so every statement above holds there
(`sixteen_hypotheses`, `transform_sixteen`, `transform_back_sixteen`, `derivatives_sixteen`,
`field_variable`). At `s = 0`, `L φ` has sum zero for every `φ` (`sum_lap_mulVec`); a source of sum zero has
exactly one field of sum zero, `φ = (g/32)(12 - L) j` (`field_at_zero`, `field_at_zero_unique`), and for
`g ≠ 0` a source of nonzero sum has no field (`no_field_of_sum_ne_zero`; for `g = 0` the field `0` solves
the equation, `field_of_zero_coupling`).

Two controls: a symmetric kernel that is its own inverse and is not positive breaks the bound of the
transform (`control_not_positive`), and the coefficient `1/g` in the place of `1/(2g)` breaks the completed
square (`control_coefficient`).

Thing: a source on the sixteen joint outcomes and its field.
Unknown: the form in the field whose stationary point is the field equation.
Uses: `RestEnergy` (`laplacian`, `adj_sq_int`); `Source` (`shifted_transpose`); `Problem.Graph` (`Vtx`, `G`, `step`, `g_inj`, `adj_iff_step`); Mathlib.
Gives: `work`, `fieldOfSource`, `action`; `completing_square`, `transform`, `transform_back`, `hasDerivAt_work_line`, `hasDerivAt_action_line`, `stationary_iff_field_equation`, `two_sources_work`, `two_sources_action`, `transform_neg`; `lap`, `dot_lap`, `lap_cubic`, `shifted_lower`, `shifted_mul_inv`, `shifted_inv_mul`, `shifted_inv_pos`, `laplacian_sixteen`, `sixteen_hypotheses`, `transform_sixteen`, `transform_back_sixteen`, `derivatives_sixteen`; `sum_lap_mulVec`, `field_at_zero`, `field_at_zero_unique`, `no_field_of_sum_ne_zero`, `at_zero`; `control_not_positive`, `control_coefficient`; `field_variable`.
-/

namespace ClosedDescription.FieldVariable

open scoped Matrix

/-! ## A source and its field on a finite set of points -/

section General

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The work of a source: `W[j] = (g/2) j·Kinv j`. -/
noncomputable def work (g : ℝ) (Kinv : Matrix X X ℝ) (j : X → ℝ) : ℝ :=
  g / 2 * (j ⬝ᵥ (Kinv *ᵥ j))

/-- The field of a source: `φ = g Kinv j`. -/
noncomputable def fieldOfSource (g : ℝ) (Kinv : Matrix X X ℝ) (j : X → ℝ) : X → ℝ :=
  g • (Kinv *ᵥ j)

/-- The form in the field: `Γ[φ] = (1/(2g)) φ·K φ`. -/
noncomputable def action (g : ℝ) (K : Matrix X X ℝ) (φ : X → ℝ) : ℝ :=
  1 / (2 * g) * (φ ⬝ᵥ (K *ᵥ φ))

variable {K Kinv : Matrix X X ℝ}

omit [DecidableEq X] in
/-- A symmetric matrix moves across the dot product. -/
theorem dot_mulVec_of_symm (hK : Kᵀ = K) (u v : X → ℝ) : (K *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (K *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK]

/-- The inverse of a symmetric matrix is symmetric. -/
theorem inv_transpose (hK : Kᵀ = K) (hKK : K * Kinv = 1) : Kinvᵀ = Kinv := by
  calc Kinvᵀ = Kinvᵀ * (K * Kinv) := by rw [hKK, Matrix.mul_one]
    _ = Kinvᵀ * Kᵀ * Kinv := by rw [hK, Matrix.mul_assoc]
    _ = (K * Kinv)ᵀ * Kinv := by rw [Matrix.transpose_mul]
    _ = Kinv := by rw [hKK, Matrix.transpose_one, Matrix.one_mul]

/-- **Completing the square**: `φ·j - W[j] = Γ[φ] - (g/2) (j - Kφ/g)·Kinv (j - Kφ/g)`. -/
theorem completing_square (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0) (φ j : X → ℝ) :
    φ ⬝ᵥ j - work g Kinv j =
      action g K φ - g / 2 * ((j - (1 / g) • (K *ᵥ φ)) ⬝ᵥ (Kinv *ᵥ (j - (1 / g) • (K *ᵥ φ)))) := by
  have hKK' : Kinv * K = 1 := mul_eq_one_comm.1 hKK
  have e1 : Kinv *ᵥ (K *ᵥ φ) = φ := by
    rw [Matrix.mulVec_mulVec, hKK', Matrix.one_mulVec]
  have e2 : (K *ᵥ φ) ⬝ᵥ (Kinv *ᵥ j) = φ ⬝ᵥ j := by
    rw [dot_mulVec_of_symm hK, Matrix.mulVec_mulVec, hKK, Matrix.one_mulVec]
  have e3 : (K *ᵥ φ) ⬝ᵥ φ = φ ⬝ᵥ (K *ᵥ φ) := dotProduct_comm _ _
  have e4 : j ⬝ᵥ φ = φ ⬝ᵥ j := dotProduct_comm _ _
  simp only [work, action, Matrix.mulVec_sub, Matrix.mulVec_smul, e1, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, e2, e3, e4]
  field_simp
  ring

/-- The square vanishes at `j = Kφ/g`. -/
theorem transform_eq (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0) (φ : X → ℝ) :
    φ ⬝ᵥ ((1 / g) • (K *ᵥ φ)) - work g Kinv ((1 / g) • (K *ᵥ φ)) = action g K φ := by
  rw [completing_square hK hKK hg, sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero]

/-- For `g > 0` and a positive `Kinv`: `φ·j - W[j] ≤ Γ[φ]` for every source `j`. -/
theorem transform_le (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : 0 < g)
    (hpos : ∀ x, 0 ≤ x ⬝ᵥ (Kinv *ᵥ x)) (φ j : X → ℝ) :
    φ ⬝ᵥ j - work g Kinv j ≤ action g K φ := by
  rw [completing_square hK hKK hg.ne']
  have h1 := hpos (j - (1 / g) • (K *ᵥ φ))
  have h2 : 0 ≤ g / 2 * ((j - (1 / g) • (K *ᵥ φ)) ⬝ᵥ (Kinv *ᵥ (j - (1 / g) • (K *ᵥ φ)))) :=
    mul_nonneg (by positivity) h1
  linarith

/-- **The transform**: for `g > 0` and a positive `Kinv`, `Γ[φ]` is the greatest value of `φ·j - W[j]`
over the sources, attained at `j = Kφ/g`. -/
theorem transform (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : 0 < g)
    (hpos : ∀ x, 0 ≤ x ⬝ᵥ (Kinv *ᵥ x)) (φ : X → ℝ) :
    IsGreatest (Set.range fun j => φ ⬝ᵥ j - work g Kinv j) (action g K φ) :=
  ⟨⟨(1 / g) • (K *ᵥ φ), transform_eq hK hKK hg.ne' φ⟩, by
    rintro _ ⟨j, rfl⟩
    exact transform_le hK hKK hg hpos φ j⟩

/-- Completing the square in the field: `j·φ - Γ[φ] = W[j] - (1/(2g)) (φ - φ_j)·K (φ - φ_j)`. -/
theorem completing_square_field (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0)
    (j φ : X → ℝ) :
    j ⬝ᵥ φ - action g K φ = work g Kinv j - 1 / (2 * g) *
      ((φ - fieldOfSource g Kinv j) ⬝ᵥ (K *ᵥ (φ - fieldOfSource g Kinv j))) := by
  have e1 : K *ᵥ fieldOfSource g Kinv j = g • j := by
    rw [fieldOfSource, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hKK, Matrix.one_mulVec]
  have e2 : fieldOfSource g Kinv j ⬝ᵥ (K *ᵥ φ) = g * (j ⬝ᵥ φ) := by
    rw [← dot_mulVec_of_symm hK, e1, smul_dotProduct, smul_eq_mul]
  have e3 : fieldOfSource g Kinv j ⬝ᵥ j = g * (j ⬝ᵥ (Kinv *ᵥ j)) := by
    rw [fieldOfSource, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have e4 : φ ⬝ᵥ j = j ⬝ᵥ φ := dotProduct_comm _ _
  simp only [work, action, Matrix.mulVec_sub, e1, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_eq_mul, e2, e3, e4]
  field_simp
  ring

/-- The square in the field vanishes at the field of the source. -/
theorem transform_back_eq (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0) (j : X → ℝ) :
    j ⬝ᵥ fieldOfSource g Kinv j - action g K (fieldOfSource g Kinv j) = work g Kinv j := by
  rw [completing_square_field hK hKK hg, sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
    sub_zero]

/-- **The transform back**: for `g > 0` and a positive `K`, `W[j]` is the greatest value of `j·φ - Γ[φ]`
over the fields, attained at the field of the source `φ = g Kinv j`. -/
theorem transform_back (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : 0 < g)
    (hpos : ∀ x, 0 ≤ x ⬝ᵥ (K *ᵥ x)) (j : X → ℝ) :
    IsGreatest (Set.range fun φ => j ⬝ᵥ φ - action g K φ) (work g Kinv j) := by
  refine ⟨⟨fieldOfSource g Kinv j, transform_back_eq hK hKK hg.ne' j⟩, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    show j ⬝ᵥ φ - action g K φ ≤ work g Kinv j
    rw [completing_square_field hK hKK hg.ne']
    have h1 := hpos (φ - fieldOfSource g Kinv j)
    have h2 : 0 ≤ 1 / (2 * g) *
        ((φ - fieldOfSource g Kinv j) ⬝ᵥ (K *ᵥ (φ - fieldOfSource g Kinv j))) :=
      mul_nonneg (by positivity) h1
    linarith

/-- **The derivative of the work is the field**: along `j + t dj` the derivative of `W` at `t = m` is
`dj·φ(j + m dj)`. -/
theorem hasDerivAt_work_line (hK : Kᵀ = K) (hKK : K * Kinv = 1) (g : ℝ) (j dj : X → ℝ) (m : ℝ) :
    HasDerivAt (fun t : ℝ => work g Kinv (j + t • dj)) (dj ⬝ᵥ fieldOfSource g Kinv (j + m • dj)) m := by
  have hKi := inv_transpose hK hKK
  have hs : j ⬝ᵥ (Kinv *ᵥ dj) = dj ⬝ᵥ (Kinv *ᵥ j) :=
    (dot_mulVec_of_symm hKi j dj).symm.trans (dotProduct_comm _ _)
  have e : (fun t : ℝ => work g Kinv (j + t • dj)) = fun t => g / 2 * (j ⬝ᵥ (Kinv *ᵥ j)) +
      t * (g * (dj ⬝ᵥ (Kinv *ᵥ j))) + t * t * (g / 2 * (dj ⬝ᵥ (Kinv *ᵥ dj))) := by
    funext t
    simp only [work, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hs]
    ring
  have hd := (((hasDerivAt_id' m).mul_const (g * (dj ⬝ᵥ (Kinv *ᵥ j)))).const_add
    (g / 2 * (j ⬝ᵥ (Kinv *ᵥ j)))).add
    (((hasDerivAt_id' m).mul (hasDerivAt_id' m)).mul_const (g / 2 * (dj ⬝ᵥ (Kinv *ᵥ dj))))
  rw [e]
  refine hd.congr_deriv ?_
  simp only [fieldOfSource, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  ring

omit [DecidableEq X] in
/-- **The derivative of the form in the field**: along `φ + t dφ` the derivative of `Γ` at `t = m` is
`(1/g) dφ·K(φ + m dφ)`. -/
theorem hasDerivAt_action_line (hK : Kᵀ = K) (g : ℝ) (φ dφ : X → ℝ) (m : ℝ) :
    HasDerivAt (fun t : ℝ => action g K (φ + t • dφ)) (1 / g * (dφ ⬝ᵥ (K *ᵥ (φ + m • dφ)))) m := by
  have hs : φ ⬝ᵥ (K *ᵥ dφ) = dφ ⬝ᵥ (K *ᵥ φ) :=
    (dot_mulVec_of_symm hK φ dφ).symm.trans (dotProduct_comm _ _)
  have e : (fun t : ℝ => action g K (φ + t • dφ)) = fun t => 1 / (2 * g) * (φ ⬝ᵥ (K *ᵥ φ)) +
      t * (1 / g * (dφ ⬝ᵥ (K *ᵥ φ))) + t * t * (1 / (2 * g) * (dφ ⬝ᵥ (K *ᵥ dφ))) := by
    funext t
    simp only [action, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hs]
    ring
  have hd := (((hasDerivAt_id' m).mul_const (1 / g * (dφ ⬝ᵥ (K *ᵥ φ)))).const_add
    (1 / (2 * g) * (φ ⬝ᵥ (K *ᵥ φ)))).add
    (((hasDerivAt_id' m).mul (hasDerivAt_id' m)).mul_const (1 / (2 * g) * (dφ ⬝ᵥ (K *ᵥ dφ))))
  rw [e]
  refine hd.congr_deriv ?_
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

omit [DecidableEq X] in
/-- **The field equation is the stationary point**: `Γ[φ] - j·φ` has derivative zero at `t = 0` along
every line `φ + t dφ` exactly when `K φ = g j`. -/
theorem stationary_iff_field_equation (hK : Kᵀ = K) {g : ℝ} (hg : g ≠ 0) (φ j : X → ℝ) :
    (∀ dφ : X → ℝ, HasDerivAt (fun t : ℝ => action g K (φ + t • dφ) - j ⬝ᵥ (φ + t • dφ)) 0 0) ↔
      K *ᵥ φ = g • j := by
  have hd : ∀ dφ : X → ℝ, HasDerivAt (fun t : ℝ => action g K (φ + t • dφ) - j ⬝ᵥ (φ + t • dφ))
      (dφ ⬝ᵥ ((1 / g) • (K *ᵥ φ) - j)) 0 := by
    intro dφ
    have h1 := hasDerivAt_action_line hK g φ dφ 0
    have h2 : HasDerivAt (fun t : ℝ => j ⬝ᵥ (φ + t • dφ)) (j ⬝ᵥ dφ) 0 := by
      have e : (fun t : ℝ => j ⬝ᵥ (φ + t • dφ)) = fun t => j ⬝ᵥ φ + t * (j ⬝ᵥ dφ) := by
        funext t
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [e]
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const (j ⬝ᵥ dφ)).const_add (j ⬝ᵥ φ)).congr_deriv
        (one_mul _)
    refine (h1.sub h2).congr_deriv ?_
    rw [zero_smul, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm j dφ]
  constructor
  · intro h
    have hv : ∀ dφ : X → ℝ, dφ ⬝ᵥ ((1 / g) • (K *ᵥ φ) - j) = 0 := fun dφ => (hd dφ).unique (h dφ)
    have h0 : (1 / g) • (K *ᵥ φ) - j = 0 := dotProduct_self_eq_zero.1 (hv _)
    have h1 : (1 / g) • (K *ᵥ φ) = j := sub_eq_zero.1 h0
    rw [← h1, smul_smul, mul_one_div_cancel hg, one_smul]
  · intro h dφ
    have h0 : (1 / g) • (K *ᵥ φ) - j = 0 := by
      rw [h, smul_smul, one_div_mul_cancel hg, one_smul, sub_self]
    have h1 := hd dφ
    rwa [h0, dotProduct_zero] at h1

/-- **Two sources, in the variable of the sources**: `W[j₁ + j₂] - W[j₁] - W[j₂] = j₁·φ₂`. -/
theorem two_sources_work (hK : Kᵀ = K) (hKK : K * Kinv = 1) (g : ℝ) (j₁ j₂ : X → ℝ) :
    work g Kinv (j₁ + j₂) - work g Kinv j₁ - work g Kinv j₂ = j₁ ⬝ᵥ fieldOfSource g Kinv j₂ := by
  have hKi := inv_transpose hK hKK
  have hs : j₂ ⬝ᵥ (Kinv *ᵥ j₁) = j₁ ⬝ᵥ (Kinv *ᵥ j₂) :=
    (dot_mulVec_of_symm hKi j₂ j₁).symm.trans (dotProduct_comm _ _)
  simp only [work, fieldOfSource, Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_eq_mul, hs]
  ring

/-- **Two sources, in the variable of the fields**: with `φᵢ = g Kinv jᵢ`,
`Γ[φ₁ + φ₂] - Γ[φ₁] - Γ[φ₂] = j₁·φ₂`. -/
theorem two_sources_action (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0) (j₁ j₂ : X → ℝ) :
    action g K (fieldOfSource g Kinv j₁ + fieldOfSource g Kinv j₂) -
        action g K (fieldOfSource g Kinv j₁) - action g K (fieldOfSource g Kinv j₂) =
      j₁ ⬝ᵥ fieldOfSource g Kinv j₂ := by
  have hK1 : K *ᵥ fieldOfSource g Kinv j₁ = g • j₁ := by
    rw [fieldOfSource, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hKK, Matrix.one_mulVec]
  have hs : fieldOfSource g Kinv j₂ ⬝ᵥ (K *ᵥ fieldOfSource g Kinv j₁) =
      fieldOfSource g Kinv j₁ ⬝ᵥ (K *ᵥ fieldOfSource g Kinv j₂) :=
    (dot_mulVec_of_symm hK _ _).symm.trans (dotProduct_comm _ _)
  have key : fieldOfSource g Kinv j₁ ⬝ᵥ (K *ᵥ fieldOfSource g Kinv j₂) =
      g * (j₁ ⬝ᵥ fieldOfSource g Kinv j₂) := by
    rw [← dot_mulVec_of_symm hK, hK1, smul_dotProduct, smul_eq_mul]
  have h2g : 1 / (2 * g) * (2 * g) = 1 := one_div_mul_cancel (mul_ne_zero two_ne_zero hg)
  simp only [action, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hs, key]
  linear_combination (j₁ ⬝ᵥ fieldOfSource g Kinv j₂) * h2g

/-- Completing the square with the opposite sign:
`φ·j + W[j] = -Γ[φ] + (g/2) (j + Kφ/g)·Kinv (j + Kφ/g)`. -/
theorem completing_square_neg (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0) (φ j : X → ℝ) :
    φ ⬝ᵥ j + work g Kinv j =
      -action g K φ + g / 2 * ((j + (1 / g) • (K *ᵥ φ)) ⬝ᵥ (Kinv *ᵥ (j + (1 / g) • (K *ᵥ φ)))) := by
  have h := completing_square hK hKK hg (-φ) j
  have ha : action g K (-φ) = action g K φ := by
    simp only [action, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [ha, Matrix.mulVec_neg, smul_neg, sub_neg_eq_add, neg_dotProduct] at h
  linarith

/-- The square with the opposite sign vanishes at `j = -Kφ/g`. -/
theorem transform_neg_eq (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : g ≠ 0) (φ : X → ℝ) :
    φ ⬝ᵥ (-(1 / g) • (K *ᵥ φ)) + work g Kinv (-(1 / g) • (K *ᵥ φ)) = -action g K φ := by
  rw [completing_square_neg hK hKK hg, neg_smul, neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero,
    mul_zero, add_zero]

/-- **The negative sign**: for `g > 0` and a positive `Kinv`, `-Γ[φ]` is the least value of
`φ·j + W[j]` over the sources, attained at `j = -Kφ/g`: for a work of the opposite sign the transform is
an infimum. -/
theorem transform_neg (hK : Kᵀ = K) (hKK : K * Kinv = 1) {g : ℝ} (hg : 0 < g)
    (hpos : ∀ x, 0 ≤ x ⬝ᵥ (Kinv *ᵥ x)) (φ : X → ℝ) :
    IsLeast (Set.range fun j => φ ⬝ᵥ j + work g Kinv j) (-action g K φ) := by
  refine ⟨⟨-(1 / g) • (K *ᵥ φ), transform_neg_eq hK hKK hg.ne' φ⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    show -action g K φ ≤ φ ⬝ᵥ j + work g Kinv j
    rw [completing_square_neg hK hKK hg.ne']
    have h1 := hpos (j + (1 / g) • (K *ᵥ φ))
    have h2 : 0 ≤ g / 2 * ((j + (1 / g) • (K *ᵥ φ)) ⬝ᵥ (Kinv *ᵥ (j + (1 / g) • (K *ᵥ φ)))) :=
      mul_nonneg (by positivity) h1
    linarith

end General

/-! ## A polynomial relation in a ring -/

/-- In a ring, from `A² = 3 - 2A + 2J` and `AJ = 5J`: `(5 - A)(1 - A)(-3 - A) = 0`. -/
theorem cubic_of_relations {R : Type*} [Ring R] (A J : R)
    (hA2 : A * A = (3 : ℤ) • (1 : R) - (2 : ℤ) • A + (2 : ℤ) • J) (hAJ : A * J = (5 : ℤ) • J) :
    ((5 : ℤ) • (1 : R) - A) * ((5 : ℤ) • (1 : R) - A - (4 : ℤ) • (1 : R)) *
      ((5 : ℤ) • (1 : R) - A - (8 : ℤ) • (1 : R)) = 0 := by
  have e1 : ((5 : ℤ) • (1 : R) - A) * ((5 : ℤ) • (1 : R) - A - (4 : ℤ) • (1 : R)) *
      ((5 : ℤ) • (1 : R) - A - (8 : ℤ) • (1 : R)) =
        (-15 : ℤ) • (1 : R) + (13 : ℤ) • A + (3 : ℤ) • (A * A) - A * (A * A) := by
    noncomm_ring
  have e2 : A * ((3 : ℤ) • (1 : R) - (2 : ℤ) • A + (2 : ℤ) • J) =
      (3 : ℤ) • A - (2 : ℤ) • (A * A) + (2 : ℤ) • (A * J) := by
    noncomm_ring
  rw [e1, hA2, e2, hA2, hAJ]
  abel

/-! ## The sixteen joint outcomes -/

open Problem.Graph (Vtx G step g_inj adj_iff_step)

/-- The Laplacian of the graph of the sixteen joint outcomes, `L = 5 - A`, over the reals. -/
noncomputable def lap : Matrix Vtx Vtx ℝ := RestEnergy.laplacian.map (Rat.cast : ℚ → ℝ)

/-- The matrix of ones on the sixteen joint outcomes. -/
noncomputable def onesMatrix : Matrix Vtx Vtx ℝ := Matrix.of fun _ _ => 1

/-- `L = 5 - A`. -/
theorem lap_eq : lap = (5 : ℤ) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ := by
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, zsmul_eq_mul]
  simp only [lap, Matrix.map_apply, RestEnergy.laplacian, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- `L` is symmetric. -/
theorem lap_transpose : lapᵀ = lap := by
  have h := Source.shifted_transpose 0
  rw [zero_smul, sub_zero] at h
  rw [lap, ← Matrix.transpose_map, h]

/-- The five steps from a point lead to five different points. -/
theorem step_injective (x : Vtx) : Function.Injective (step x) := by
  intro a b hab
  have h := congrArg Subtype.val hab
  simp only [step] at h
  exact g_inj a b (symmDiff_right_injective _ h)

/-- The step along a line, made twice, returns to the point. -/
theorem step_step (x : Vtx) (t : Fin 5) : step (step x t) t = x :=
  Subtype.ext (by simp only [step, symmDiff_symmDiff_cancel_right])

/-- The step along a line is a bijection of the sixteen joint outcomes. -/
theorem sum_step (t : Fin 5) (f : Vtx → ℝ) : ∑ x, f (step x t) = ∑ x, f x :=
  Fintype.sum_bijective (fun x => step x t) (Function.Involutive.bijective fun x => step_step x t) _ _
    fun _ => rfl

/-- `A` sums over the five neighbours. -/
theorem adj_mulVec (v : Vtx → ℝ) (x : Vtx) : (G.adjMatrix ℝ *ᵥ v) x = ∑ t : Fin 5, v (step x t) := by
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  rw [show G.neighborFinset x = Finset.univ.image (step x) by
      ext T
      simp [SimpleGraph.mem_neighborFinset, adj_iff_step],
    Finset.sum_image (fun a _ b _ h => step_injective x h)]

/-- `L φ (x) = 5 φ(x) - Σ_t φ(step x t)`. -/
theorem lap_mulVec (φ : Vtx → ℝ) (x : Vtx) : (lap *ᵥ φ) x = 5 * φ x - ∑ t : Fin 5, φ (step x t) := by
  rw [lap_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    adj_mulVec, zsmul_eq_mul, Int.cast_ofNat]

/-- `L v = 5 v - A v`. -/
theorem lap_mulVec_eq (v : Vtx → ℝ) : lap *ᵥ v = (5 : ℝ) • v - G.adjMatrix ℝ *ᵥ v := by
  funext x
  rw [lap_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adj_mulVec]

/-- **The form of the Laplacian**: `φ·L φ = (1/2) Σ_x Σ_t (φ(x) - φ(step x t))²`. -/
theorem dot_lap (φ : Vtx → ℝ) :
    φ ⬝ᵥ (lap *ᵥ φ) = 1 / 2 * ∑ x, ∑ t : Fin 5, (φ x - φ (step x t)) ^ 2 := by
  have hsq : ∑ x, ∑ t : Fin 5, φ (step x t) ^ 2 = 5 * ∑ x, φ x ^ 2 := by
    rw [Finset.sum_comm]
    have h : ∀ t : Fin 5, ∑ x, φ (step x t) ^ 2 = ∑ x, φ x ^ 2 := fun t =>
      sum_step t (fun y => φ y ^ 2)
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hdot : φ ⬝ᵥ (lap *ᵥ φ) = 5 * ∑ x, φ x ^ 2 - ∑ x, φ x * ∑ t : Fin 5, φ (step x t) := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lap_mulVec]
    ring
  have hexp : ∑ x, ∑ t : Fin 5, (φ x - φ (step x t)) ^ 2 =
      10 * ∑ x, φ x ^ 2 - 2 * ∑ x, φ x * ∑ t : Fin 5, φ (step x t) := by
    have e : ∀ x, ∑ t : Fin 5, (φ x - φ (step x t)) ^ 2 =
        5 * φ x ^ 2 - 2 * (φ x * ∑ t : Fin 5, φ (step x t)) + ∑ t : Fin 5, φ (step x t) ^ 2 := by
      intro x
      simp only [Fin.sum_univ_five]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hdot, hexp]
  ring

/-- `A² = 3 - 2A + 2J` over the reals, entrywise. -/
theorem adjMatrix_real (S T : Vtx) : G.adjMatrix ℝ S T = ((G.adjMatrix ℤ S T : ℤ) : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

theorem adj_sq_real (S U : Vtx) :
    ∑ T, G.adjMatrix ℝ S T * G.adjMatrix ℝ T U =
      3 * (if S = U then 1 else 0) - 2 * G.adjMatrix ℝ S U + 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (RestEnergy.adj_sq_int S U)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ← adjMatrix_real] at h
  exact h

/-- `A² = 3 - 2A + 2J`. -/
theorem adj_mul_adj : G.adjMatrix ℝ * G.adjMatrix ℝ =
    (3 : ℤ) • (1 : Matrix Vtx Vtx ℝ) - (2 : ℤ) • G.adjMatrix ℝ + (2 : ℤ) • onesMatrix := by
  ext S U
  rw [Matrix.mul_apply, adj_sq_real, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [onesMatrix, Matrix.of_apply, zsmul_eq_mul, Int.cast_ofNat]
  ring

/-- `A J = 5 J`: five lines at every point. -/
theorem adj_mul_ones : G.adjMatrix ℝ * onesMatrix = (5 : ℤ) • onesMatrix := by
  ext S U
  have h := adj_mulVec (fun _ => (1 : ℝ)) S
  have hl : (G.adjMatrix ℝ *ᵥ fun _ => (1 : ℝ)) S = ∑ T, G.adjMatrix ℝ S T := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [hl] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_one] at h
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [onesMatrix, Matrix.of_apply, mul_one, zsmul_eq_mul, Int.cast_ofNat]
  exact h

/-- **The spectrum of the Laplacian**: `L (L - 4)(L - 8) = 0`. -/
theorem lap_cubic : lap * (lap - 4) * (lap - 8) = 0 := by
  have h4 : (4 : Matrix Vtx Vtx ℝ) = (4 : ℤ) • (1 : Matrix Vtx Vtx ℝ) := by
    rw [zsmul_one, Int.cast_ofNat]
  have h8 : (8 : Matrix Vtx Vtx ℝ) = (8 : ℤ) • (1 : Matrix Vtx Vtx ℝ) := by
    rw [zsmul_one, Int.cast_ofNat]
  rw [lap_eq, h4, h8]
  exact cubic_of_relations _ _ adj_mul_adj adj_mul_ones

/-- `v·v ≥ 0`. -/
theorem self_dot_nonneg (v : Vtx → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- **The lower bound**: `-s φ·φ ≤ φ·(L - s) φ` (for every `s`). -/
theorem shifted_lower (s : ℝ) (φ : Vtx → ℝ) : -s * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ ((lap - s • 1) *ᵥ φ) := by
  have h := dot_lap φ
  have hnn : 0 ≤ ∑ x, ∑ t : Fin 5, (φ x - φ (step x t)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun t _ => sq_nonneg _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, h]
  linarith

/-- `L - s` is positive for `s ≤ 0`. -/
theorem shifted_pos {s : ℝ} (hs : s ≤ 0) (φ : Vtx → ℝ) : 0 ≤ φ ⬝ᵥ ((lap - s • 1) *ᵥ φ) := by
  have h := shifted_lower s φ
  have h0 := mul_nonneg (neg_nonneg.2 hs) (self_dot_nonneg φ)
  linarith

/-- `L - s` is symmetric. -/
theorem shifted_symm (s : ℝ) : (lap - s • 1)ᵀ = lap - s • 1 := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, lap_transpose]

/-- For `s < 0`, `L - s` has no kernel: its determinant is not zero. -/
theorem shifted_det_ne_zero {s : ℝ} (hs : s < 0) : (lap - s • 1).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h := shifted_lower s v
  rw [hv, dotProduct_zero] at h
  have h0 := self_dot_nonneg v
  have hvv : v ⬝ᵥ v = 0 := by
    by_contra hne
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne h0 (Ne.symm hne)
    have := mul_pos (neg_pos.2 hs) hpos
    linarith
  exact hv0 (dotProduct_self_eq_zero.1 hvv)

/-- **The inverse**, on the right. -/
theorem shifted_mul_inv {s : ℝ} (hs : s < 0) : (lap - s • 1) * (lap - s • 1)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (shifted_det_ne_zero hs))

/-- **The inverse**, on the left. -/
theorem shifted_inv_mul {s : ℝ} (hs : s < 0) : (lap - s • 1)⁻¹ * (lap - s • 1) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (shifted_det_ne_zero hs))

/-- **The inverse is positive**: `x·(L - s)⁻¹ x ≥ 0` for `s < 0`. -/
theorem shifted_inv_pos {s : ℝ} (hs : s < 0) (x : Vtx → ℝ) : 0 ≤ x ⬝ᵥ ((lap - s • 1)⁻¹ *ᵥ x) := by
  have hx : (lap - s • 1) *ᵥ ((lap - s • 1)⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, shifted_mul_inv hs, Matrix.one_mulVec]
  have h := shifted_lower s ((lap - s • 1)⁻¹ *ᵥ x)
  have h0 := mul_nonneg (neg_nonneg.2 hs.le) (self_dot_nonneg ((lap - s • 1)⁻¹ *ᵥ x))
  have e : x ⬝ᵥ ((lap - s • 1)⁻¹ *ᵥ x) =
      ((lap - s • 1)⁻¹ *ᵥ x) ⬝ᵥ ((lap - s • 1) *ᵥ ((lap - s • 1)⁻¹ *ᵥ x)) := by
    rw [hx, dotProduct_comm]
  rw [e]
  linarith

/-- **The Laplacian of the sixteen joint outcomes**: its form is half the sum of the squared differences
along the lines, `L (L - 4)(L - 8) = 0`, and for `s < 0` the kernel `L - s` is bounded below by `-s`, has an
inverse on both sides, and the inverse is positive. -/
theorem laplacian_sixteen :
    (∀ φ : Vtx → ℝ, φ ⬝ᵥ (lap *ᵥ φ) = 1 / 2 * ∑ x, ∑ t : Fin 5, (φ x - φ (step x t)) ^ 2) ∧
    lap * (lap - 4) * (lap - 8) = 0 ∧
    ∀ s : ℝ, s < 0 →
      (∀ φ : Vtx → ℝ, -s * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ ((lap - s • 1) *ᵥ φ)) ∧
      (lap - s • 1) * (lap - s • 1)⁻¹ = 1 ∧ (lap - s • 1)⁻¹ * (lap - s • 1) = 1 ∧
      ∀ x : Vtx → ℝ, 0 ≤ x ⬝ᵥ ((lap - s • 1)⁻¹ *ᵥ x) :=
  ⟨dot_lap, lap_cubic, fun _ hs =>
    ⟨shifted_lower _, shifted_mul_inv hs, shifted_inv_mul hs, shifted_inv_pos hs⟩⟩

/-- **The hypotheses of the general statements hold on the sixteen joint outcomes** for every `s < 0`:
`L - s` is symmetric, `(L - s)⁻¹` is its inverse on both sides, and both are positive. -/
theorem sixteen_hypotheses {s : ℝ} (hs : s < 0) :
    (lap - s • 1)ᵀ = lap - s • 1 ∧ (lap - s • 1) * (lap - s • 1)⁻¹ = 1 ∧
      (lap - s • 1)⁻¹ * (lap - s • 1) = 1 ∧ (∀ x, 0 ≤ x ⬝ᵥ ((lap - s • 1)⁻¹ *ᵥ x)) ∧
      ∀ x, 0 ≤ x ⬝ᵥ ((lap - s • 1) *ᵥ x) :=
  ⟨shifted_symm s, shifted_mul_inv hs, shifted_inv_mul hs, shifted_inv_pos hs, shifted_pos hs.le⟩

/-- **The transform on the sixteen joint outcomes**, `K = L - s`, `s < 0`, `g > 0`. -/
theorem transform_sixteen {s : ℝ} (hs : s < 0) {g : ℝ} (hg : 0 < g) (φ : Vtx → ℝ) :
    IsGreatest (Set.range fun j => φ ⬝ᵥ j - work g (lap - s • 1)⁻¹ j) (action g (lap - s • 1) φ) :=
  transform (shifted_symm s) (shifted_mul_inv hs) hg (shifted_inv_pos hs) φ

/-- **The transform back on the sixteen joint outcomes**, `K = L - s`, `s < 0`, `g > 0`. -/
theorem transform_back_sixteen {s : ℝ} (hs : s < 0) {g : ℝ} (hg : 0 < g) (j : Vtx → ℝ) :
    IsGreatest (Set.range fun φ => j ⬝ᵥ φ - action g (lap - s • 1) φ) (work g (lap - s • 1)⁻¹ j) :=
  transform_back (shifted_symm s) (shifted_mul_inv hs) hg (fun x => shifted_pos hs.le x) j

/-- **The derivatives on the sixteen joint outcomes**, `K = L - s`, `s < 0`: the derivative of the work is
the field, the derivative of the form in the field is `(1/g) dφ·(L - s) φ`, and the field equation
`(L - s) φ = g j` is the stationary point of `Γ[φ] - j·φ`. -/
theorem derivatives_sixteen {s : ℝ} (hs : s < 0) (g : ℝ) :
    (∀ (j dj : Vtx → ℝ) (m : ℝ), HasDerivAt (fun t : ℝ => work g (lap - s • 1)⁻¹ (j + t • dj))
      (dj ⬝ᵥ fieldOfSource g (lap - s • 1)⁻¹ (j + m • dj)) m) ∧
    (∀ (φ dφ : Vtx → ℝ) (m : ℝ), HasDerivAt (fun t : ℝ => action g (lap - s • 1) (φ + t • dφ))
      (1 / g * (dφ ⬝ᵥ ((lap - s • 1) *ᵥ (φ + m • dφ)))) m) ∧
    (g ≠ 0 → ∀ φ j : Vtx → ℝ,
      (∀ dφ : Vtx → ℝ, HasDerivAt
        (fun t : ℝ => action g (lap - s • 1) (φ + t • dφ) - j ⬝ᵥ (φ + t • dφ)) 0 0) ↔
        (lap - s • 1) *ᵥ φ = g • j) :=
  ⟨fun j dj m => hasDerivAt_work_line (shifted_symm s) (shifted_mul_inv hs) g j dj m,
    fun φ dφ m => hasDerivAt_action_line (shifted_symm s) g φ dφ m,
    fun hg φ j => stationary_iff_field_equation (shifted_symm s) hg φ j⟩

/-! ## At `s = 0` -/

/-- `L φ` has sum zero for every `φ`. -/
theorem sum_lap_mulVec (φ : Vtx → ℝ) : ∑ x, (lap *ᵥ φ) x = 0 := by
  simp only [lap_mulVec, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => sum_step t φ, ← Finset.mul_sum]
  simp

/-- `A² c = 3 c - 2 A c + 2 (Σ c)`. -/
theorem adj_adj_mulVec (c : Vtx → ℝ) (x : Vtx) :
    (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ c)) x = 3 * c x - 2 * (G.adjMatrix ℝ *ᵥ c) x + 2 * ∑ y, c y := by
  have hJ : (onesMatrix *ᵥ c) x = ∑ y, c y := by
    simp [onesMatrix, Matrix.mulVec, dotProduct]
  rw [Matrix.mulVec_mulVec, adj_mul_adj]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  rw [hJ]

/-- **The field formula** on the sources of sum zero: `L ((12 - L) c) = 32 c`. -/
theorem lap_field_formula (c : Vtx → ℝ) (hc : ∑ x, c x = 0) :
    lap *ᵥ ((12 • 1 - lap) *ᵥ c) = (32 : ℝ) • c := by
  have e : (12 • (1 : Matrix Vtx Vtx ℝ) - lap) *ᵥ c = (7 : ℝ) • c + G.adjMatrix ℝ *ᵥ c := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, lap_mulVec_eq]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [e, lap_mulVec_eq]
  funext x
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, adj_adj_mulVec, hc]
  ring

/-- **The field at `s = 0`** of a source of sum zero: `φ = (g/32)(12 - L) j` has `L φ = g j` and sum zero. -/
theorem field_at_zero (g : ℝ) (j : Vtx → ℝ) (hj : ∑ x, j x = 0) :
    lap *ᵥ ((g / 32) • ((12 • 1 - lap) *ᵥ j)) = g • j ∧
      ∑ x, ((g / 32) • ((12 • 1 - lap) *ᵥ j)) x = 0 := by
  constructor
  · rw [Matrix.mulVec_smul, lap_field_formula j hj, smul_smul]
    congr 1
    ring
  · have hsum : ∑ x, ((12 • (1 : Matrix Vtx Vtx ℝ) - lap) *ᵥ j) x = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, sum_lap_mulVec, ← Finset.smul_sum,
        hj, smul_zero, sub_zero]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]

/-- **The field at `s = 0` is unique**: a field of sum zero with `L ψ = g j` is `(g/32)(12 - L) j`. -/
theorem field_at_zero_unique (g : ℝ) (j : Vtx → ℝ) (hj : ∑ x, j x = 0) (ψ : Vtx → ℝ)
    (hψ : lap *ᵥ ψ = g • j) (hψ0 : ∑ x, ψ x = 0) : ψ = (g / 32) • ((12 • 1 - lap) *ᵥ j) := by
  obtain ⟨h1, h2⟩ := field_at_zero g j hj
  have hw : lap *ᵥ (ψ - (g / 32) • ((12 • (1 : Matrix Vtx Vtx ℝ) - lap) *ᵥ j)) = 0 := by
    rw [Matrix.mulVec_sub, hψ, h1, sub_self]
  have hw0 : ∑ x, ((ψ - (g / 32) • ((12 • (1 : Matrix Vtx Vtx ℝ) - lap) *ᵥ j) : Vtx → ℝ) x) = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hψ0, h2, sub_self]
  have key := lap_field_formula _ hw0
  rw [Matrix.sub_mulVec, hw, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hw,
    smul_zero] at key
  have h32 : (32 : ℝ) ≠ 0 := by norm_num
  exact sub_eq_zero.1 ((smul_eq_zero.1 key.symm).resolve_left h32)

/-- **No field for a source of nonzero sum** at `s = 0`, for `g ≠ 0`. -/
theorem no_field_of_sum_ne_zero {g : ℝ} (hg : g ≠ 0) (j : Vtx → ℝ) (hj : ∑ x, j x ≠ 0) :
    ¬ ∃ φ : Vtx → ℝ, lap *ᵥ φ = g • j := by
  rintro ⟨φ, hφ⟩
  have h := sum_lap_mulVec φ
  rw [hφ] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
  exact hj ((mul_eq_zero.1 h).resolve_left hg)

/-- For `g = 0` the field `0` solves `L φ = g j` for every source: the condition `g ≠ 0` above is needed. -/
theorem field_of_zero_coupling (j : Vtx → ℝ) : lap *ᵥ (0 : Vtx → ℝ) = (0 : ℝ) • j := by
  rw [Matrix.mulVec_zero, zero_smul]

/-- **At `s = 0`**: `L φ` has sum zero; a source of sum zero has the field `(g/32)(12 - L) j` of sum zero,
and no other field of sum zero; for `g ≠ 0` a source of nonzero sum has no field. -/
theorem at_zero (g : ℝ) :
    (∀ φ : Vtx → ℝ, ∑ x, (lap *ᵥ φ) x = 0) ∧
    (∀ j : Vtx → ℝ, ∑ x, j x = 0 →
      lap *ᵥ ((g / 32) • ((12 • 1 - lap) *ᵥ j)) = g • j ∧
      ∑ x, ((g / 32) • ((12 • 1 - lap) *ᵥ j)) x = 0 ∧
      ∀ ψ : Vtx → ℝ, lap *ᵥ ψ = g • j → ∑ x, ψ x = 0 → ψ = (g / 32) • ((12 • 1 - lap) *ᵥ j)) ∧
    (g ≠ 0 → ∀ j : Vtx → ℝ, ∑ x, j x ≠ 0 → ¬ ∃ φ : Vtx → ℝ, lap *ᵥ φ = g • j) :=
  ⟨sum_lap_mulVec, fun j hj => ⟨(field_at_zero g j hj).1, (field_at_zero g j hj).2,
    fun ψ hψ hψ0 => field_at_zero_unique g j hj ψ hψ hψ0⟩,
    fun hg j hj => no_field_of_sum_ne_zero hg j hj⟩

/-! ## Two controls -/

/-- A symmetric kernel on two points that is its own inverse and is not positive: `diag(1, -1)`. -/
noncomputable def indefiniteKernel : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]

theorem indefiniteKernel_form (x : Fin 2 → ℝ) :
    x ⬝ᵥ (indefiniteKernel *ᵥ x) = x 0 * x 0 - x 1 * x 1 := by
  simp only [indefiniteKernel, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Control: a kernel that is not positive.** `diag(1, -1)` is symmetric and its own inverse, it is not
positive, and for `φ = 0`, `j = (0, 1)`, `g > 0` the value `φ·j - W[j] = g/2` exceeds `Γ[0] = 0`: the bound
of the transform fails, and `Γ[0]` is not the greatest value. -/
theorem control_not_positive {g : ℝ} (hg : 0 < g) :
    indefiniteKernelᵀ = indefiniteKernel ∧ indefiniteKernel * indefiniteKernel = 1 ∧
      ¬ (∀ x, 0 ≤ x ⬝ᵥ (indefiniteKernel *ᵥ x)) ∧
      action g indefiniteKernel 0 < (0 : Fin 2 → ℝ) ⬝ᵥ ![0, 1] - work g indefiniteKernel ![0, 1] ∧
      ¬ IsGreatest (Set.range fun j => (0 : Fin 2 → ℝ) ⬝ᵥ j - work g indefiniteKernel j)
        (action g indefiniteKernel 0) := by
  have hw : work g indefiniteKernel ![0, 1] = -(g / 2) := by
    rw [work, indefiniteKernel_form]
    simp
  have ha : action g indefiniteKernel 0 = 0 := by
    simp [action]
  have hlt : action g indefiniteKernel 0 <
      (0 : Fin 2 → ℝ) ⬝ᵥ ![0, 1] - work g indefiniteKernel ![0, 1] := by
    rw [hw, ha, zero_dotProduct]
    linarith
  refine ⟨?_, ?_, ?_, hlt, ?_⟩
  · simp only [indefiniteKernel, Matrix.diagonal_transpose]
  · rw [indefiniteKernel, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  · intro h
    have h1 := h ![0, 1]
    rw [indefiniteKernel_form] at h1
    norm_num at h1
  · rintro ⟨-, hub⟩
    have h1 : (0 : Fin 2 → ℝ) ⬝ᵥ ![0, 1] - work g indefiniteKernel ![0, 1] ≤
        action g indefiniteKernel 0 := hub ⟨![0, 1], rfl⟩
    linarith

/-- **Control: the coefficient of the form.** With `1/g` in the place of `1/(2g)` the identity of the
completed square fails: one point, `K = Kinv = 1`, `g = 1`, `φ = 1`, `j = 0`. -/
theorem control_coefficient :
    ∃ (g : ℝ) (K Kinv : Matrix (Fin 1) (Fin 1) ℝ) (φ j : Fin 1 → ℝ),
      Kᵀ = K ∧ K * Kinv = 1 ∧ Kinv * K = 1 ∧ g ≠ 0 ∧
      φ ⬝ᵥ j - work g Kinv j ≠
        1 / g * (φ ⬝ᵥ (K *ᵥ φ)) -
          g / 2 * ((j - (1 / g) • (K *ᵥ φ)) ⬝ᵥ (Kinv *ᵥ (j - (1 / g) • (K *ᵥ φ)))) := by
  refine ⟨1, 1, 1, fun _ => 1, 0, Matrix.transpose_one, Matrix.mul_one 1, Matrix.mul_one 1,
    one_ne_zero, ?_⟩
  norm_num [work, dotProduct, Matrix.one_mulVec, Fin.sum_univ_one]

/-! ## The field as the variable on the sixteen joint outcomes -/

/-- **The field as the variable.** On the sixteen joint outcomes, for `s < 0` and `g > 0`, with
`K = L - s` and `Kinv = (L - s)⁻¹`: the form in the field is the transform of the work and the work the
transform of the form, attained at the field of the source; the field equation `(L - s) φ = g j` is the
stationary point of `Γ[φ] - j·φ`; and the energy of two sources beyond what each has alone is `j₁·φ₂` in
either variable. -/
theorem field_variable {s : ℝ} (hs : s < 0) {g : ℝ} (hg : 0 < g) :
    (∀ φ : Vtx → ℝ, IsGreatest (Set.range fun j => φ ⬝ᵥ j - work g (lap - s • 1)⁻¹ j)
      (action g (lap - s • 1) φ)) ∧
    (∀ j : Vtx → ℝ, IsGreatest (Set.range fun φ => j ⬝ᵥ φ - action g (lap - s • 1) φ)
      (work g (lap - s • 1)⁻¹ j)) ∧
    (∀ φ j : Vtx → ℝ,
      (∀ dφ : Vtx → ℝ, HasDerivAt
        (fun t : ℝ => action g (lap - s • 1) (φ + t • dφ) - j ⬝ᵥ (φ + t • dφ)) 0 0) ↔
        (lap - s • 1) *ᵥ φ = g • j) ∧
    (∀ j₁ j₂ : Vtx → ℝ,
      work g (lap - s • 1)⁻¹ (j₁ + j₂) - work g (lap - s • 1)⁻¹ j₁ - work g (lap - s • 1)⁻¹ j₂ =
        j₁ ⬝ᵥ fieldOfSource g (lap - s • 1)⁻¹ j₂ ∧
      action g (lap - s • 1) (fieldOfSource g (lap - s • 1)⁻¹ j₁ + fieldOfSource g (lap - s • 1)⁻¹ j₂) -
          action g (lap - s • 1) (fieldOfSource g (lap - s • 1)⁻¹ j₁) -
          action g (lap - s • 1) (fieldOfSource g (lap - s • 1)⁻¹ j₂) =
        j₁ ⬝ᵥ fieldOfSource g (lap - s • 1)⁻¹ j₂) :=
  ⟨transform_sixteen hs hg, transform_back_sixteen hs hg,
    fun φ j => stationary_iff_field_equation (shifted_symm s) hg.ne' φ j,
    fun j₁ j₂ => ⟨two_sources_work (shifted_symm s) (shifted_mul_inv hs) g j₁ j₂,
      two_sources_action (shifted_symm s) (shifted_mul_inv hs) hg.ne' j₁ j₂⟩⟩

end ClosedDescription.FieldVariable
