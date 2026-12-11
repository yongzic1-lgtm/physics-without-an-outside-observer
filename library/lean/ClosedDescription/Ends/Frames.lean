import Mathlib
import Problem.Graph
import Problem.Charges
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Assumptions.ExchangeOfParts
import ClosedDescription.Ends.Markings

/-!
# The frames: what two systems of one kind can still differ by

Two systems of one kind can still differ by the frame to which their states refer: a phase `c` on a part
`P` of the six joint states of the pair that change sign when the two systems are exchanged, the marking
`q = 1 − P + c P`. What is read of a frame is the overlap of the two marginals on every unit joint vector
after the frame has acted on it (`frames`); it is `r(η) = |η|⁴/2 − |Q(η)|²/4` at `η = q ξ`. The level has
the four steps of every level of the line.

* **The domain (the first assumption).** Two unitary frames are one exactly when they give every state the
  same `|Q|` (`indistinguishable_iff`). The overall phase is a name (`phase_indistinguishable`); multiplying
  every frame by it is a rearrangement (`phase_isRearrangement`). The phase `−1` on a real part is not
  found: it is no marking (`unfound_indistinguishable`).
* **One marking, the smallest unit; the three conditions as distinctions.** The marking exists exactly
  when it differs from no marking (`marking_exists_iff`). Both systems carry it, every overlap restored,
  exactly when the marking used twice is indistinguishable from no marking (`bothCarry_iff`). This is the
  second assumption for the change of every frame by the marking used twice (`bothCarry`): its constraint
  holds exactly when the marking used twice is indistinguishable from no marking after every frame, after
  every unitary frame, and after none (`bothCarry_A2_iff`); beyond what makes the change a bijection no
  condition on the phase or the part is needed, since what is read is homogeneous of degree four.
* **The solution.** With the third condition (the two uses together still differ from no marking) the part
  is real and `c = ±i` (`frame_solution`, by `phase_of_marking`); on every proper part of the coordinates
  `c = ±i` satisfies the three conditions (`frame_solution_exists`).
* **What is a name.** On a real part the sign of `c` is a name (`sign_indistinguishable`), and so is the
  choice between the part and its complement (`marking_compl`, `compl_indistinguishable`). Two sets of
  coordinates are carried into each other by a renaming, followed if need be by the complement, exactly
  when they have one `d = min(|D|, 6 − |D|)` (`frame_rank_iff`); the four markings at a turn have
  `d = 0, 1, 2, 3` (`turnMarking_rank`). A frame is fixed by `d`.
* **What the level solves.** In the frame `d` every step carries the phase `c^d`; the stationary law
  `ψ = u c^d B ψ`, `ψ ≥ 0`, `ψ ≠ 0` has the one solution `u = c^{−d}/4`, one of four values
  (`frame_weight`, by `sector_weight` and `sector_values`).

Thing: two systems of one kind that differ by the frame to which their states refer.
Unknown: the phase of one marking; which markings are one frame.
Uses: `Kind`, `Kind.Indistinguishable` (the first module); `Kind.Changes`, `Kind.Changes.A2` (`TwoAssumptions`); `Kind.IsRearrangement` (`ExchangeOfParts`); `IsPairing`, `IsFrame`; of `Markings`: `readOverlap`, `readOverlap_eq`, `sqNorm`, `sqNorm_smul`, `sqNorm_pos`, `sqNorm_mulVec_unitary`, `quad`, `quad_eq_dot`, `quad_mulVec`, `quad_smul`, `marking`, `marking_mul`, `marking_one`, `marking_transpose`, `marking_unitary`, `marking_PD`, `PD_idem`, `probe`, `sqNorm_probe`, `probe_records`, `readOverlap_marking_sq`, `phase_of_marking`, `rankMod`, `liftLines`, `turnMarking`, `turnMarking_card`, `sector_weight`, `sector_values`; `Problem.Charges.PD`; `Problem.Graph.Flag`, `Problem.Graph.B`, `Problem.Graph.row_sums`; Mathlib (matrices, `Equiv.extendSubtype`, `Fintype.equivOfCardEq`).
Gives: `frames`; `indistinguishable_iff` (1); `phase_indistinguishable`, `phaseEquiv`, `phase_isRearrangement` (2); `unfound_indistinguishable` (3); `marking_exists_iff` (4); `bothCarry_iff`, `bothCarry`, `bothCarry_A2_iff` (5); `frame_solution`, `frame_solution_exists` (6); `sign_indistinguishable` (7); `marking_compl`, `compl_indistinguishable` (8); `frame_rank_iff`, `turnMarking_rank` (9); `frame_weight` (10).
-/

noncomputable section

namespace ClosedDescription.Frames

open Matrix
open ClosedDescription.Markings
open Problem.Charges (PD)

/-- What is read of a frame: the overlap of the two marginals of the pair, on every unit joint vector, after the
frame has acted on it. -/
def frames (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    Kind (Matrix (Fin 6) (Fin 6) ℂ) where
  Context := {ξ : Fin 6 → ℂ // sqNorm ξ = 1}
  prob ξ q := (readOverlap J γ (q *ᵥ ξ.1)).re

/-- The overlap of the two marginals on the joint vector with the coefficients `η`, as a real number:
`r(η) = |η|⁴/2 − |Q(η)|²/4`. -/
def overlapValue (η : Fin 6 → ℂ) : ℝ := sqNorm η ^ 2 / 2 - Complex.normSq (quad η) / 4

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ## The reading of a frame -/

theorem readOverlap_eq_value (hJ : IsPairing J) (hγ : IsFrame J γ) (η : Fin 6 → ℂ) :
    readOverlap J γ η = (overlapValue η : ℂ) := by
  unfold overlapValue
  exact readOverlap_eq hJ hγ η

theorem frames_prob_value (hJ : IsPairing J) (hγ : IsFrame J γ) (ξ : {ξ : Fin 6 → ℂ // sqNorm ξ = 1})
    (q : Matrix (Fin 6) (Fin 6) ℂ) : (frames J γ).prob ξ q = overlapValue (q *ᵥ ξ.1) := by
  unfold overlapValue
  show (readOverlap J γ (q *ᵥ ξ.1)).re = _
  rw [readOverlap_eq hJ hγ, Complex.ofReal_re]

/-- Two frames are indistinguishable exactly when they give every state the same reading. -/
theorem indistinguishable_iff_value (hJ : IsPairing J) (hγ : IsFrame J γ) (q q' : Matrix (Fin 6) (Fin 6) ℂ) :
    (frames J γ).Indistinguishable q q' ↔
      ∀ ξ : Fin 6 → ℂ, sqNorm ξ = 1 → overlapValue (q *ᵥ ξ) = overlapValue (q' *ᵥ ξ) := by
  constructor
  · intro h ξ hξ
    have h1 : (frames J γ).prob (⟨ξ, hξ⟩ : {ξ : Fin 6 → ℂ // sqNorm ξ = 1}) q =
        (frames J γ).prob (⟨ξ, hξ⟩ : {ξ : Fin 6 → ℂ // sqNorm ξ = 1}) q' := h _
    rwa [frames_prob_value hJ hγ, frames_prob_value hJ hγ] at h1
  · rintro h ⟨ξ, hξ⟩
    rw [frames_prob_value hJ hγ, frames_prob_value hJ hγ]
    exact h ξ hξ

/-- A frame is indistinguishable from no frame exactly when it keeps the overlap read on every state. -/
theorem indistinguishable_one_iff (hJ : IsPairing J) (hγ : IsFrame J γ) (m : Matrix (Fin 6) (Fin 6) ℂ) :
    (frames J γ).Indistinguishable m 1 ↔
      ∀ ξ, sqNorm ξ = 1 → readOverlap J γ (m *ᵥ ξ) = readOverlap J γ ξ := by
  rw [indistinguishable_iff_value hJ hγ]
  refine forall_congr' fun ξ => imp_congr_right fun _ => ?_
  rw [Matrix.one_mulVec, readOverlap_eq_value hJ hγ, readOverlap_eq_value hJ hγ, Complex.ofReal_inj]

theorem sqNorm_smul_complex (μ : ℂ) (η : Fin 6 → ℂ) : sqNorm (μ • η) = Complex.normSq μ * sqNorm η := by
  unfold sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

/-- **What is read is homogeneous of degree four**: `r(μ η) = |μ|⁴ r(η)`. -/
theorem overlapValue_smul (μ : ℂ) (η : Fin 6 → ℂ) :
    overlapValue (μ • η) = Complex.normSq μ ^ 2 * overlapValue η := by
  unfold overlapValue
  rw [sqNorm_smul_complex, quad_smul, Complex.normSq_mul, map_pow]
  ring

theorem normSq_eq_one {μ : ℂ} (hμ : ‖μ‖ = 1) : Complex.normSq μ = 1 := by
  rw [Complex.normSq_eq_norm_sq, hμ, one_pow]

theorem ne_zero_of_norm_eq_one {μ : ℂ} (hμ : ‖μ‖ = 1) : μ ≠ 0 := by
  rintro rfl
  rw [norm_zero] at hμ
  exact zero_ne_one hμ

/-! ## A. The domain of the frames -/

/-- **(1) What is read of a frame is `|Q|` after it.** Two unitary frames are indistinguishable exactly when
they give every state the same `|Q|`. -/
theorem indistinguishable_iff (hJ : IsPairing J) (hγ : IsFrame J γ) {q q' : Matrix (Fin 6) (Fin 6) ℂ}
    (hq : qᴴ * q = 1) (hq' : q'ᴴ * q' = 1) :
    (frames J γ).Indistinguishable q q' ↔
      ∀ ξ, sqNorm ξ = 1 → Complex.normSq (quad (q *ᵥ ξ)) = Complex.normSq (quad (q' *ᵥ ξ)) := by
  rw [indistinguishable_iff_value hJ hγ]
  refine forall_congr' fun ξ => imp_congr_right fun _ => ?_
  unfold overlapValue
  rw [sqNorm_mulVec_unitary hq, sqNorm_mulVec_unitary hq']
  constructor
  · intro h
    linarith
  · intro h
    rw [h]

/-- **(2) The overall phase is a name**: for `|μ| = 1` every frame `q` is indistinguishable from `μ q`. -/
theorem phase_indistinguishable (hJ : IsPairing J) (hγ : IsFrame J γ) {μ : ℂ} (hμ : ‖μ‖ = 1)
    (q : Matrix (Fin 6) (Fin 6) ℂ) : (frames J γ).Indistinguishable (μ • q) q := by
  rw [indistinguishable_iff_value hJ hγ]
  intro ξ _
  rw [Matrix.smul_mulVec, overlapValue_smul, normSq_eq_one hμ, one_pow, one_mul]

/-- The overall phase `μ ≠ 0` as a bijection of the frames: `q ↦ μ q`. -/
def phaseEquiv {μ : ℂ} (hμ : μ ≠ 0) : Matrix (Fin 6) (Fin 6) ℂ ≃ Matrix (Fin 6) (Fin 6) ℂ where
  toFun q := μ • q
  invFun q := μ⁻¹ • q
  left_inv q := by
    show μ⁻¹ • μ • q = q
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv q := by
    show μ • μ⁻¹ • q = q
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- **(2) The overall phase is a rearrangement**: the map `q ↦ μ q`, `|μ| = 1`, is a rearrangement of the
frames. -/
theorem phase_isRearrangement (hJ : IsPairing J) (hγ : IsFrame J γ) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    (frames J γ).IsRearrangement (phaseEquiv (ne_zero_of_norm_eq_one hμ)) ∧
      ∀ q, phaseEquiv (ne_zero_of_norm_eq_one hμ) q = μ • q :=
  ⟨fun q => phase_indistinguishable hJ hγ hμ q, fun _ => rfl⟩

/-- A real projector is symmetric. -/
theorem transpose_of_real {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) (hPr : P.map star = P) : Pᵀ = P := by
  ext i j
  have h1 := congrFun (congrFun hPh i) j
  have h2 := congrFun (congrFun hPr j) i
  rw [Matrix.conjTranspose_apply] at h1
  rw [Matrix.map_apply] at h2
  rw [Matrix.transpose_apply]
  exact h2.symm.trans h1

/-- On a symmetric projector, `Q(q(c) ξ) = ξᵀ q(c²) ξ`. -/
theorem quad_marking_of_symm {P : Matrix (Fin 6) (Fin 6) ℂ} (hPT : Pᵀ = P) (hPP : P * P = P) (c : ℂ)
    (ξ : Fin 6 → ℂ) : quad (marking P c *ᵥ ξ) = ξ ⬝ᵥ (marking P (c * c) *ᵥ ξ) := by
  rw [quad_mulVec, marking_transpose, hPT, marking_mul hPP]

/-- **(3) A marking that is not found is a name**: the phase `−1` on a real part is indistinguishable
from no marking. -/
theorem unfound_indistinguishable (hJ : IsPairing J) (hγ : IsFrame J γ) {P : Matrix (Fin 6) (Fin 6) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPr : P.map star = P) :
    (frames J γ).Indistinguishable (marking P (-1)) 1 := by
  rw [indistinguishable_iff_value hJ hγ]
  intro ξ _
  have hu : (marking P (-1))ᴴ * marking P (-1) = 1 := (marking_unitary hPh hPP (by simp)).1
  unfold overlapValue
  rw [sqNorm_mulVec_unitary hu, quad_marking_of_symm (transpose_of_real hPh hPr) hPP,
    show (-1 : ℂ) * -1 = 1 by norm_num, marking_one, Matrix.one_mulVec, ← quad_eq_dot]

/-! ## B. One marking: the three conditions as distinctions -/

/-- **(4) The marking exists**: some state reads a different overlap after one use exactly when the marking
is not indistinguishable from no marking. -/
theorem marking_exists_iff (hJ : IsPairing J) (hγ : IsFrame J γ) (P : Matrix (Fin 6) (Fin 6) ℂ) (c : ℂ) :
    (∃ ξ, sqNorm ξ = 1 ∧ readOverlap J γ (marking P c *ᵥ ξ) ≠ readOverlap J γ ξ) ↔
      ¬ (frames J γ).Indistinguishable (marking P c) 1 := by
  rw [indistinguishable_one_iff hJ hγ]
  constructor
  · rintro ⟨ξ, hξ, hne⟩ h
    exact hne (h ξ hξ)
  · intro h
    by_contra hcon
    apply h
    intro ξ hξ
    by_contra hne
    exact hcon ⟨ξ, hξ, hne⟩

/-- **(5) Both systems carry the marking**: two uses restore every overlap exactly when the marking used twice
is indistinguishable from no marking. -/
theorem bothCarry_iff (hJ : IsPairing J) (hγ : IsFrame J γ) (P : Matrix (Fin 6) (Fin 6) ℂ) (c : ℂ) :
    (∀ ξ, sqNorm ξ = 1 → readOverlap J γ ((marking P c * marking P c) *ᵥ ξ) = readOverlap J γ ξ) ↔
      (frames J γ).Indistinguishable (marking P c * marking P c) 1 :=
  (indistinguishable_one_iff hJ hγ _).symm

/-- A frame indistinguishable from no frame keeps the reading of every vector, not only of the states. -/
theorem overlapValue_of_indistinguishable_one (hJ : IsPairing J) (hγ : IsFrame J γ)
    {m : Matrix (Fin 6) (Fin 6) ℂ} (h : (frames J γ).Indistinguishable m 1) (η : Fin 6 → ℂ) :
    overlapValue (m *ᵥ η) = overlapValue η := by
  rw [indistinguishable_iff_value hJ hγ] at h
  by_cases h0 : η = 0
  · rw [h0, Matrix.mulVec_zero]
  have hs : 0 < sqNorm η := sqNorm_pos h0
  obtain ⟨t, htpos, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = sqNorm η :=
    ⟨Real.sqrt (sqNorm η), Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩
  obtain ⟨ζ, hζ, he⟩ : ∃ ζ : Fin 6 → ℂ, sqNorm ζ = 1 ∧ η = (t : ℂ) • ζ := by
    refine ⟨((t⁻¹ : ℝ) : ℂ) • η, ?_, ?_⟩
    · rw [sqNorm_smul, inv_pow, ht2, inv_mul_cancel₀ hs.ne']
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ htpos.ne', Complex.ofReal_one, one_smul]
  have h1 := h ζ hζ
  rw [Matrix.one_mulVec] at h1
  calc overlapValue (m *ᵥ η)
      = overlapValue ((t : ℂ) • (m *ᵥ ζ)) := by rw [← Matrix.mulVec_smul, ← he]
    _ = Complex.normSq (t : ℂ) ^ 2 * overlapValue (m *ᵥ ζ) := overlapValue_smul _ _
    _ = Complex.normSq (t : ℂ) ^ 2 * overlapValue ζ := by rw [h1]
    _ = overlapValue ((t : ℂ) • ζ) := (overlapValue_smul _ _).symm
    _ = overlapValue η := by rw [← he]

/-- `m` is indistinguishable from no frame after every frame exactly when it is so after no frame. -/
theorem indistinguishable_mul_iff (hJ : IsPairing J) (hγ : IsFrame J γ) (m : Matrix (Fin 6) (Fin 6) ℂ) :
    (∀ q, (frames J γ).Indistinguishable (m * q) q) ↔ (frames J γ).Indistinguishable m 1 := by
  constructor
  · intro h
    have h1 := h 1
    rwa [Matrix.mul_one] at h1
  · intro h q
    rw [indistinguishable_iff_value hJ hγ]
    intro ξ _
    rw [← Matrix.mulVec_mulVec]
    exact overlapValue_of_indistinguishable_one hJ hγ h (q *ᵥ ξ)

/-- The same after every unitary frame. -/
theorem indistinguishable_mul_unitary_iff (hJ : IsPairing J) (hγ : IsFrame J γ)
    (m : Matrix (Fin 6) (Fin 6) ℂ) :
    (∀ q : Matrix (Fin 6) (Fin 6) ℂ, qᴴ * q = 1 → (frames J γ).Indistinguishable (m * q) q) ↔
      (frames J γ).Indistinguishable m 1 := by
  constructor
  · intro h
    have h1 := h 1 (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    rwa [Matrix.mul_one] at h1
  · intro h q _
    exact (indistinguishable_mul_iff hJ hγ m).2 h q

/-- Left multiplication by an invertible matrix, as a bijection of the frames. -/
def leftMul (m m' : Matrix (Fin 6) (Fin 6) ℂ) (h : m' * m = 1) (h' : m * m' = 1) :
    Matrix (Fin 6) (Fin 6) ℂ ≃ Matrix (Fin 6) (Fin 6) ℂ where
  toFun q := m * q
  invFun q := m' * q
  left_inv q := by
    show m' * (m * q) = q
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  right_inv q := by
    show m * (m' * q) = q
    rw [← Matrix.mul_assoc, h', Matrix.one_mul]

/-- A marking with `c ≠ 0` of an idempotent `P` is inverted by the marking with `c⁻¹`. -/
theorem marking_inv_mul {P : Matrix (Fin 6) (Fin 6) ℂ} (hPP : P * P = P) {c : ℂ} (hc : c ≠ 0) :
    marking P c⁻¹ * marking P c = 1 ∧ marking P c * marking P c⁻¹ = 1 := by
  rw [marking_mul hPP, marking_mul hPP, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, marking_one]
  exact ⟨rfl, rfl⟩

theorem marking_sq_inv {P : Matrix (Fin 6) (Fin 6) ℂ} (hPP : P * P = P) {c : ℂ} (hc : c ≠ 0) :
    (marking P c⁻¹ * marking P c⁻¹) * (marking P c * marking P c) = 1 ∧
      (marking P c * marking P c) * (marking P c⁻¹ * marking P c⁻¹) = 1 := by
  obtain ⟨h1, h2⟩ := marking_inv_mul hPP hc
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (marking P c⁻¹) (marking P c), h1, Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (marking P c) (marking P c⁻¹), h2, Matrix.one_mul, h2]

/-- **(5) The change 'both systems carry the marking'**: every frame `q` changed to `q(c) q(c) q`, the
contexts left as they are (`P² = P`, `c ≠ 0`, so that the change is a bijection). -/
def bothCarry (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hPP : P * P = P) {c : ℂ} (hc : c ≠ 0) : (frames J γ).Changes Unit where
  onThings _ := leftMul (marking P c * marking P c) (marking P c⁻¹ * marking P c⁻¹)
    (marking_sq_inv hPP hc).1 (marking_sq_inv hPP hc).2
  onContexts _ := Equiv.refl _

/-- **(5) The second assumption for 'both systems carry the marking'.** The change `q ↦ q(c)² q` satisfies
the constraint exactly when `q(c)²` is indistinguishable from no frame after every frame; the same holds
after every unitary frame, and after no frame at all: the constraint is the restoration of every overlap
(`bothCarry_iff`). Beyond `P² = P` and `c ≠ 0`, which make the change a bijection, no condition on `|c|`,
on `P` or on the frames is needed. -/
theorem bothCarry_A2_iff (hJ : IsPairing J) (hγ : IsFrame J γ) {P : Matrix (Fin 6) (Fin 6) ℂ}
    (hPP : P * P = P) {c : ℂ} (hc : c ≠ 0) :
    ((bothCarry J γ hPP hc).A2 ↔
        ∀ q, (frames J γ).Indistinguishable (marking P c * marking P c * q) q) ∧
      ((bothCarry J γ hPP hc).A2 ↔
        ∀ q : Matrix (Fin 6) (Fin 6) ℂ, qᴴ * q = 1 →
          (frames J γ).Indistinguishable (marking P c * marking P c * q) q) ∧
      ((bothCarry J γ hPP hc).A2 ↔ (frames J γ).Indistinguishable (marking P c * marking P c) 1) := by
  have h0 : (bothCarry J γ hPP hc).A2 ↔
      ∀ q, (frames J γ).Indistinguishable (marking P c * marking P c * q) q :=
    ⟨fun h q ξ => h () ξ q, fun h _ ξ q => h q ξ⟩
  exact ⟨h0, h0.trans ((indistinguishable_mul_iff hJ hγ _).trans
    (indistinguishable_mul_unitary_iff hJ hγ _).symm), h0.trans (indistinguishable_mul_iff hJ hγ _)⟩

/-- **(6) The solution.** A marking of a proper part that is found, that both systems carrying it restore,
and whose two uses still differ from no marking, lies on a real part and has `c = ±i`. -/
theorem frame_solution (hJ : IsPairing J) (hγ : IsFrame J γ) {P : Matrix (Fin 6) (Fin 6) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {c : ℂ} (hc : ‖c‖ = 1)
    (hfound : ¬ (frames J γ).Indistinguishable (marking P c) 1)
    (hboth : (frames J γ).Indistinguishable (marking P c * marking P c) 1)
    (hjoint : ∀ μ : ℂ, marking P c * marking P c ≠ μ • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    P.map star = P ∧ c ^ 2 = -1 ∧ (c = Complex.I ∨ c = -Complex.I) :=
  phase_of_marking hJ hγ hPh hPP hP0 hP1 c hc ((marking_exists_iff hJ hγ P c).2 hfound)
    ((bothCarry_iff hJ hγ P c).2 hboth) hjoint

/-- **(6) The solution exists**: on every proper part of the coordinates the phases `c = ±i` satisfy the
three conditions. -/
theorem frame_solution_exists (hJ : IsPairing J) (hγ : IsFrame J γ) (D : Finset (Fin 6))
    (hD1 : 1 ≤ D.card) (hD5 : D.card ≤ 5) {c : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) :
    ¬ (frames J γ).Indistinguishable (marking (PD D) c) 1 ∧
      (frames J γ).Indistinguishable (marking (PD D) c * marking (PD D) c) 1 ∧
      ∀ μ : ℂ, marking (PD D) c * marking (PD D) c ≠ μ • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have hc2 : c ^ 2 = -1 := by rcases hc with h | h <;> rw [h] <;> simp [Complex.I_sq]
  have hcn : ‖c‖ = 1 := by rcases hc with h | h <;> rw [h] <;> simp
  obtain ⟨b, hb⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha⟩ : Dᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  rw [Finset.mem_compl] at ha
  have hab : a ≠ b := by
    rintro rfl
    exact ha hb
  obtain ⟨h0, h1, -, -⟩ := probe_records hJ hγ hab ha hb hc2 hcn
  refine ⟨(marking_exists_iff hJ hγ (PD D) c).1 ⟨probe a b, sqNorm_probe hab, ?_⟩,
    (bothCarry_iff hJ hγ (PD D) c).1 (fun ξ _ => readOverlap_marking_sq hJ hγ D hc2 hcn ξ), ?_⟩
  · rw [pow_one] at h1
    rw [pow_zero, Matrix.one_mulVec] at h0
    rw [h1, h0]
    norm_num
  · intro μ hμ
    rw [marking_mul (PD_idem D), marking_PD] at hμ
    have ha' := congrFun (congrFun hμ a) a
    have hb' := congrFun (congrFun hμ b) b
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ha,
      hb, ↓reduceIte] at ha' hb'
    have h2 : c * c = 1 := hb'.trans ha'.symm
    rw [← sq, hc2] at h2
    norm_num at h2

/-! ## C. What is a name -/

/-- **(7) The sign of `c` is a name**: on a real part the phases `i` and `−i` are indistinguishable. -/
theorem sign_indistinguishable (hJ : IsPairing J) (hγ : IsFrame J γ) {P : Matrix (Fin 6) (Fin 6) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPr : P.map star = P) :
    (frames J γ).Indistinguishable (marking P Complex.I) (marking P (-Complex.I)) := by
  rw [indistinguishable_iff_value hJ hγ]
  intro ξ _
  have hPT := transpose_of_real hPh hPr
  have hu : (marking P Complex.I)ᴴ * marking P Complex.I = 1 := (marking_unitary hPh hPP (by simp)).1
  have hu' : (marking P (-Complex.I))ᴴ * marking P (-Complex.I) = 1 :=
    (marking_unitary hPh hPP (by simp)).1
  have e : -Complex.I * -Complex.I = Complex.I * Complex.I := neg_mul_neg _ _
  unfold overlapValue
  rw [sqNorm_mulVec_unitary hu, sqNorm_mulVec_unitary hu', quad_marking_of_symm hPT hPP Complex.I,
    quad_marking_of_symm hPT hPP (-Complex.I), e]

/-- **(8) The complement is the same frame**: `q_{1−P}(c) = c q_P(c⁻¹)` for every `P` and `c ≠ 0`. -/
theorem marking_compl {c : ℂ} (hc : c ≠ 0) (P : Matrix (Fin 6) (Fin 6) ℂ) :
    marking (1 - P) c = c • marking P c⁻¹ := by
  unfold marking
  rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
  abel

/-- **(8)** Hence on a real part the marking of the complement is indistinguishable from the marking of the
part. -/
theorem compl_indistinguishable (hJ : IsPairing J) (hγ : IsFrame J γ) {P : Matrix (Fin 6) (Fin 6) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPr : P.map star = P) :
    (frames J γ).Indistinguishable (marking (1 - P) Complex.I) (marking P Complex.I) := by
  rw [marking_compl Complex.I_ne_zero, Complex.inv_I]
  have h1 := phase_indistinguishable hJ hγ Complex.norm_I (marking P (-Complex.I))
  have h2 := sign_indistinguishable hJ hγ hPh hPP hPr
  intro ξ
  exact (h1 ξ).trans (h2 ξ).symm

theorem card_le_six (D : Finset (Fin 6)) : D.card ≤ 6 :=
  (Finset.card_le_univ D).trans_eq (Fintype.card_fin 6)

theorem rankMod_sub {k : ℕ} (hk : k ≤ 6) : rankMod (6 - k) = rankMod k := by
  unfold rankMod
  rw [Nat.sub_sub_self hk, min_comm]

theorem rankMod_eq_cases {k k' : ℕ} (hk : k ≤ 6) (hk' : k' ≤ 6) (h : rankMod k = rankMod k') :
    k' = k ∨ k' = 6 - k := by
  have key : ∀ a b : Fin 7, rankMod a = rankMod b → (b : ℕ) = a ∨ (b : ℕ) = 6 - a := by decide
  exact key ⟨k, by omega⟩ ⟨k', by omega⟩ h

/-- Two sets of coordinates with the same number of elements are carried into each other by a renaming. -/
theorem exists_perm_map_eq {D D' : Finset (Fin 6)} (h : D.card = D'.card) :
    ∃ π : Equiv.Perm (Fin 6), D.map π.toEmbedding = D' := by
  classical
  have hc : Fintype.card {x // x ∈ D} = Fintype.card {x // x ∈ D'} := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  refine ⟨(Fintype.equivOfCardEq hc).extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (Fintype.equivOfCardEq hc).extendSubtype_mem x hx
  · rw [Finset.card_map]
    exact h.symm.le

/-- **(9) The frames are the numbers `d`**: two sets of the six coordinates are carried into each other by a
renaming, followed if need be by the complement, exactly when they have one `d = min(|D|, 6 − |D|)`. -/
theorem frame_rank_iff (D D' : Finset (Fin 6)) :
    (∃ π : Equiv.Perm (Fin 6), D' = D.map π.toEmbedding ∨ D' = (D.map π.toEmbedding)ᶜ) ↔
      rankMod D.card = rankMod D'.card := by
  have hD := card_le_six D
  have hD' := card_le_six D'
  constructor
  · rintro ⟨π, h | h⟩
    · rw [h, Finset.card_map]
    · rw [h, Finset.card_compl, Fintype.card_fin, Finset.card_map, rankMod_sub hD]
  · intro h
    rcases rankMod_eq_cases hD hD' h with h1 | h1
    · obtain ⟨π, hπ⟩ := exists_perm_map_eq h1.symm
      exact ⟨π, Or.inl hπ.symm⟩
    · have hc : D.card = D'ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨π, hπ⟩ := exists_perm_map_eq hc
      exact ⟨π, Or.inr (by rw [hπ, compl_compl])⟩

/-- **(9) The four frames at a turn**: the four markings at a turn have `d = 0, 1, 2, 3`. -/
theorem turnMarking_rank : ∀ h k : Fin 5, h ≠ k → ∀ d : Fin 4,
    rankMod (liftLines (turnMarking h k d)).card = d.val := by
  intro h k hhk d
  have hd : ∀ d : Fin 4, rankMod d.val = d.val := by decide
  rw [liftLines, Finset.card_map, turnMarking_card h k hhk d, hd d]

/-- Without a turn (`h = k`) the four sets are not the four frames: the third has `d = 1`, the fourth
`d = 2`. -/
theorem turnMarking_rank_same : ∀ h : Fin 5,
    rankMod (liftLines (turnMarking h h 2)).card = 1 ∧ rankMod (liftLines (turnMarking h h 3)).card = 2 := by
  decide +kernel

/-! ## D. What the level solves -/

theorem ne_zero_of_sq_eq_neg_one {c : ℂ} (hc : c ^ 2 = -1) : c ≠ 0 := by
  rintro rfl
  norm_num at hc

/-- **(10) The weight of a step in the frame `d`.** In the frame of a set `D` of coordinates,
`d = min(|D|, 6 − |D|) ≤ 3`, every step carries the phase `c^d`; the stationary law `ψ = u c^d B ψ`,
`ψ ≥ 0`, `ψ ≠ 0`, has the one solution `u = c^{−d}/4` (`sector_weight`; the constant pattern solves it),
with the four values `1/4, −c/4, −1/4, c/4` (`sector_values`). -/
theorem frame_weight (D : Finset (Fin 6)) {c : ℂ} (hc : c ^ 2 = -1) :
    (∀ (ψ : Problem.Graph.Flag → ℝ) (u : ℂ), (∀ x, 0 ≤ ψ x) → ψ ≠ 0 →
        (∀ x, (ψ x : ℂ) = u * c ^ rankMod D.card * ∑ y, (Problem.Graph.B x y : ℂ) * ψ y) →
        u = (c ^ rankMod D.card)⁻¹ / 4) ∧
      (∀ x : Problem.Graph.Flag, ((1 : ℝ) : ℂ) =
        (c ^ rankMod D.card)⁻¹ / 4 * c ^ rankMod D.card *
          ∑ y, (Problem.Graph.B x y : ℂ) * ((1 : ℝ) : ℂ)) ∧
      rankMod D.card ≤ 3 ∧
      ((c ^ 0)⁻¹ / 4 = 1 / 4 ∧ (c ^ 1)⁻¹ / 4 = -c / 4 ∧ (c ^ 2)⁻¹ / 4 = -1 / 4 ∧
        (c ^ 3)⁻¹ / 4 = c / 4) := by
  have hc0 : c ≠ 0 := ne_zero_of_sq_eq_neg_one hc
  refine ⟨fun ψ u hψ hne h => sector_weight ψ hψ hne u c hc0 (rankMod D.card) h, fun x => ?_, ?_,
    sector_values hc⟩
  · have hrow : ∑ y, (Problem.Graph.B x y : ℂ) * ((1 : ℝ) : ℂ) = 4 := by
      rw [Complex.ofReal_one]
      simp only [mul_one]
      rw [← Nat.cast_sum, Problem.Graph.row_sums x]
      norm_num
    have hcd : c ^ rankMod D.card ≠ 0 := pow_ne_zero _ hc0
    rw [hrow, Complex.ofReal_one, div_mul_eq_mul_div, inv_mul_cancel₀ hcd]
    norm_num
  · unfold rankMod
    rw [min_le_iff]
    omega

end ClosedDescription.Frames
