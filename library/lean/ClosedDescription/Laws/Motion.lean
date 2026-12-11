import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy

/-!
# Motion, charge, and the three places of the rest energy

A frame is five anticommuting Hermitian matrices of square one (`Frame`); two of its lines, `h` and `k`,
are those of the reference turn, and the three others are the lines of space.

* **Direction.** A system in motion carries `N = α γ_h + ∑ v_j γ_j` with `α² + |v|² = 1`; `N N = 1`,
  and `(1 + N)/2` is the projector that replaces the one of `γ_h` at rest (`direction_sq`).
* **The Lorentz factor from three probabilities.** On the plane of the turn two moving systems have the
  joint probability `(1 - v_A · v_B)/8` (`planeProb_states`), and
  `p_AB / √(p_AA p_BB) = (1 - v_A · v_B)/(α_A α_B)` (`lorentz_factor`).
* **Energy, momentum, the form of Dirac's equation.** With `E = R/α`, `p = E v`, `β⁰ = γ_h`,
  `β^j = γ_h γ_j`: `E² - |p|² = R²`, the `β` obey the relations of four dimensions, and
  `(E β⁰ - ∑ p_j β^j - R)(1 + N)/2 = 0` (`energy_momentum`, `beta_rel`, `dirac`); the current between two
  momenta is conserved (`current_conservation`).
* **One step with a displacement.** `e^{-iqγ_j/2} e^{-iθγ_h} e^{-iqγ_j/2} = cos ω - i sin ω N` with
  `cos ω = cos θ cos q` (`one_step`); at `q = 0` the frequency is `θ`, and the curvature of `ω` in `q`
  is `cot θ` (`dispersion_rest`, `dispersion_curvature`).
* **Charge.** With the charges `0, 1, -1/3, -1/3, -1/3` of the lines `h`, `k` and the three others, the
  transfers along a word add to the difference of its ends; a return from `h` through `k` to `h`
  transfers `-1` on its closing turn and `+1` on the rest (`sum_transfers`, `closing_transfer`).
* **Emission.** Over one return the detections emitted at the joint outcomes are `0`, `100` and
  fourteen times `124`: `1836` (`emission_eq`).
* **The same number in three places.** For the mean phase factor `C(v) = E e^{-ivY}` of the returns,
  `θ(v) = -arg C(v)` has the slope `E Y` at zero (`hasDerivAt_neg_arg_charFun`). Against the reference
  turn, whose phase is `v` itself: the rest frequencies `θ(v)/v` and the curvatures
  `tan θ(v) / tan v` tend to `E Y` (`tendsto_rest_frequency_ratio`, `tendsto_curvature_ratio`), and the
  residue of the pole between two ends is the product of their means over the mean length
  (`tendsto_renewal_residue`): `1 : R : R²`.

Thing: a system in motion; two systems that compare their frames; long waves.
Unknown: motion and fields.
Uses: a frame; `RestEnergy.Turn`.
Gives: `Motion.direction`, `Motion.lorentz_factor`, `Motion.dirac`, `Motion.current_conservation`; `Motion.one_step` (`cos ω = cos θ cos q`); `Motion.tendsto_rest_frequency_ratio`, `Motion.tendsto_curvature_ratio`, `Motion.tendsto_renewal_residue` (the same number as rest energy, inertia and strength as a source).
-/

namespace ClosedDescription.Motion

open Matrix Finset Problem.Graph ClosedDescription.RestEnergy

/-- A frame: five anticommuting Hermitian matrices of square one. -/
structure Frame (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  herm : ∀ s, (γ s)ᴴ = γ s
  rel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- Each matrix of a frame squares to one. -/
theorem Frame.sq (hγ : Frame γ) (s : Fin 5) : γ s * γ s = 1 := by
  have h := hγ.rel s s
  rw [ite_eq_left rfl] at h
  calc γ s * γ s = (1 / 2 : ℂ) • (γ s * γ s + γ s * γ s) := by
        rw [smul_add, ← add_smul, add_halves, one_smul]
    _ = (1 / 2 : ℂ) • (2 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [h]
    _ = 1 := by
        rw [← (one_add_one_eq_two : (1 : Matrix (Fin 4) (Fin 4) ℂ) + 1 = 2), smul_add, ← add_smul,
          add_halves, one_smul]

/-- Two different matrices of a frame anticommute. -/
theorem Frame.anti_add (hγ : Frame γ) {s t : Fin 5} (hst : s ≠ t) :
    γ s * γ t + γ t * γ s = 0 := by
  have h := hγ.rel s t
  rwa [ite_eq_right hst] at h

theorem Frame.anti (hγ : Frame γ) {s t : Fin 5} (hst : s ≠ t) : γ s * γ t = -(γ t * γ s) :=
  eq_neg_of_add_eq_zero_left (hγ.anti_add hst)

/-- Conjugation by one matrix of a frame changes the sign of every other one. -/
theorem Frame.conj_ne (hγ : Frame γ) {t j : Fin 5} (htj : t ≠ j) : γ t * γ j * γ t = -γ j := by
  rw [hγ.anti htj, neg_mul, mul_assoc, hγ.sq, mul_one]

theorem Frame.trace_eq_zero (hγ : Frame γ) (s : Fin 5) : (γ s).trace = 0 := by
  obtain ⟨t, hts⟩ : ∃ t : Fin 5, t ≠ s := by
    by_cases hs : s = 0
    · exact ⟨1, by rw [hs]; decide⟩
    · exact ⟨0, fun e => hs e.symm⟩
  have h2 : (γ t * γ s * γ t).trace = (γ s).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hγ.sq, one_mul]
  rw [hγ.conj_ne hts, Matrix.trace_neg] at h2
  linear_combination (-1 / 2 : ℂ) * h2

theorem Frame.trace_mul (hγ : Frame γ) (s t : Fin 5) : (γ s * γ t).trace = if s = t then 4 else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, hγ.sq, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [ite_eq_right hst]
    have h := congrArg Matrix.trace (hγ.anti_add hst)
    rw [Matrix.trace_add, Matrix.trace_mul_comm (γ t) (γ s), Matrix.trace_zero] at h
    linear_combination h / 2

/-- The lines of space: those other than `h` and `k`. -/
def space (h k : Fin 5) : Finset (Fin 5) := univ \ {h, k}

theorem mem_space {h k j : Fin 5} : j ∈ space h k ↔ j ≠ h ∧ j ≠ k := by
  simp [space]

theorem not_mem_space_left (h k : Fin 5) : h ∉ space h k := by
  simp [space]

theorem not_mem_space_right (h k : Fin 5) : k ∉ space h k := by
  simp [space]

/-- A real combination of matrices of a frame anticommutes with a matrix that does not occur in it. -/
theorem Frame.anti_sum (hγ : Frame γ) (i : Fin 5) (S : Finset (Fin 5)) (hi : i ∉ S)
    (c : Fin 5 → ℝ) :
    γ i * (∑ j ∈ S, (c j : ℂ) • γ j) + (∑ j ∈ S, (c j : ℂ) • γ j) * γ i = 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun e => hi (e ▸ hj)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hγ.anti_add hij, smul_zero]

/-- The square of a real combination of matrices of a frame is the sum of the squares of its
coefficients. -/
theorem Frame.sq_sum (hγ : Frame γ) (S : Finset (Fin 5)) (c : Fin 5 → ℝ) :
    (∑ j ∈ S, (c j : ℂ) • γ j) * (∑ j ∈ S, (c j : ℂ) • γ j) =
      ((∑ j ∈ S, c j ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcross : ((c i : ℂ) • γ i) * (∑ j ∈ S, (c j : ℂ) • γ j) +
        (∑ j ∈ S, (c j : ℂ) • γ j) * ((c i : ℂ) • γ i) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hγ.anti_sum i S hi c, smul_zero]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, smul_mul_smul_comm,
      hγ.sq, ih, show ∀ a b c d : Matrix (Fin 4) (Fin 4) ℂ, a + b + (c + d) = a + (b + c) + d from
        fun a b c d => by abel, hcross, add_zero, ← add_smul]
    congr 1
    push_cast
    ring

/-- The sum of a real combination of matrices of a frame, conjugated by a matrix that does not occur
in it, changes its sign. -/
theorem Frame.conj_sum (hγ : Frame γ) (t : Fin 5) (S : Finset (Fin 5)) (ht : t ∉ S)
    (c : Fin 5 → ℝ) :
    γ t * (∑ j ∈ S, (c j : ℂ) • γ j) * γ t = ∑ j ∈ S, ((-c j : ℝ) : ℂ) • γ j := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have htj : t ≠ j := fun e => ht (e ▸ hj)
  rw [mul_smul_comm, smul_mul_assoc, hγ.conj_ne htj, smul_neg, Complex.ofReal_neg, neg_smul]

theorem Frame.trace_mul_sum (hγ : Frame γ) (i : Fin 5) (S : Finset (Fin 5)) (hi : i ∉ S)
    (c : Fin 5 → ℝ) : (γ i * ∑ j ∈ S, (c j : ℂ) • γ j).trace = 0 := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun e => hi (e ▸ hj)
  rw [mul_smul_comm, Matrix.trace_smul, hγ.trace_mul, ite_eq_right hij, smul_zero]

theorem Frame.trace_sum_mul (hγ : Frame γ) (i : Fin 5) (S : Finset (Fin 5)) (hi : i ∉ S)
    (c : Fin 5 → ℝ) : ((∑ j ∈ S, (c j : ℂ) • γ j) * γ i).trace = 0 := by
  rw [Matrix.trace_mul_comm]
  exact hγ.trace_mul_sum i S hi c

/-- The trace of the product of two real combinations: four times the dot product. -/
theorem Frame.trace_sum_mul_sum (hγ : Frame γ) (S : Finset (Fin 5)) (c c' : Fin 5 → ℝ) :
    ((∑ i ∈ S, (c i : ℂ) • γ i) * (∑ j ∈ S, (c' j : ℂ) • γ j)).trace =
      ∑ i ∈ S, 4 * ((c i : ℂ) * (c' i : ℂ)) := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, Matrix.trace_smul, hγ.trace_mul, ite_eq_left rfl, smul_eq_mul]
    ring
  · intro j _ hji
    rw [smul_mul_smul_comm, Matrix.trace_smul, hγ.trace_mul, ite_eq_right (Ne.symm hji), smul_zero]
  · intro hi'
    exact absurd hi hi'

/-! ## Direction and the Lorentz factor -/

/-- The direction of a system in motion, `N = α γ_h + ∑ v_j γ_j` over the lines of space. -/
noncomputable def direction (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (α : ℝ)
    (v : Fin 5 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (α : ℂ) • γ h + ∑ j ∈ space h k, (v j : ℂ) • γ j

theorem direction_sq (hγ : Frame γ) (h k : Fin 5) (hk : h ≠ k) (α : ℝ) (v : Fin 5 → ℝ)
    (hn : α ^ 2 + ∑ j ∈ space h k, v j ^ 2 = 1) :
    direction γ h k α v * direction γ h k α v = 1 := by
  have hcross : ((α : ℂ) • γ h) * (∑ j ∈ space h k, (v j : ℂ) • γ j) +
      (∑ j ∈ space h k, (v j : ℂ) • γ j) * ((α : ℂ) • γ h) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hγ.anti_sum h _ (not_mem_space_left h k) v,
      smul_zero]
  have hc : (α : ℂ) * (α : ℂ) + ((∑ j ∈ space h k, v j ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) hn
    push_cast at h1 ⊢
    linear_combination h1
  rw [direction, add_mul, mul_add, mul_add, smul_mul_smul_comm, hγ.sq, hγ.sq_sum,
    show ∀ a b c d : Matrix (Fin 4) (Fin 4) ℂ, a + b + (c + d) = a + (b + c) + d from
      fun a b c d => by abel, hcross, add_zero, ← add_smul, hc, one_smul]

theorem direction_herm (hγ : Frame γ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    (direction γ h k α v)ᴴ = direction γ h k α v := by
  have hs : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp
  simp only [direction, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, hγ.herm, hs]

theorem direction_trace (hγ : Frame γ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    (direction γ h k α v).trace = 0 := by
  simp only [direction, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, hγ.trace_eq_zero,
    smul_zero, Finset.sum_const_zero, add_zero]

/-- The state of one system in motion, `(1 + N)/4`. -/
noncomputable def state (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • (1 + direction γ h k α v)

/-- The joint probability of two systems on the plane of the turn, in the form
`¼ ∑_{t = h, k} Tr(γ_t ρ_A γ_t ρ_B)`. -/
noncomputable def planeProb (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5)
    (ρA ρB : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 / 4 : ℂ) * ((γ h * ρA * γ h * ρB).trace + (γ k * ρA * γ k * ρB).trace)

/-- Conjugation by `γ_h` reverses the lines of space. -/
theorem Frame.conj_h (hγ : Frame γ) (h k : Fin 5) (a : ℝ) (b : Fin 5 → ℝ) :
    γ h * (1 + direction γ h k a b) * γ h = 1 + direction γ h k a (fun j => -b j) := by
  have e : γ h * (1 + direction γ h k a b) * γ h =
      γ h * γ h + (a : ℂ) • (γ h * γ h * γ h) +
        γ h * (∑ j ∈ space h k, (b j : ℂ) • γ j) * γ h := by
    simp only [direction, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, add_assoc]
  rw [e, hγ.conj_sum h _ (not_mem_space_left h k) b, hγ.sq, one_mul, direction, add_assoc]

/-- Conjugation by `γ_k` reverses `γ_h` and the lines of space. -/
theorem Frame.conj_k (hγ : Frame γ) (h k : Fin 5) (hk : h ≠ k) (a : ℝ) (b : Fin 5 → ℝ) :
    γ k * (1 + direction γ h k a b) * γ k = 1 + direction γ h k (-a) (fun j => -b j) := by
  have e : γ k * (1 + direction γ h k a b) * γ k =
      γ k * γ k + (a : ℂ) • (γ k * γ h * γ k) +
        γ k * (∑ j ∈ space h k, (b j : ℂ) • γ j) * γ k := by
    simp only [direction, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, add_assoc]
  rw [e, hγ.conj_sum k _ (not_mem_space_right h k) b, hγ.sq, hγ.conj_ne hk.symm, direction,
    add_assoc, Complex.ofReal_neg, neg_smul, smul_neg]

/-- The trace of the product of two directions. -/
theorem Frame.trace_dir_mul_dir (hγ : Frame γ) (h k : Fin 5) (a a' : ℝ) (b b' : Fin 5 → ℝ) :
    (direction γ h k a b * direction γ h k a' b').trace =
      4 * ((a : ℂ) * (a' : ℂ)) + ∑ j ∈ space h k, 4 * ((b j : ℂ) * (b' j : ℂ)) := by
  have hh := not_mem_space_left h k
  have e : direction γ h k a b * direction γ h k a' b' =
      (a : ℂ) • ((a' : ℂ) • (γ h * γ h)) + (a : ℂ) • (γ h * ∑ j ∈ space h k, (b' j : ℂ) • γ j) +
        (a' : ℂ) • ((∑ j ∈ space h k, (b j : ℂ) • γ j) * γ h) +
        (∑ j ∈ space h k, (b j : ℂ) • γ j) * (∑ j ∈ space h k, (b' j : ℂ) • γ j) := by
    simp only [direction, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    module
  rw [e]
  simp only [Matrix.trace_add, Matrix.trace_smul, hγ.trace_mul, ite_eq_left, hγ.trace_mul_sum h _ hh,
    hγ.trace_sum_mul h _ hh, hγ.trace_sum_mul_sum, smul_eq_mul]
  ring

/-- The trace of the product of two states before normalization: `4 (1 + a a' + b · b')`. -/
theorem Frame.trace_one_add_mul (hγ : Frame γ) (h k : Fin 5) (a a' : ℝ) (b b' : Fin 5 → ℝ) :
    ((1 + direction γ h k a b) * (1 + direction γ h k a' b')).trace =
      4 * (1 + (a : ℂ) * (a' : ℂ) + ∑ j ∈ space h k, (b j : ℂ) * (b' j : ℂ)) := by
  have e : (1 + direction γ h k a b) * (1 + direction γ h k a' b') =
      1 + direction γ h k a' b' + direction γ h k a b +
        direction γ h k a b * direction γ h k a' b' := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    abel
  rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    direction_trace hγ, direction_trace hγ, hγ.trace_dir_mul_dir]
  push_cast
  rw [mul_add, mul_add, Finset.mul_sum]
  ring

/-- Two moving systems: `p_AB = (1 - v_A · v_B)/8`. -/
theorem planeProb_states (hγ : Frame γ) (h k : Fin 5) (hk : h ≠ k) (αA αB : ℝ) (vA vB : Fin 5 → ℝ) :
    planeProb γ h k (state γ h k αA vA) (state γ h k αB vB) =
      (((1 - ∑ j ∈ space h k, vA j * vB j) / 8 : ℝ) : ℂ) := by
  have e : ∀ t : Fin 5, γ t * state γ h k αA vA * γ t * state γ h k αB vB =
      (1 / 16 : ℂ) • ((γ t * (1 + direction γ h k αA vA) * γ t) * (1 + direction γ h k αB vB)) := by
    intro t
    simp only [state, mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
  rw [planeProb, e h, e k, Matrix.trace_smul, Matrix.trace_smul, hγ.conj_h, hγ.conj_k h k hk,
    hγ.trace_one_add_mul, hγ.trace_one_add_mul, smul_eq_mul, smul_eq_mul]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- **The relative Lorentz factor from three probabilities.** With `p_AA = α_A²/8`, `p_BB = α_B²/8` and
`p_AB = (1 - d)/8`, `d = v_A · v_B`: `p_AB / √(p_AA p_BB) = (1 - d)/(α_A α_B)`. -/
theorem lorentz_factor (αA αB d : ℝ) (hA : 0 < αA) (hB : 0 < αB) :
    ((1 - d) / 8) / Real.sqrt ((αA ^ 2 / 8) * (αB ^ 2 / 8)) = (1 - d) / (αA * αB) := by
  have hs : Real.sqrt ((αA ^ 2 / 8) * (αB ^ 2 / 8)) = αA * αB / 8 := by
    rw [show (αA ^ 2 / 8) * (αB ^ 2 / 8) = (αA * αB / 8) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  have hA' := hA.ne'
  have hB' := hB.ne'
  field_simp

/-! ## Energy, momentum, the form of Dirac's equation -/

theorem energy_momentum (h k : Fin 5) (α R : ℝ) (v : Fin 5 → ℝ) (hα : α ≠ 0)
    (hn : α ^ 2 + ∑ j ∈ space h k, v j ^ 2 = 1) :
    (R / α) ^ 2 - ∑ j ∈ space h k, (R / α * v j) ^ 2 = R ^ 2 := by
  have hs : ∑ j ∈ space h k, (R / α * v j) ^ 2 = (R / α) ^ 2 * ∑ j ∈ space h k, v j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hα2 : (R / α) ^ 2 * α ^ 2 = R ^ 2 := by
    field_simp
  rw [hs]
  linear_combination (-(R / α) ^ 2) * hn + hα2

/-- `β⁰ = γ_h` and `β^j = γ_h γ_j` obey the relations of four dimensions with the signs `(+, -, -, -)`. -/
theorem beta_rel (hγ : Frame γ) (h k : Fin 5) (hk : h ≠ k) :
    γ h * γ h = 1 ∧
      (∀ j ∈ space h k, (γ h * γ j) * (γ h * γ j) = -1 ∧ γ h * (γ h * γ j) + (γ h * γ j) * γ h = 0) ∧
      ∀ i ∈ space h k, ∀ j ∈ space h k, i ≠ j →
        (γ h * γ i) * (γ h * γ j) + (γ h * γ j) * (γ h * γ i) = 0 := by
  refine ⟨hγ.sq h, fun j hj => ?_, fun i hi j hj hij => ?_⟩
  · have hhj : h ≠ j := fun e => (mem_space.1 hj).1 e.symm
    refine ⟨?_, ?_⟩
    · calc (γ h * γ j) * (γ h * γ j) = (γ h * γ j * γ h) * γ j := by simp only [mul_assoc]
        _ = -1 := by rw [hγ.conj_ne hhj, neg_mul, hγ.sq]
    · calc γ h * (γ h * γ j) + (γ h * γ j) * γ h = γ j + γ h * γ j * γ h := by
            rw [← mul_assoc, hγ.sq, one_mul]
        _ = 0 := by rw [hγ.conj_ne hhj, add_neg_cancel]
  · have hhi : h ≠ i := fun e => (mem_space.1 hi).1 e.symm
    have hhj : h ≠ j := fun e => (mem_space.1 hj).1 e.symm
    calc (γ h * γ i) * (γ h * γ j) + (γ h * γ j) * (γ h * γ i)
        = (γ h * γ i * γ h) * γ j + (γ h * γ j * γ h) * γ i := by simp only [mul_assoc]
      _ = -(γ i * γ j + γ j * γ i) := by
          rw [hγ.conj_ne hhi, hγ.conj_ne hhj, neg_mul, neg_mul, neg_add]
      _ = 0 := by rw [hγ.anti_add hij, neg_zero]

/-- **The form of Dirac's equation.** With `E = R/α` and `p = E v`:
`(E β⁰ - ∑ p_j β^j - R) (1 + N)/2 = 0`. -/
theorem dirac (hγ : Frame γ) (h k : Fin 5) (hk : h ≠ k) (α R : ℝ) (v : Fin 5 → ℝ) (hα : α ≠ 0)
    (hn : α ^ 2 + ∑ j ∈ space h k, v j ^ 2 = 1) :
    (((R / α : ℝ) : ℂ) • γ h - ∑ j ∈ space h k, ((R / α * v j : ℝ) : ℂ) • (γ h * γ j) -
        (R : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
      ((1 / 2 : ℂ) • (1 + direction γ h k α v)) = 0 := by
  have hN := direction_sq hγ h k hk α v hn
  have hR : (R : ℂ) = ((R / α : ℝ) : ℂ) * (α : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have hsum : ∑ j ∈ space h k, ((R / α * v j : ℝ) : ℂ) • (γ h * γ j) =
      ((R / α : ℝ) : ℂ) • (γ h * ∑ j ∈ space h k, (v j : ℂ) • γ j) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_smul, Complex.ofReal_mul]
  have hbr : ((R / α : ℝ) : ℂ) • γ h - ∑ j ∈ space h k, ((R / α * v j : ℝ) : ℂ) • (γ h * γ j) -
      (R : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      ((R / α : ℝ) : ℂ) • (γ h * (1 - direction γ h k α v)) := by
    rw [hsum, hR, direction, mul_sub, mul_one, mul_add, mul_smul_comm, hγ.sq]
    module
  have hprod : (1 - direction γ h k α v) * (1 + direction γ h k α v) = 0 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hN]
    abel
  rw [hbr, smul_mul_smul_comm, mul_assoc, hprod, mul_zero, smul_zero]

/-- `N (1 + N)/2 = (1 + N)/2` for `N N = 1`. -/
theorem proj_left {N : Matrix (Fin 4) (Fin 4) ℂ} (hN : N * N = 1) :
    N * ((1 / 2 : ℂ) • (1 + N)) = (1 / 2 : ℂ) • (1 + N) := by
  rw [mul_smul_comm, mul_add, mul_one, hN, add_comm]

/-- `(1 + N)/2 · N = (1 + N)/2` for `N N = 1`. -/
theorem proj_right {N : Matrix (Fin 4) (Fin 4) ℂ} (hN : N * N = 1) :
    ((1 / 2 : ℂ) • (1 + N)) * N = (1 / 2 : ℂ) • (1 + N) := by
  rw [smul_mul_assoc, add_mul, one_mul, hN, add_comm]

/-- The algebra of the conserved current: from `V P = P - a g P`, `P' V' = P' - a' P' g` and
`E' a' = E a`, `P' (E' V' - E V) P = (E' - E) P' P`. -/
theorem current_core (P P' V V' g : Matrix (Fin 4) (Fin 4) ℂ) (a a' E E' : ℂ)
    (hVP : V * P = P - a • (g * P)) (hPV : P' * V' = P' - a' • (P' * g))
    (hE : E' * a' = E * a) :
    P' * (E' • V' - E • V) * P = (E' - E) • (P' * P) := by
  have e : P' * (E' • V' - E • V) * P = E' • ((P' * V') * P) - E • (P' * (V * P)) := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_assoc P' V P]
  rw [e, hVP, hPV, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc P' g P, smul_sub,
    smul_sub, smul_smul, smul_smul, hE]
  module

/-- A combination of the matrices of a frame between two matrices. -/
theorem sum_smul_sandwich (P' P : Matrix (Fin 4) (Fin 4) ℂ) (S : Finset (Fin 5)) (c : Fin 5 → ℂ) :
    ∑ j ∈ S, c j • (P' * γ j * P) = P' * (∑ j ∈ S, c j • γ j) * P := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]

/-- **The current is conserved.** Between two momenta of one system,
`∑_j (p'_j - p_j) P' γ_j P = (E' - E) P' P`. -/
theorem current_conservation (hγ : Frame γ) (h k : Fin 5) (hk : h ≠ k) (α α' R : ℝ)
    (v v' : Fin 5 → ℝ) (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hn : α ^ 2 + ∑ j ∈ space h k, v j ^ 2 = 1) (hn' : α' ^ 2 + ∑ j ∈ space h k, v' j ^ 2 = 1) :
    ∑ j ∈ space h k, ((R / α' * v' j - R / α * v j : ℝ) : ℂ) •
        (((1 / 2 : ℂ) • (1 + direction γ h k α' v')) * γ j * ((1 / 2 : ℂ) • (1 + direction γ h k α v))) =
      ((R / α' - R / α : ℝ) : ℂ) •
        (((1 / 2 : ℂ) • (1 + direction γ h k α' v')) * ((1 / 2 : ℂ) • (1 + direction γ h k α v))) := by
  have hVP : (∑ j ∈ space h k, (v j : ℂ) • γ j) * ((1 / 2 : ℂ) • (1 + direction γ h k α v)) =
      (1 / 2 : ℂ) • (1 + direction γ h k α v) -
        (α : ℂ) • (γ h * ((1 / 2 : ℂ) • (1 + direction γ h k α v))) := by
    have hV : (∑ j ∈ space h k, (v j : ℂ) • γ j) = direction γ h k α v - (α : ℂ) • γ h := by
      rw [direction]
      abel
    rw [hV, sub_mul, proj_left (direction_sq hγ h k hk α v hn), smul_mul_assoc]
  have hPV : ((1 / 2 : ℂ) • (1 + direction γ h k α' v')) * (∑ j ∈ space h k, (v' j : ℂ) • γ j) =
      (1 / 2 : ℂ) • (1 + direction γ h k α' v') -
        (α' : ℂ) • (((1 / 2 : ℂ) • (1 + direction γ h k α' v')) * γ h) := by
    have hV : (∑ j ∈ space h k, (v' j : ℂ) • γ j) = direction γ h k α' v' - (α' : ℂ) • γ h := by
      rw [direction]
      abel
    rw [hV, mul_sub, proj_right (direction_sq hγ h k hk α' v' hn'), mul_smul_comm]
  have hE : ((R / α' : ℝ) : ℂ) * (α' : ℂ) = ((R / α : ℝ) : ℂ) * (α : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have e2 : ∑ j ∈ space h k, ((R / α' * v' j - R / α * v j : ℝ) : ℂ) • γ j =
      ((R / α' : ℝ) : ℂ) • (∑ j ∈ space h k, (v' j : ℂ) • γ j) -
        ((R / α : ℝ) : ℂ) • (∑ j ∈ space h k, (v j : ℂ) • γ j) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  rw [sum_smul_sandwich, e2, current_core _ _ _ _ _ _ _ _ _ hVP hPV hE, Complex.ofReal_sub]

/-- The contraction of two energy currents: a real 2 × 2 matrix of determinant one with half trace `χ`
has `½ Tr X² = 2χ² - 1`. -/
theorem cyclic_contraction (X : Matrix (Fin 2) (Fin 2) ℂ) (χ : ℂ) (hdet : X.det = 1)
    (htr : X.trace = 2 * χ) : (X * X).trace = 2 * (2 * χ ^ 2 - 1) := by
  rw [Matrix.trace_fin_two] at htr ⊢
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (X 0 0 + X 1 1 + 2 * χ) * htr - 2 * hdet

/-! ## One step with a displacement: the dispersion -/

/-- `U (C - b e) U = C U U - b U e U`. -/
theorem mul_two_sided (U e : Matrix (Fin 4) (Fin 4) ℂ) (C b : ℂ) :
    U * (C • (1 : Matrix (Fin 4) (Fin 4) ℂ) - b • e) * U = C • (U * U) - b • (U * e * U) := by
  rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, sub_mul, smul_mul_assoc, smul_mul_assoc]

/-- `(c - a g)² = c² + a² - 2 c a g` for `g² = 1`. -/
theorem square_one_sub (g : Matrix (Fin 4) (Fin 4) ℂ) (hg : g * g = 1) (c a : ℂ) :
    (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a • g) * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a • g) =
      (c * c + a * a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (2 * c * a) • g := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hg]
  module

/-- `(c - a g) e (c - a g) = (c² - a²) e` for `g² = 1` and `g e = -e g`. -/
theorem sandwich (g e : Matrix (Fin 4) (Fin 4) ℂ) (hg : g * g = 1) (hge : g * e + e * g = 0)
    (c a : ℂ) :
    (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a • g) * e * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a • g) =
      (c * c - a * a) • e := by
  have hge' : g * e = -(e * g) := eq_neg_of_add_eq_zero_left hge
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, hge', hg,
    neg_mul, smul_neg]
  module

/-- The coefficients of one step, with `c² + s² = 1` for the half angle. -/
theorem one_step_coeffs (c s C S cq sq : ℂ) (hone : c ^ 2 + s ^ 2 = 1) (hcq : cq = c ^ 2 - s ^ 2)
    (hsq : sq = 2 * s * c) (g e : Matrix (Fin 4) (Fin 4) ℂ) :
    C • ((c * c + Complex.I * s * (Complex.I * s)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (2 * c * (Complex.I * s)) • g) -
      (Complex.I * S) • ((c * c - Complex.I * s * (Complex.I * s)) • e) =
    (C * cq) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Complex.I • (S • e + (C * sq) • g) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hX : C * (c * c + Complex.I * s * (Complex.I * s)) = C * cq := by
    rw [hcq]
    linear_combination (C * s ^ 2) * hI
  have hY : C * (2 * c * (Complex.I * s)) = Complex.I * (C * sq) := by
    rw [hsq]
    ring
  have hZ : Complex.I * S * (c * c - Complex.I * s * (Complex.I * s)) = Complex.I * S := by
    linear_combination (Complex.I * S) * hone - (Complex.I * S * s ^ 2) * hI
  calc _ = (C * (c * c + Complex.I * s * (Complex.I * s))) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (C * (2 * c * (Complex.I * s))) • g -
        (Complex.I * S * (c * c - Complex.I * s * (Complex.I * s))) • e := by module
    _ = _ := by
        rw [hX, hY, hZ]
        module

/-- `e^{-iqγ_j/2} e^{-iθγ_h} e^{-iqγ_j/2} = cos θ cos q - i (sin θ γ_h + cos θ sin q γ_j)`. -/
theorem one_step (hγ : Frame γ) (h j : Fin 5) (hj : h ≠ j) (θ q : ℝ) :
    ((Real.cos (q / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * Real.sin (q / 2)) • γ j) *
        ((Real.cos θ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * Real.sin θ) • γ h) *
        ((Real.cos (q / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * Real.sin (q / 2)) • γ j) =
      ((Real.cos θ * Real.cos q : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Complex.I • (((Real.sin θ : ℝ) : ℂ) • γ h + ((Real.cos θ * Real.sin q : ℝ) : ℂ) • γ j) := by
  rw [mul_two_sided, square_one_sub (γ j) (hγ.sq j),
    sandwich (γ j) (γ h) (hγ.sq j) (hγ.anti_add hj.symm)]
  have hcq : Real.cos q = Real.cos (q / 2) ^ 2 - Real.sin (q / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (q / 2)
    have h2 := Real.cos_sq_add_sin_sq (q / 2)
    rw [show 2 * (q / 2) = q by ring] at h1
    linarith
  have hsq : Real.sin q = 2 * Real.sin (q / 2) * Real.cos (q / 2) := by
    have h1 := Real.sin_two_mul (q / 2)
    rwa [show 2 * (q / 2) = q by ring] at h1
  have hone : (Real.cos (q / 2) : ℂ) ^ 2 + (Real.sin (q / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (q / 2)
  have hcq' : ((Real.cos q : ℝ) : ℂ) = (Real.cos (q / 2) : ℂ) ^ 2 - (Real.sin (q / 2) : ℂ) ^ 2 := by
    exact_mod_cast hcq
  have hsq' : ((Real.sin q : ℝ) : ℂ) = 2 * (Real.sin (q / 2) : ℂ) * (Real.cos (q / 2) : ℂ) := by
    exact_mod_cast hsq
  rw [one_step_coeffs _ _ _ _ _ _ hone hcq' hsq' (γ j) (γ h)]
  simp only [Complex.ofReal_mul]

/-- At rest the frequency of `cos ω = cos θ cos q` is `θ`. -/
theorem dispersion_rest (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Real.arccos (Real.cos θ * Real.cos 0) = θ := by
  rw [Real.cos_zero, mul_one, Real.arccos_cos h0 hπ]

/-- The curvature of the dispersion at rest is `cot θ`. -/
theorem dispersion_curvature (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    deriv (deriv fun q : ℝ => Real.arccos (Real.cos θ * Real.cos q)) 0 = Real.cos θ / Real.sin θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hC2 : Real.cos θ ^ 2 < 1 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  have harg : ∀ q : ℝ, (Real.cos θ * Real.cos q) ^ 2 < 1 := by
    intro q
    have hc := Real.cos_sq_le_one q
    have e : (Real.cos θ * Real.cos q) ^ 2 = Real.cos θ ^ 2 * Real.cos q ^ 2 := by ring
    rw [e]
    nlinarith [sq_nonneg (Real.cos θ)]
  have hd : ∀ q : ℝ, HasDerivAt (fun q : ℝ => Real.arccos (Real.cos θ * Real.cos q))
      (-(1 / Real.sqrt (1 - (Real.cos θ * Real.cos q) ^ 2)) * (Real.cos θ * -Real.sin q)) q := by
    intro q
    have h1 : Real.cos θ * Real.cos q ≠ -1 := by
      intro e
      have := harg q
      rw [e] at this
      norm_num at this
    have h2 : Real.cos θ * Real.cos q ≠ 1 := by
      intro e
      have := harg q
      rw [e] at this
      norm_num at this
    have h3 := HasDerivAt.comp q (Real.hasDerivAt_arccos h1 h2)
      ((Real.hasDerivAt_cos q).const_mul (Real.cos θ))
    exact h3
  have hderiv : deriv (fun q : ℝ => Real.arccos (Real.cos θ * Real.cos q)) =
      fun q => -(1 / Real.sqrt (1 - (Real.cos θ * Real.cos q) ^ 2)) * (Real.cos θ * -Real.sin q) :=
    funext fun q => (hd q).deriv
  rw [hderiv]
  have hpos : 0 < 1 - (Real.cos θ * Real.cos 0) ^ 2 := by linarith [harg 0]
  have hsq : DifferentiableAt ℝ (fun q : ℝ => Real.sqrt (1 - (Real.cos θ * Real.cos q) ^ 2)) 0 :=
    ((differentiableAt_const _).sub
      (((differentiableAt_const _).mul (Real.differentiable_cos 0)).pow 2)).sqrt hpos.ne'
  have hu : DifferentiableAt ℝ
      (fun q : ℝ => -(1 / Real.sqrt (1 - (Real.cos θ * Real.cos q) ^ 2))) 0 :=
    ((differentiableAt_const _).div hsq (Real.sqrt_pos.2 hpos).ne').neg
  have hw : HasDerivAt (fun q : ℝ => Real.cos θ * -Real.sin q) (Real.cos θ * -Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).neg.const_mul (Real.cos θ)
  have hprod : HasDerivAt
      (fun q : ℝ => -(1 / Real.sqrt (1 - (Real.cos θ * Real.cos q) ^ 2)) * (Real.cos θ * -Real.sin q))
      (deriv (fun q : ℝ => -(1 / Real.sqrt (1 - (Real.cos θ * Real.cos q) ^ 2))) 0 *
          (Real.cos θ * -Real.sin 0) +
        -(1 / Real.sqrt (1 - (Real.cos θ * Real.cos 0) ^ 2)) * (Real.cos θ * -Real.cos 0)) 0 :=
    hu.hasDerivAt.mul hw
  rw [hprod.deriv]
  have hs : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin.le]
  rw [Real.sin_zero, Real.cos_zero, mul_one, hs]
  ring

/-! ## Charge -/

/-- The charges of the five lines in units of the charge of `k`. -/
def charge (h k : Fin 5) (s : Fin 5) : ℚ :=
  if s = h then 0 else if s = k then 1 else -1 / 3

theorem sum_charge (h k : Fin 5) (hk : h ≠ k) : ∑ s, charge h k s = 0 := by
  have e : ∀ s, charge h k s =
      -1 / 3 + (if s = h then 1 / 3 else 0) + (if s = k then 4 / 3 else 0) := by
    intro s
    unfold charge
    by_cases hs : s = h
    · subst hs
      simp [hk]
      norm_num
    · by_cases hs' : s = k
      · subst hs'
        simp [hs]
        norm_num
      · simp [hs, hs']
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
  norm_num

/-- The transfers of a word of lines: at each change of line, the charge of the new line less that of
the old. -/
def transfers (h k : Fin 5) : List (Fin 5) → ℚ
  | [] => 0
  | [_] => 0
  | s :: t :: w => (charge h k t - charge h k s) + transfers h k (t :: w)

/-- The transfers along a word add to the charge of its last line less that of its first. -/
theorem sum_transfers (h k : Fin 5) (s : Fin 5) (w : List (Fin 5)) :
    transfers h k (s :: w) = charge h k ((s :: w).getLast (List.cons_ne_nil s w)) - charge h k s := by
  induction w generalizing s with
  | nil => simp [transfers]
  | cons t w ih =>
    show (charge h k t - charge h k s) + transfers h k (t :: w) =
      charge h k ((t :: w).getLast (List.cons_ne_nil t w)) - charge h k s
    rw [ih t]
    ring

/-- The last line of `a :: (w ++ [b])` is `b`. -/
theorem getLast_cons_append_singleton (a b : Fin 5) (w : List (Fin 5)) :
    (a :: (w ++ [b])).getLast (List.cons_ne_nil a (w ++ [b])) = b := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => exact ih c

/-- A return from `h` through `k` back to `h`: the closing turn transfers `-1`, the rest `+1`. -/
theorem closing_transfer (h k : Fin 5) (hk : h ≠ k) (w : List (Fin 5)) :
    transfers h k [k, h] = -1 ∧ transfers h k (h :: (w ++ [k])) = 1 := by
  refine ⟨?_, ?_⟩
  · simp [transfers, charge, hk.symm]
  · rw [sum_transfers, getLast_cons_append_singleton]
    simp [charge, hk.symm]

/-! ## The emission of a complete return -/

/-- The detections emitted at a joint outcome over one return: the detections of the turns that start
there. -/
def emission (h : Fin 5) (x : Vtx) : ℕ :=
  ∑ τ ∈ (univ : Finset Turn).filter (fun τ => τ.1.1.1 = x), detections h τ

/-- None at the origin, `100` at the other end of the line `h`, `124` at each of the fourteen others. -/
theorem emission_eq (h : Fin 5) (x : Vtx) :
    emission h x = if x = vEmpty then 0 else if x = step vEmpty h then 100 else 124 := by
  simp only [emission, detections_eq]
  revert h x
  decide +kernel

theorem sum_emission (h : Fin 5) : ∑ x : Vtx, emission h x = 1836 := by
  simp only [emission_eq]
  revert h
  decide +kernel

/-! ## The same number in three places -/

section Three

open MeasureTheory ProbabilityTheory Filter Topology

/-- A function that vanishes at zero: its quotient by the variable tends, from the right, to its
derivative at zero. -/
theorem tendsto_div_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0) :
    Tendsto (fun v => f v / v) (𝓝[>] 0) (𝓝 d) := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => (Set.mem_Ioi.1 hx).ne'))
  refine hs.congr' (Filter.Eventually.of_forall fun v => ?_)
  rw [slope_def_field, h0, sub_zero, sub_zero]

/-- A function that vanishes at zero: `tan (f v) / tan v` tends, from the right, to its derivative at
zero. -/
theorem tendsto_tan_div_tan_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h0 : f 0 = 0) : Tendsto (fun v => Real.tan (f v) / Real.tan v) (𝓝[>] 0) (𝓝 d) := by
  have hc : Real.cos (f 0) ≠ 0 := by
    rw [h0, Real.cos_zero]
    exact one_ne_zero
  have htan : HasDerivAt (fun v => Real.tan (f v)) d 0 := by
    have h1 := HasDerivAt.comp (x := 0) (Real.hasDerivAt_tan hc) hf
    rw [h0, Real.cos_zero, one_pow, div_one, one_mul] at h1
    exact h1
  have htan0 : HasDerivAt Real.tan 1 0 := by
    have h1 := Real.hasDerivAt_tan (x := 0) (by rw [Real.cos_zero]; exact one_ne_zero)
    rwa [Real.cos_zero, one_pow, div_one] at h1
  have hA := tendsto_div_of_hasDerivAt htan (by simp only [h0, Real.tan_zero])
  have hB := tendsto_div_of_hasDerivAt htan0 Real.tan_zero
  have hC := hA.div hB one_ne_zero
  rw [div_one] at hC
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact div_div_div_cancel_right₀ (Set.mem_Ioi.1 hv).ne' _ _

/-- The mean phase factor of the returns, `C(v) = E e^{-ivY}`, has the derivative `-i E Y` at zero. -/
theorem hasDerivAt_phaseFactor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Integrable Y μ) :
    HasDerivAt (fun v : ℝ => ∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ)
      (-(Complex.I * ((∫ ω, Y ω ∂μ : ℝ) : ℂ))) 0 := by
  have hYm : AEStronglyMeasurable Y μ := hY.aestronglyMeasurable
  have hFm : ∀ v : ℝ, AEStronglyMeasurable
      (fun ω => Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ)))) μ := fun v =>
    (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))).comp_aestronglyMeasurable hYm
  have hF'm : AEStronglyMeasurable (fun ω => Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ))) *
      (-(Complex.I * (Y ω : ℂ)))) μ :=
    (by fun_prop : Continuous fun y : ℝ => Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (y : ℂ))) *
      (-(Complex.I * (y : ℂ)))).comp_aestronglyMeasurable hYm
  have hint : Integrable (fun ω => Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ)))) μ := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
    exact integrable_const _
  have hbound : ∀ ω, ∀ v : ℝ, ‖Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) *
      (-(Complex.I * (Y ω : ℂ)))‖ ≤ |Y ω| := by
    intro ω v
    have h1 : ‖Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have h2 : ‖-(Complex.I * (Y ω : ℂ))‖ = |Y ω| := by
      simp
    rw [norm_mul, h1, one_mul, h2]
  have hdiff : ∀ ω, ∀ v : ℝ, HasDerivAt
      (fun v : ℝ => Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))))
      (Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) * (-(Complex.I * (Y ω : ℂ)))) v := by
    intro ω v
    have h1 : HasDerivAt (fun v : ℝ => -(Complex.I * (v : ℂ) * (Y ω : ℂ)))
        (-(Complex.I * (Y ω : ℂ))) v := by
      have h2 := ((hasDerivAt_id' v).ofReal_comp).mul_const (-(Complex.I * (Y ω : ℂ)))
      have e1 : (fun y : ℝ => (y : ℂ) * -(Complex.I * (Y ω : ℂ))) =
          (fun v : ℝ => -(Complex.I * (v : ℂ) * (Y ω : ℂ))) := by
        funext y
        ring
      rw [e1, Complex.ofReal_one, one_mul] at h2
      exact h2
    exact h1.cexp
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun v : ℝ => fun ω => Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))))
    (F' := fun v : ℝ => fun ω =>
      Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) * (-(Complex.I * (Y ω : ℂ))))
    (x₀ := 0) (bound := fun ω => |Y ω|) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hFm) hint hF'm
    (Filter.Eventually.of_forall fun ω v _ => hbound ω v) hY.abs
    (Filter.Eventually.of_forall fun ω v _ => hdiff ω v)).2
  convert h using 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [integral_neg, integral_const_mul]
  congr 2
  exact integral_complex_ofReal.symm

/-- The phase of the mean factor of the returns, `θ(v) = -arg E e^{-ivY}`, has the slope `E Y` at zero. -/
theorem hasDerivAt_neg_arg_charFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : MemLp Y 2 μ) :
    HasDerivAt
      (fun v : ℝ => -Complex.arg (∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ))
      (∫ ω, Y ω ∂μ) 0 := by
  have hC := hasDerivAt_phaseFactor μ Y (hY.integrable one_le_two)
  have hC0 : ∫ ω, Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ))) ∂μ = 1 := by
    simp
  have hslit : (∫ ω, Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ))) ∂μ) ∈
      Complex.slitPlane := by
    rw [hC0]
    exact Complex.one_mem_slitPlane
  have hlog := hC.clog_real hslit
  have him := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) Complex.imCLM.hasFDerivAt hlog
  have hneg := him.neg
  convert hneg using 1
  · funext v
    simp only [Pi.neg_apply, Function.comp_apply, Complex.imCLM_apply, Complex.log_im]
  · rw [hC0, div_one]
    simp

/-- **Rest energy.** Against the reference turn, whose phase is `v`: the ratio of the rest frequencies
tends to the mean reading. -/
theorem tendsto_rest_frequency_ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : MemLp Y 2 μ) :
    Tendsto
      (fun v : ℝ => -Complex.arg (∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ) / v)
      (𝓝[>] 0) (𝓝 (∫ ω, Y ω ∂μ)) := by
  refine tendsto_div_of_hasDerivAt (hasDerivAt_neg_arg_charFun μ Y hY) ?_
  simp

/-- **Inertia.** The ratio of the curvatures of the two dispersions, `cot v / cot θ(v)`, tends to the
mean reading. -/
theorem tendsto_curvature_ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : MemLp Y 2 μ) :
    Tendsto
      (fun v : ℝ =>
        Real.tan (-Complex.arg (∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ)) / Real.tan v)
      (𝓝[>] 0) (𝓝 (∫ ω, Y ω ∂μ)) := by
  refine tendsto_tan_div_tan_of_hasDerivAt (hasDerivAt_neg_arg_charFun μ Y hY) ?_
  simp

/-- **Source strength.** The pole between two ends on different returns: with `a n` the probability of
a return of `n` turns, of mean length `m`, and `b n`, `c n` the weights of the two ends on the returns of
`n` turns, `(1 - z) (∑ b z^n)(∑ c z^n) / (1 - ∑ a z^n)` tends to `(∑ b)(∑ c)/m` as `z` tends to one. -/
theorem tendsto_renewal_residue (a b c : ℕ → ℝ) (m : ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : HasSum a 1)
    (hm : 0 < m) (ham : HasSum (fun n : ℕ => (n : ℝ) * a n) m)
    (hb : Summable fun n => |b n|) (hc : Summable fun n => |c n|) :
    Tendsto
      (fun z : ℝ => (1 - z) * ((∑' n, b n * z ^ n) * (∑' n, c n * z ^ n)) / (1 - ∑' n, a n * z ^ n))
      (𝓝[<] 1) (𝓝 ((∑' n, b n) * (∑' n, c n) / m)) := by
  -- the two ends: Abel's theorem
  have hB : Tendsto (fun z : ℝ => ∑' n, b n * z ^ n) (𝓝[<] 1) (𝓝 (∑' n, b n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb.of_abs.hasSum.tendsto_sum_nat
  have hC : Tendsto (fun z : ℝ => ∑' n, c n * z ^ n) (𝓝[<] 1) (𝓝 (∑' n, c n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hc.of_abs.hasSum.tendsto_sum_nat
  -- `1 + z + ... + z^(n-1)` lies between `0` and `n` on `[0, 1]`
  have hgeom : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ n : ℕ, ∑ i ∈ range n, z ^ i ≤ n := by
    intro z hz0 hz1 n
    have h := Finset.sum_le_card_nsmul (range n) (fun i => z ^ i) 1
      (fun i _ => pow_le_one₀ hz0 hz1)
    simpa using h
  have hgeom0 : ∀ z : ℝ, 0 ≤ z → ∀ n : ℕ, 0 ≤ ∑ i ∈ range n, z ^ i := fun z hz0 n =>
    Finset.sum_nonneg fun i _ => pow_nonneg hz0 i
  -- the mean length: `∑ a_n (1 + z + ... + z^(n-1))` tends to `∑ n a_n = m`
  have hQ : Tendsto (fun z : ℝ => ∑' n, a n * ∑ i ∈ range n, z ^ i) (𝓝[<] 1) (𝓝 m) := by
    rw [← ham.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => (n : ℝ) * a n)
      ham.summable (fun n => ?_) ?_
    · have hcont : Continuous fun z : ℝ => a n * ∑ i ∈ range n, z ^ i := by fun_prop
      have h1 : Tendsto (fun z : ℝ => a n * ∑ i ∈ range n, z ^ i) (𝓝[<] 1)
          (𝓝 (a n * ∑ i ∈ range n, (1 : ℝ) ^ i)) :=
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      convert h1 using 2
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz n
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 n) (hgeom0 z hz.1.le n)),
        mul_comm (a n)]
      exact mul_le_mul_of_nonneg_right (hgeom z hz.1.le hz.2.le n) (ha0 n)
  -- `1 - ∑ a z^n = (1 - z) ∑ a_n (1 + z + ... + z^(n-1))`
  have hEq : ∀ z : ℝ, 0 ≤ z → z < 1 →
      1 - ∑' n, a n * z ^ n = (1 - z) * ∑' n, a n * ∑ i ∈ range n, z ^ i := by
    intro z hz0 hz1
    have hs1 : Summable fun n => a n * z ^ n :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (ha0 n) (pow_nonneg hz0 n))
        (fun n => mul_le_of_le_one_right (ha0 n) (pow_le_one₀ hz0 hz1.le)) ha.summable
    have h1 : 1 - ∑' n, a n * z ^ n = ∑' n, (a n - a n * z ^ n) := by
      rw [ha.summable.tsum_sub hs1, ha.tsum_eq]
    rw [h1, ← tsum_mul_left]
    exact tsum_congr fun n => by linear_combination (a n) * geom_sum_mul z n
  -- the limit
  have hlim := (hB.mul hC).div hQ hm.ne'
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  have h1z : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (ne_of_gt hz.2)
  simp only [Pi.div_apply]
  rw [hEq z hz.1.le hz.2, mul_div_mul_left _ _ h1z]

end Three

end ClosedDescription.Motion
