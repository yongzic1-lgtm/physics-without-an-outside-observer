import Mathlib
import ClosedDescription.Laws.Motion
import ClosedDescription.Return.Reading

/-!
# The sums over spins of the contact of the turn plane, for two systems in motion

Two systems in motion, each in the state `ρ = (1 + N)/4` with `N = α γ_h + ∑_j v_j γ_j` over the lines of
space, meet in the contact of the plane of the turn, `K = 8 (R₊ + R₋)`, once before and once after; its
left-chiral part is `K_L = 16 R₋`. With `b = 1 - v_A · v_B` and `a = α_A α_B` on each side the file shows:

* the traces of one state: `Tr ρ = 1`, `Tr(ρ γ_j) = v_j`, `Tr(ρ γ_h) = α` (`trace_rho`);
* on two systems `Tr[(ρ_A ⊗ ρ_B) 𝒱] = b = Tr[(ρ_A ⊗ ρ_B) 16 R_σ]` (`trace_pair_contactV`);
* on each chiral part `R_σ`, a projector of trace one, the pair reads `b`, and the two parts are joined
  through `H = γ_h ⊗ γ_h` with the weight `a`: `R_σ ρ R_σ = (b/16) R_σ`, `R₊ ρ R₋ = (a/16) R₊ H R₋`
  (`R_rho_R`). The proof rests on the vanishing of the total spin on a chiral part,
  `(γ_j ⊗ 1 + 1 ⊗ γ_j) 𝒱 (P_σ ⊗ P_σ) = 0` for the three lines of space (`spin_zero_a`, `spin_zero_b`,
  `spin_zero_c`), and on `𝒱 (1 ⊗ M) 𝒱 (P_σ ⊗ P_σ) = 0` for `M = γ_j` and `M = γ_j γ_l`
  (`spin_zero_middle`);
* **the sums over the spins**: `Tr(ρ_f K ρ_i K) = (b_i b_f + a_i a_f)/2` and `Tr(ρ_f K_L ρ_i K_L) = b_i b_f`
  (`spinSum_contactK`, `spinSum_contactKL`);
* with `α = 0` on one leg `a_i a_f = 0`, and the contact of the plane gives one half of the sum of its
  left-chiral part (`spinSum_massless_leg`); at rest on both sides both sums are one (`spinSum_at_rest`);
* these together (`contact_sums`).

The theorems carry the normalization `α² + |v|² = 1` of each state; the identities hold for every real `α`
and `v` (`trace_rho_one`, `R_rho_R_diag`, `R_rho_R_cross`, `spinSum_contactK_of`, `spinSum_contactKL_of`).

Thing: two systems in motion, before and after the contact of the plane of a turn.
Unknown: the sum over the spins of the squared contact.
Uses: `Motion` (`Frame` and its rules, `space`, `mem_space`, `direction`, `direction_trace`, `state`); `Reading`
(`chirality`, `chiralProj`, `omegaC`, `pairS`, `contactV`, `contactK`, `contactKL`, `contactR` and their rules,
with `contactK_eq_R`, `contactKL_eq`, `contactR_sq`, `trace_contactR`, `conj_contactR`); Mathlib.
Gives: `trace_rho` (1), `trace_pair_contactV` (2), `R_rho_R` (3), `spinSum_contactK`, `spinSum_contactKL` (4),
`spinSum_massless_leg` (5), `spinSum_at_rest` (6), `contact_sums` (7).
-/

namespace ClosedDescription.ContactSums

open scoped Kronecker

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ## The lines, the states, the sums -/

/-- Five pairwise different lines: `h` and `k` of the turn and `a`, `b`, `c`. -/
structure Lines (h k a b c : Fin 5) : Prop where
  hk : h ≠ k
  ha : h ≠ a
  hb : h ≠ b
  hc : h ≠ c
  ka : k ≠ a
  kb : k ≠ b
  kc : k ≠ c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

/-- The state of one system in motion, `ρ = (1 + N)/4` with `N = α γ_h + ∑_j v_j γ_j`. -/
noncomputable def rho (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • (1 + Motion.direction γ h k α v)

/-- The state of two systems in motion, `ρ_A ⊗ ρ_B`. -/
noncomputable def rhoPair (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (αA : ℝ) (vA : Fin 5 → ℝ)
    (αB : ℝ) (vB : Fin 5 → ℝ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  rho γ h k αA vA ⊗ₖ rho γ h k αB vB

/-- `b = 1 - v_A · v_B`, over the lines of space. -/
noncomputable def bOf (h k : Fin 5) (vA vB : Fin 5 → ℝ) : ℝ :=
  1 - ∑ j ∈ Motion.space h k, vA j * vB j

/-- `a = α_A α_B`. -/
noncomputable def aOf (αA αB : ℝ) : ℝ :=
  αA * αB

/-- The sum over the spins of the squared contact `A` between the initial state `ρi` and the final state
`ρf`: `Tr(ρf A ρi A)`. -/
noncomputable def spinSum (A ρf ρi : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : ℂ :=
  (ρf * A * ρi * A).trace

/-- The state `ρ` is the state of one system in motion of `Motion`. -/
theorem rho_eq_state (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) : rho γ h k α v = Motion.state γ h k α v :=
  rfl

/-- The lines of space are `a`, `b`, `c`. -/
theorem space_eq {h k a b c : Fin 5} (hl : Lines h k a b c) : Motion.space h k = {a, b, c} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Motion.mem_space]
    rcases hj with rfl | rfl | rfl
    · exact ⟨hl.ha.symm, hl.ka.symm⟩
    · exact ⟨hl.hb.symm, hl.kb.symm⟩
    · exact ⟨hl.hc.symm, hl.kc.symm⟩
  · have h3 : ({a, b, c} : Finset (Fin 5)).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hl.ab, hl.ac, hl.bc, rfl⟩
    have h2 : (Motion.space h k).card = 5 - 2 := by
      rw [Motion.space, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair_eq_two_iff.mpr hl.hk]
    omega

theorem sum_space {M : Type*} [AddCommMonoid M] {h k a b c : Fin 5} (hl : Lines h k a b c)
    (f : Fin 5 → M) : ∑ j ∈ Motion.space h k, f j = f a + f b + f c := by
  rw [space_eq hl, Finset.sum_insert (by simp [hl.ab, hl.ac]), Finset.sum_insert (by simp [hl.bc]),
    Finset.sum_singleton, add_assoc]

/-! ## One state -/

theorem trace_direction_mul_space (hγ : Motion.Frame γ) {h k j : Fin 5} (hj : j ∈ Motion.space h k)
    (α : ℝ) (v : Fin 5 → ℝ) : (Motion.direction γ h k α v * γ j).trace = 4 * (v j : ℂ) := by
  have hhj : h ≠ j := (Motion.mem_space.mp hj).1.symm
  rw [Motion.direction, add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum, smul_mul_assoc,
    Matrix.trace_smul, hγ.trace_mul, ite_eq_right hhj, smul_zero, zero_add,
    Finset.sum_eq_single j (fun i _ hij => by
      rw [smul_mul_assoc, Matrix.trace_smul, hγ.trace_mul, ite_eq_right hij, smul_zero])
      (fun hj' => absurd hj hj'),
    smul_mul_assoc, Matrix.trace_smul, hγ.trace_mul, ite_eq_left rfl, smul_eq_mul, mul_comm]

theorem trace_direction_mul_h (hγ : Motion.Frame γ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    (Motion.direction γ h k α v * γ h).trace = 4 * (α : ℂ) := by
  rw [Motion.direction, add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum, smul_mul_assoc,
    Matrix.trace_smul, hγ.trace_mul, ite_eq_left rfl, smul_eq_mul,
    Finset.sum_eq_zero (fun i hi => by
      rw [smul_mul_assoc, Matrix.trace_smul, hγ.trace_mul, ite_eq_right (Motion.mem_space.mp hi).1, smul_zero]),
    add_zero, mul_comm]

/-- `Tr ρ = 1`, for every `α` and `v`. -/
theorem trace_rho_one (hγ : Motion.Frame γ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    (rho γ h k α v).trace = 1 := by
  rw [rho, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Motion.direction_trace hγ, Fintype.card_fin,
    smul_eq_mul]
  norm_num

/-- `Tr(ρ γ_j) = v_j` on a line of space, for every `α` and `v`. -/
theorem trace_rho_mul_space (hγ : Motion.Frame γ) {h k j : Fin 5} (hj : j ∈ Motion.space h k) (α : ℝ)
    (v : Fin 5 → ℝ) : (rho γ h k α v * γ j).trace = (v j : ℂ) := by
  rw [rho, smul_mul_assoc, add_mul, one_mul, Matrix.trace_smul, Matrix.trace_add, hγ.trace_eq_zero,
    trace_direction_mul_space hγ hj, smul_eq_mul]
  ring

/-- `Tr(ρ γ_h) = α`, for every `α` and `v`. -/
theorem trace_rho_mul_h (hγ : Motion.Frame γ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ) :
    (rho γ h k α v * γ h).trace = (α : ℂ) := by
  rw [rho, smul_mul_assoc, add_mul, one_mul, Matrix.trace_smul, Matrix.trace_add, hγ.trace_eq_zero,
    trace_direction_mul_h hγ, smul_eq_mul]
  ring

/-- **The traces of one state**: `Tr ρ = 1`, `Tr(ρ γ_j) = v_j` on the lines of space,
`Tr(ρ γ_h) = α`. -/
theorem trace_rho (hγ : Motion.Frame γ) (h k : Fin 5) (α : ℝ) (v : Fin 5 → ℝ)
    (_hn : α ^ 2 + ∑ j ∈ Motion.space h k, v j ^ 2 = 1) :
    (rho γ h k α v).trace = 1 ∧
      (∀ j ∈ Motion.space h k, (rho γ h k α v * γ j).trace = (v j : ℂ)) ∧
      (rho γ h k α v * γ h).trace = (α : ℂ) :=
  ⟨trace_rho_one hγ h k α v, fun _ hj => trace_rho_mul_space hγ hj α v, trace_rho_mul_h hγ h k α v⟩

/-! ## Rules of the algebra of two systems -/

theorem kron_neg_right (A B : Matrix (Fin 4) (Fin 4) ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  rw [← neg_one_smul ℂ B, Matrix.kronecker_smul, neg_one_smul]

/-- `R X R`, with `R = (1/4) Q V` and `Q V = V Q`. -/
theorem sandwich_eq (R Q V X : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (hR : R = (1 / 4 : ℂ) • (Q * V)) (hQV : Q * V = V * Q) :
    R * X * R = (1 / 16 : ℂ) • (V * (Q * X * Q) * V) := by
  have e : (Q * V) * X * (Q * V) = V * (Q * X * Q) * V := by
    calc (Q * V) * X * (Q * V) = (V * Q) * X * (Q * V) := by rw [hQV]
      _ = V * (Q * X * Q) * V := by simp only [mul_assoc]
  rw [hR, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, e]
  norm_num

/-- `R X R'`, with `R = (1/4) Q V`, `R' = (1/4) Q' V` and `Q V = V Q`. -/
theorem sandwich_eq2 (R R' Q Q' V X : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (hR : R = (1 / 4 : ℂ) • (Q * V)) (hR' : R' = (1 / 4 : ℂ) • (Q' * V)) (hQV : Q * V = V * Q) :
    R * X * R' = (1 / 16 : ℂ) • (V * (Q * X * Q') * V) := by
  have e : (Q * V) * X * (Q' * V) = V * (Q * X * Q') * V := by
    rw [hQV]
    simp only [mul_assoc]
  rw [hR, hR', smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, e]
  norm_num

/-- The total spin vanishes on a chiral part, written for one line `x` of space with the two others `y`,
`z`: `(x ⊗ 1) E = -(1 ⊗ x) E` with `E = (1 - S)(P ⊗ P)`. -/
theorem spin_zero_of (x y z P : Matrix (Fin 4) (Fin 4) ℂ) (θ : ℂ)
    (S : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (hS : S = x ⊗ₖ x + y ⊗ₖ y + z ⊗ₖ z)
    (hxx : x * x = 1) (hxy : x * y * P = θ • (z * P)) (hxz : x * z * P = (-θ) • (y * P)) :
    (x ⊗ₖ 1) * ((1 - S) * (P ⊗ₖ P)) = -((1 ⊗ₖ x) * ((1 - S) * (P ⊗ₖ P))) := by
  have h1 : (x ⊗ₖ 1 + 1 ⊗ₖ x) * (1 - S) =
      -((x * y) ⊗ₖ y + (x * z) ⊗ₖ z + y ⊗ₖ (x * y) + z ⊗ₖ (x * z)) := by
    rw [hS]
    simp only [mul_sub, mul_one, add_mul, mul_add, Reading.kron_mul_kron, hxx, one_mul]
    abel
  have h2 : (x ⊗ₖ 1 + 1 ⊗ₖ x) * ((1 - S) * (P ⊗ₖ P)) = 0 := by
    rw [← mul_assoc, h1, neg_mul]
    simp only [add_mul, Reading.kron_mul_kron, hxy, hxz, Matrix.smul_kronecker, Matrix.kronecker_smul]
    module
  rw [add_mul] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- The vanishing of the total spin passes to a product of two anticommuting matrices. -/
theorem spin_zero_mul (E : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (M N : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : (M ⊗ₖ 1) * E = -((1 ⊗ₖ M) * E)) (hN : (N ⊗ₖ 1) * E = -((1 ⊗ₖ N) * E))
    (hMN : M * N = -(N * M)) :
    ((M * N) ⊗ₖ 1) * E = -((1 ⊗ₖ (M * N)) * E) := by
  have e1 : (M * N) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) = (M ⊗ₖ 1) * (N ⊗ₖ 1) := by
    simp only [Reading.kron_mul_kron, mul_one]
  have e2 : (M ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (1 ⊗ₖ N) = (1 ⊗ₖ N) * (M ⊗ₖ 1) := by
    simp only [Reading.kron_mul_kron, mul_one, one_mul]
  have e3 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ N) * (1 ⊗ₖ M) = 1 ⊗ₖ (N * M) := by
    simp only [Reading.kron_mul_kron, mul_one]
  calc ((M * N) ⊗ₖ 1) * E = (M ⊗ₖ 1) * ((N ⊗ₖ 1) * E) := by rw [e1, mul_assoc]
    _ = -((M ⊗ₖ 1) * (1 ⊗ₖ N) * E) := by rw [hN, mul_neg, mul_assoc]
    _ = -((1 ⊗ₖ N) * ((M ⊗ₖ 1) * E)) := by rw [e2, mul_assoc]
    _ = (1 ⊗ₖ N) * ((1 ⊗ₖ M) * E) := by rw [hM, mul_neg, neg_neg]
    _ = (1 ⊗ₖ (N * M)) * E := by rw [← mul_assoc, e3]
    _ = -((1 ⊗ₖ (M * N)) * E) := by rw [hMN, kron_neg_right, neg_mul, neg_neg]

/-- The middle of a chiral part: if the total spin of `M` vanishes and `∑_j γ_j M γ_j = -M`, then
`(1 - S)(1 ⊗ M) E = 0`. -/
theorem spin_zero_middle (x y z M : Matrix (Fin 4) (Fin 4) ℂ)
    (S E : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (hS : S = x ⊗ₖ x + y ⊗ₖ y + z ⊗ₖ z)
    (hx : (x ⊗ₖ 1) * E = -((1 ⊗ₖ x) * E)) (hy : (y ⊗ₖ 1) * E = -((1 ⊗ₖ y) * E))
    (hz : (z ⊗ₖ 1) * E = -((1 ⊗ₖ z) * E)) (hM : (M ⊗ₖ 1) * E = -((1 ⊗ₖ M) * E))
    (hsum : x * M * x + y * M * y + z * M * z = -M) :
    (1 - S) * ((1 ⊗ₖ M) * E) = 0 := by
  have step : ∀ w : Matrix (Fin 4) (Fin 4) ℂ, (w ⊗ₖ 1) * E = -((1 ⊗ₖ w) * E) →
      (w ⊗ₖ w) * ((M ⊗ₖ 1) * E) = (1 ⊗ₖ (w * M * w)) * E := by
    intro w hw
    have e1 : (w ⊗ₖ w) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ M) = (1 ⊗ₖ (w * M)) * (w ⊗ₖ 1) := by
      simp only [Reading.kron_mul_kron, mul_one, one_mul]
    have e2 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (w * M)) * (1 ⊗ₖ w) = 1 ⊗ₖ (w * M * w) := by
      simp only [Reading.kron_mul_kron, mul_one]
    rw [hM, mul_neg, ← mul_assoc, e1, mul_assoc, hw, mul_neg, neg_neg, ← mul_assoc, e2]
  have hSM : S * ((M ⊗ₖ 1) * E) = -((1 ⊗ₖ M) * E) := by
    rw [hS, add_mul, add_mul, step x hx, step y hy, step z hz, ← add_mul, ← add_mul,
      ← Matrix.kronecker_add, ← Matrix.kronecker_add, hsum, kron_neg_right, neg_mul]
  have hX : (1 ⊗ₖ M) * E = -((M ⊗ₖ 1) * E) := by rw [hM, neg_neg]
  rw [hX, mul_neg, neg_eq_zero, sub_mul, one_mul, hSM, hX, neg_neg, sub_self]

/-- From the total spin: `(x ⊗ y) E = -(1 ⊗ y x) E`. -/
theorem kron_mul_of_spin_zero (E : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (x y : Matrix (Fin 4) (Fin 4) ℂ)
    (hx : (x ⊗ₖ 1) * E = -((1 ⊗ₖ x) * E)) :
    (x ⊗ₖ y) * E = -((1 ⊗ₖ (y * x)) * E) := by
  have e1 : x ⊗ₖ y = ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ y) * (x ⊗ₖ 1) := by
    simp only [Reading.kron_mul_kron, one_mul, mul_one]
  have e2 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ y) * (1 ⊗ₖ x) = 1 ⊗ₖ (y * x) := by
    simp only [Reading.kron_mul_kron, mul_one]
  rw [e1, mul_assoc, hx, mul_neg, ← mul_assoc, e2]

/-- `∑_j γ_j (x y) γ_j = -(x y)` for three anticommuting matrices of square one. -/
theorem sum_conj_mul (x y z : Matrix (Fin 4) (Fin 4) ℂ) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hxy : x * y = -(y * x)) (hxz : x * z = -(z * x)) (hyz : y * z = -(z * y)) :
    x * (x * y) * x + y * (x * y) * y + z * (x * y) * z = -(x * y) := by
  have e1 : x * (x * y) * x = y * x := by rw [← mul_assoc, hx, one_mul]
  have e2 : y * (x * y) * y = y * x := by rw [mul_assoc, mul_assoc, hy, mul_one]
  have e3 : z * (x * y) * z = x * y := by
    have hzx : z * x = -(x * z) := by rw [hxz, neg_neg]
    calc z * (x * y) * z = (z * x) * (y * z) := by simp only [mul_assoc]
      _ = (x * z) * (z * y) := by rw [hzx, hyz, neg_mul_neg]
      _ = x * (z * z) * y := by simp only [mul_assoc]
      _ = x * y := by rw [hz, mul_one]
  have hyx : y * x = -(x * y) := by rw [hxy, neg_neg]
  rw [e1, e2, e3, hyx]
  abel

/-- The assembly of the diagonal: with the rules of a chiral part,
`V ((1 + n_A) ⊗ (1 + n_B)) E = 4 (1 - n_A · n_B) E`. -/
theorem sandwich_assembly (x y z : Matrix (Fin 4) (Fin 4) ℂ) (V E : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (pa pb pc qa qb qc : ℂ) (hE : V * E = (4 : ℂ) • E)
    (h1x : V * ((1 ⊗ₖ x) * E) = 0) (h1y : V * ((1 ⊗ₖ y) * E) = 0) (h1z : V * ((1 ⊗ₖ z) * E) = 0)
    (hx1 : V * ((x ⊗ₖ 1) * E) = 0) (hy1 : V * ((y ⊗ₖ 1) * E) = 0) (hz1 : V * ((z ⊗ₖ 1) * E) = 0)
    (hxx : V * ((x ⊗ₖ x) * E) = -((4 : ℂ) • E)) (hyy : V * ((y ⊗ₖ y) * E) = -((4 : ℂ) • E))
    (hzz : V * ((z ⊗ₖ z) * E) = -((4 : ℂ) • E))
    (hxy : V * ((x ⊗ₖ y) * E) = 0) (hxz : V * ((x ⊗ₖ z) * E) = 0) (hyx : V * ((y ⊗ₖ x) * E) = 0)
    (hyz : V * ((y ⊗ₖ z) * E) = 0) (hzx : V * ((z ⊗ₖ x) * E) = 0) (hzy : V * ((z ⊗ₖ y) * E) = 0) :
    V * (((1 + (pa • x + pb • y + pc • z)) ⊗ₖ (1 + (qa • x + qb • y + qc • z))) * E) =
      (4 * (1 - (pa * qa + pb * qb + pc * qc))) • E := by
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, hE, h1x, h1y, h1z,
    hx1, hy1, hz1, hxx, hyy, hzz, hxy, hxz, hyx, hyz, hzx, hzy, smul_zero, add_zero, zero_add, smul_neg]
  module

/-- The diagonal sandwich, abstractly: `R X R = (β/16) R`. -/
theorem diag_aux (R Q V X Y : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (β : ℂ)
    (hR : R = (1 / 4 : ℂ) • (Q * V)) (hQV : Q * V = V * Q)
    (hX : Q * X * Q = (1 / 16 : ℂ) • (Y * Q)) (hY : V * (Y * (V * Q)) = (4 * β) • (V * Q)) :
    R * X * R = (β / 16) • R := by
  have e : V * (Y * Q) * V = V * (Y * (V * Q)) := by rw [mul_assoc, mul_assoc, hQV]
  rw [sandwich_eq R Q V X hR hQV, hX, mul_smul_comm, smul_mul_assoc, smul_smul, e, hY, smul_smul, hR, hQV,
    smul_smul]
  congr 1
  ring

/-- The cross sandwich, abstractly: `R X R' = α (R H R')`. -/
theorem cross_aux (R R' Q Q' V X H : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (α : ℂ)
    (hR : R = (1 / 4 : ℂ) • (Q * V)) (hR' : R' = (1 / 4 : ℂ) • (Q' * V)) (hQV : Q * V = V * Q)
    (hX : Q * X * Q' = α • (Q * H * Q')) :
    R * X * R' = α • (R * H * R') := by
  rw [sandwich_eq2 R R' Q Q' V X hR hR' hQV, sandwich_eq2 R R' Q Q' V H hR hR' hQV, hX, mul_smul_comm,
    smul_mul_assoc, smul_comm]

/-- `Tr(ρf R ρi R) = b_i b_f` from the two diagonal sandwiches. -/
theorem trace_diag_aux (ρf ρi R : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (bi bf : ℂ)
    (hi : R * ρi * R = bi • R) (hf : R * ρf * R = bf • R) (hRR : R * R = R) (htr : R.trace = 1) :
    (ρf * R * ρi * R).trace = bi * bf := by
  have e1 : ρf * R * ρi * R = ρf * (R * ρi * R) := by simp only [mul_assoc]
  have e2 : (ρf * R).trace = bf := by
    calc (ρf * R).trace = (R * ρf).trace := Matrix.trace_mul_comm _ _
      _ = (R * R * ρf).trace := by rw [hRR]
      _ = (R * (R * ρf)).trace := by rw [mul_assoc]
      _ = (R * ρf * R).trace := Matrix.trace_mul_comm _ _
      _ = bf := by rw [hf, Matrix.trace_smul, htr, smul_eq_mul, mul_one]
  rw [e1, hi, mul_smul_comm, Matrix.trace_smul, e2, smul_eq_mul]

/-- `Tr(ρf R ρi R') = a_i a_f` from the two cross sandwiches. -/
theorem trace_cross_aux (ρf ρi Rs Rt H : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (ai af : ℂ)
    (hi : Rs * ρi * Rt = ai • (Rs * H * Rt)) (hf : Rt * ρf * Rs = af • (Rt * H * Rs))
    (hHRH : H * Rs * H = Rt) (hRR : Rt * Rt = Rt) (htr : Rt.trace = 1) :
    (ρf * Rs * ρi * Rt).trace = ai * af := by
  have e1 : ρf * Rs * ρi * Rt = ρf * (Rs * ρi * Rt) := by simp only [mul_assoc]
  have e2 : (ρf * (Rs * H * Rt)).trace = (Rt * ρf * Rs * H).trace := by
    calc (ρf * (Rs * H * Rt)).trace = (Rs * H * Rt * ρf).trace := Matrix.trace_mul_comm _ _
      _ = (Rs * H * (Rt * ρf)).trace := by rw [mul_assoc (Rs * H) Rt ρf]
      _ = (Rt * ρf * (Rs * H)).trace := Matrix.trace_mul_comm _ _
      _ = (Rt * ρf * Rs * H).trace := by rw [← mul_assoc (Rt * ρf) Rs H]
  have e3 : Rt * H * Rs * H = Rt * (H * Rs * H) := by simp only [mul_assoc]
  rw [e1, hi, mul_smul_comm, Matrix.trace_smul, e2, hf, smul_mul_assoc, Matrix.trace_smul, e3, hHRH, hRR,
    htr, smul_eq_mul, smul_eq_mul, mul_one]

/-! ## One system between two chiral projectors -/

theorem sandwich_same (P g n : Matrix (Fin 4) (Fin 4) ℂ) (r : ℂ) (hPP : P * P = P) (hPg : P * g * P = 0)
    (hPn : P * n = n * P) : P * (1 + (r • g + n)) * P = (1 + n) * P := by
  have e : P * (1 + (r • g + n)) * P = P * P + r • (P * g * P) + P * n * P := by
    simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    abel
  rw [e, hPP, hPg, smul_zero, add_zero, hPn, mul_assoc, hPP, add_mul, one_mul]

theorem sandwich_cross (P P' g n : Matrix (Fin 4) (Fin 4) ℂ) (r : ℂ) (hPP' : P * P' = 0)
    (hPg : P * g * P' = g * P') (hPn : P * n = n * P) : P * (1 + (r • g + n)) * P' = r • (g * P') := by
  have e : P * (1 + (r • g + n)) * P' = P * P' + r • (P * g * P') + P * n * P' := by
    simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    abel
  rw [e, hPP', hPg, hPn, mul_assoc, hPP', mul_zero, zero_add, add_zero]

/-- `ω_C = i Γ*`. -/
theorem omegaC_eq (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) :
    Reading.omegaC γ a b c = Complex.I • Reading.chirality γ h a b c := by
  rw [Reading.chirality_eq hγ hhb, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- `ω_C P_σ = i σ P_σ`. -/
theorem omegaC_mul_chiralProj (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Reading.omegaC γ a b c * Reading.chiralProj γ h a b c σ =
      (Complex.I * σ) • Reading.chiralProj γ h a b c σ := by
  rw [omegaC_eq hγ hhb, smul_mul_assoc, Reading.chirality_mul_chiralProj hγ hhb hab hac hbc σ hσ, smul_smul]

/-- On a chiral part a product of two lines of space is the third: `γ_a γ_b P_σ = i σ γ_c P_σ`. -/
theorem mul_mul_chiralProj_ab (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    γ a * γ b * Reading.chiralProj γ h a b c σ =
      (Complex.I * σ) • (γ c * Reading.chiralProj γ h a b c σ) := by
  rw [← Reading.omegaC_mul_c hγ a b c, Reading.omegaC_comm hγ hab hac hbc (j := c) (by simp), mul_assoc,
    omegaC_mul_chiralProj hγ hhb hab hac hbc σ hσ, mul_smul_comm]

theorem mul_mul_chiralProj_ba (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    γ b * γ a * Reading.chiralProj γ h a b c σ =
      (-(Complex.I * σ)) • (γ c * Reading.chiralProj γ h a b c σ) := by
  rw [hγ.anti hab.symm, neg_mul, mul_mul_chiralProj_ab hγ hhb hab hac hbc σ hσ, neg_smul]

theorem mul_mul_chiralProj_bc (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    γ b * γ c * Reading.chiralProj γ h a b c σ =
      (Complex.I * σ) • (γ a * Reading.chiralProj γ h a b c σ) := by
  rw [← Reading.omegaC_mul_a hγ hab hac, Reading.omegaC_comm hγ hab hac hbc (j := a) (by simp), mul_assoc,
    omegaC_mul_chiralProj hγ hhb hab hac hbc σ hσ, mul_smul_comm]

theorem mul_mul_chiralProj_cb (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    γ c * γ b * Reading.chiralProj γ h a b c σ =
      (-(Complex.I * σ)) • (γ a * Reading.chiralProj γ h a b c σ) := by
  rw [hγ.anti hbc.symm, neg_mul, mul_mul_chiralProj_bc hγ hhb hab hac hbc σ hσ, neg_smul]

theorem mul_mul_chiralProj_ac (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    γ a * γ c * Reading.chiralProj γ h a b c σ =
      (-(Complex.I * σ)) • (γ b * Reading.chiralProj γ h a b c σ) := by
  have e : γ a * γ c = -(Reading.omegaC γ a b c * γ b) := by rw [Reading.omegaC_mul_b hγ hbc, neg_neg]
  rw [e, neg_mul, Reading.omegaC_comm hγ hab hac hbc (j := b) (by simp), mul_assoc,
    omegaC_mul_chiralProj hγ hhb hab hac hbc σ hσ, mul_smul_comm, neg_smul]

theorem mul_mul_chiralProj_ca (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    γ c * γ a * Reading.chiralProj γ h a b c σ =
      (Complex.I * σ) • (γ b * Reading.chiralProj γ h a b c σ) := by
  rw [hγ.anti hac.symm, neg_mul, mul_mul_chiralProj_ac hγ hhb hab hac hbc σ hσ, neg_smul, neg_neg]

/-- `P_σ γ_h = γ_h P_{-σ}`. -/
theorem chiralProj_mul_h (hγ : Motion.Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (σ : ℝ) : Reading.chiralProj γ h a b c σ * γ h = γ h * Reading.chiralProj γ h a b c (-σ) := by
  rw [← Reading.conj_chiralProj hγ hhb hha hhb hhc σ, ← mul_assoc, ← mul_assoc, hγ.sq, one_mul]

theorem neg_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem neg_ne_self_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ¬(-σ = σ) := by
  rcases hσ with rfl | rfl <;> norm_num

/-- `P_σ γ_h P_σ = 0`. -/
theorem chiralProj_h_chiralProj (hγ : Motion.Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b)
    (hhc : h ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Reading.chiralProj γ h a b c σ * γ h * Reading.chiralProj γ h a b c σ = 0 := by
  rw [chiralProj_mul_h hγ hha hhb hhc σ, mul_assoc,
    Reading.chiralProj_mul hγ hhb hab hac hbc (-σ) σ (neg_sign hσ) hσ, ite_eq_right (neg_ne_self_sign hσ),
    mul_zero]

/-- `P_σ γ_h P_{-σ} = γ_h P_{-σ}`. -/
theorem chiralProj_h_chiralProj_neg (hγ : Motion.Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b)
    (hhc : h ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Reading.chiralProj γ h a b c σ * γ h * Reading.chiralProj γ h a b c (-σ) =
      γ h * Reading.chiralProj γ h a b c (-σ) := by
  rw [chiralProj_mul_h hγ hha hhb hhc σ, mul_assoc,
    Reading.chiralProj_mul hγ hhb hab hac hbc (-σ) (-σ) (neg_sign hσ) (neg_sign hσ), ite_eq_left rfl]

/-- `P_σ` commutes with every combination of the lines of space. -/
theorem chiralProj_comm_spaceSum (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (σ : ℝ)
    (v : Fin 5 → ℝ) :
    Reading.chiralProj γ h a b c σ * ∑ j ∈ Motion.space h k, (v j : ℂ) • γ j =
      (∑ j ∈ Motion.space h k, (v j : ℂ) • γ j) * Reading.chiralProj γ h a b c σ := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, smul_mul_assoc,
    Reading.chiralProj_comm_gamma hγ hl.hb hl.ab hl.ac hl.bc σ (j := j) (by rwa [space_eq hl] at hj)]

/-- `P_σ ρ P_σ = (1/4) (1 + n) P_σ`, `n = ∑_j v_j γ_j` over the lines of space. -/
theorem chiralProj_rho_chiralProj (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (α : ℝ) (v : Fin 5 → ℝ) :
    Reading.chiralProj γ h a b c σ * rho γ h k α v * Reading.chiralProj γ h a b c σ =
      (1 / 4 : ℂ) • ((1 + ((v a : ℂ) • γ a + (v b : ℂ) • γ b + (v c : ℂ) • γ c)) *
        Reading.chiralProj γ h a b c σ) := by
  rw [rho, mul_smul_comm, smul_mul_assoc, Motion.direction,
    sandwich_same _ _ _ _ (by rw [Reading.chiralProj_mul hγ hl.hb hl.ab hl.ac hl.bc σ σ hσ hσ, ite_eq_left rfl])
      (chiralProj_h_chiralProj hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc σ hσ)
      (chiralProj_comm_spaceSum hγ hl σ v), sum_space hl]

/-- `P_σ ρ P_{-σ} = (α/4) γ_h P_{-σ}`. -/
theorem chiralProj_rho_chiralProj_neg (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (α : ℝ) (v : Fin 5 → ℝ) :
    Reading.chiralProj γ h a b c σ * rho γ h k α v * Reading.chiralProj γ h a b c (-σ) =
      ((α : ℂ) / 4) • (γ h * Reading.chiralProj γ h a b c (-σ)) := by
  rw [rho, mul_smul_comm, smul_mul_assoc, Motion.direction,
    sandwich_cross _ _ _ _ _
      (by rw [Reading.chiralProj_mul hγ hl.hb hl.ab hl.ac hl.bc σ (-σ) hσ (neg_sign hσ),
        ite_eq_right (fun e => neg_ne_self_sign hσ e.symm)])
      (chiralProj_h_chiralProj_neg hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc σ hσ)
      (chiralProj_comm_spaceSum hγ hl σ v), smul_smul]
  congr 1
  ring

/-! ## The chiral parts on two systems -/

/-- `R_σ = (1/4) (P_σ ⊗ P_σ) 𝒱`. -/
theorem contactR_eq (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Reading.contactR γ h a b c σ = (1 / 4 : ℂ) •
      ((Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ) * Reading.contactV γ a b c) := by
  rw [Reading.contactR, Reading.contactK_eq_mul hγ hhb hab hac hbc, ← mul_assoc, mul_add, mul_one,
    Reading.chiralPair_mul_G hγ hhb hab hac hbc σ hσ, ← two_smul ℂ, smul_mul_assoc, smul_smul]
  norm_num

/-- `P_σ ⊗ P_σ` commutes with `𝒱`. -/
theorem chiralPair_comm_V (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) :
    (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ) * Reading.contactV γ a b c =
      Reading.contactV γ a b c * (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ) := by
  have hS : Commute (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)
      (Reading.pairS γ a b c) := by
    show _ * _ = _ * _
    unfold Reading.pairS
    simp only [mul_add, add_mul, Reading.kron_mul_kron,
      Reading.chiralProj_comm_gamma hγ hhb hab hac hbc σ (j := a) (by simp),
      Reading.chiralProj_comm_gamma hγ hhb hab hac hbc σ (j := b) (by simp),
      Reading.chiralProj_comm_gamma hγ hhb hab hac hbc σ (j := c) (by simp)]
  unfold Reading.contactV
  exact ((Commute.one_right _).sub_right hS).eq

/-- `𝒱 E = 4 E` with `E = 𝒱 (P_σ ⊗ P_σ)`, from `R_σ² = R_σ`. -/
theorem contactV_mul_E (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Reading.contactV γ a b c * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) =
      (4 : ℂ) • (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) := by
  have hR := contactR_eq hγ hhb hab hac hbc σ hσ
  have hQV := chiralPair_comm_V hγ hhb hab hac hbc σ
  have hQQ := Reading.chiralPair_sq hγ hhb hab hac hbc σ hσ
  have hRR := Reading.contactR_sq hγ hhb hab hac hbc σ hσ
  set Q := Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ with hQdef
  set V := Reading.contactV γ a b c with hVdef
  rw [hR, hQV, smul_mul_smul_comm] at hRR
  have e : V * Q * (V * Q) = V * (V * Q) := by
    calc V * Q * (V * Q) = V * (Q * V) * Q := by simp only [mul_assoc]
      _ = V * (V * Q) * Q := by rw [hQV]
      _ = V * (V * (Q * Q)) := by simp only [mul_assoc]
      _ = V * (V * Q) := by rw [hQQ]
  rw [e] at hRR
  calc V * (V * Q) = (16 : ℂ) • (((1 / 4 : ℂ) * (1 / 4 : ℂ)) • (V * (V * Q))) := by
        rw [smul_smul]; norm_num
    _ = (16 : ℂ) • ((1 / 4 : ℂ) • (V * Q)) := by rw [hRR]
    _ = (4 : ℂ) • (V * Q) := by rw [smul_smul]; norm_num

/-- The total spin vanishes on a chiral part: the line `a`. -/
theorem spin_zero_a (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (γ a ⊗ₖ 1) * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) =
      -((1 ⊗ₖ γ a) * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ))) :=
  spin_zero_of (γ a) (γ b) (γ c) (Reading.chiralProj γ h a b c σ) (Complex.I * σ) (Reading.pairS γ a b c) rfl
    (hγ.sq a) (mul_mul_chiralProj_ab hγ hhb hab hac hbc σ hσ) (mul_mul_chiralProj_ac hγ hhb hab hac hbc σ hσ)

/-- The total spin vanishes on a chiral part: the line `b`. -/
theorem spin_zero_b (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (γ b ⊗ₖ 1) * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) =
      -((1 ⊗ₖ γ b) * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ))) :=
  spin_zero_of (γ b) (γ a) (γ c) (Reading.chiralProj γ h a b c σ) (-(Complex.I * σ)) (Reading.pairS γ a b c)
    (by unfold Reading.pairS; abel) (hγ.sq b) (mul_mul_chiralProj_ba hγ hhb hab hac hbc σ hσ)
    (by rw [neg_neg]; exact mul_mul_chiralProj_bc hγ hhb hab hac hbc σ hσ)

/-- The total spin vanishes on a chiral part: the line `c`. -/
theorem spin_zero_c (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (γ c ⊗ₖ 1) * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) =
      -((1 ⊗ₖ γ c) * (Reading.contactV γ a b c *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ))) :=
  spin_zero_of (γ c) (γ a) (γ b) (Reading.chiralProj γ h a b c σ) (Complex.I * σ) (Reading.pairS γ a b c)
    (by unfold Reading.pairS; abel) (hγ.sq c) (mul_mul_chiralProj_ca hγ hhb hab hac hbc σ hσ)
    (mul_mul_chiralProj_cb hγ hhb hab hac hbc σ hσ)

/-- `𝒱 ((1 + n_A) ⊗ (1 + n_B)) E = 4 (1 - n_A · n_B) E` with `E = 𝒱 (P_σ ⊗ P_σ)`. -/
theorem diag_core (hγ : Motion.Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (pa pb pc qa qb qc : ℂ) :
    Reading.contactV γ a b c *
      (((1 + (pa • γ a + pb • γ b + pc • γ c)) ⊗ₖ (1 + (qa • γ a + qb • γ b + qc • γ c))) *
      (Reading.contactV γ a b c * (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ))) =
    (4 * (1 - (pa * qa + pb * qb + pc * qc))) •
      (Reading.contactV γ a b c * (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) := by
  have Za := spin_zero_a hγ hhb hab hac hbc σ hσ
  have Zb := spin_zero_b hγ hhb hab hac hbc σ hσ
  have Zc := spin_zero_c hγ hhb hab hac hbc σ hσ
  set E := Reading.contactV γ a b c * (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)
    with hEdef
  have hE : Reading.contactV γ a b c * E = (4 : ℂ) • E := contactV_mul_E hγ hhb hab hac hbc σ hσ
  have mid : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (M ⊗ₖ 1) * E = -((1 ⊗ₖ M) * E) →
      γ a * M * γ a + γ b * M * γ b + γ c * M * γ c = -M →
      Reading.contactV γ a b c * ((1 ⊗ₖ M) * E) = 0 :=
    fun M hM hs => spin_zero_middle (γ a) (γ b) (γ c) M (Reading.pairS γ a b c) E rfl Za Zb Zc hM hs
  have ab' : γ a * γ b = -(γ b * γ a) := hγ.anti hab
  have ac' : γ a * γ c = -(γ c * γ a) := hγ.anti hac
  have bc' : γ b * γ c = -(γ c * γ b) := hγ.anti hbc
  have ba' : γ b * γ a = -(γ a * γ b) := hγ.anti hab.symm
  have ca' : γ c * γ a = -(γ a * γ c) := hγ.anti hac.symm
  have cb' : γ c * γ b = -(γ b * γ c) := hγ.anti hbc.symm
  -- the middle for the single lines
  have m1a : Reading.contactV γ a b c * ((1 ⊗ₖ γ a) * E) = 0 := mid (γ a) Za (by
    rw [hγ.sq a, one_mul, hγ.conj_ne hab.symm, hγ.conj_ne hac.symm]; abel)
  have m1b : Reading.contactV γ a b c * ((1 ⊗ₖ γ b) * E) = 0 := mid (γ b) Zb (by
    rw [hγ.conj_ne hab, hγ.sq b, one_mul, hγ.conj_ne hbc.symm]; abel)
  have m1c : Reading.contactV γ a b c * ((1 ⊗ₖ γ c) * E) = 0 := mid (γ c) Zc (by
    rw [hγ.conj_ne hac, hγ.conj_ne hbc, hγ.sq c, one_mul]; abel)
  -- the middle for the products of two lines
  have mab : Reading.contactV γ a b c * ((1 ⊗ₖ (γ a * γ b)) * E) = 0 :=
    mid _ (spin_zero_mul E _ _ Za Zb ab')
      (sum_conj_mul (γ a) (γ b) (γ c) (hγ.sq a) (hγ.sq b) (hγ.sq c) ab' ac' bc')
  have mba : Reading.contactV γ a b c * ((1 ⊗ₖ (γ b * γ a)) * E) = 0 := by
    refine mid _ (spin_zero_mul E _ _ Zb Za ba') ?_
    have := sum_conj_mul (γ b) (γ a) (γ c) (hγ.sq b) (hγ.sq a) (hγ.sq c) ba' bc' ac'
    rw [← this]; abel
  have mac : Reading.contactV γ a b c * ((1 ⊗ₖ (γ a * γ c)) * E) = 0 := by
    refine mid _ (spin_zero_mul E _ _ Za Zc ac') ?_
    have := sum_conj_mul (γ a) (γ c) (γ b) (hγ.sq a) (hγ.sq c) (hγ.sq b) ac' ab' cb'
    rw [← this]; abel
  have mca : Reading.contactV γ a b c * ((1 ⊗ₖ (γ c * γ a)) * E) = 0 := by
    refine mid _ (spin_zero_mul E _ _ Zc Za ca') ?_
    have := sum_conj_mul (γ c) (γ a) (γ b) (hγ.sq c) (hγ.sq a) (hγ.sq b) ca' cb' ab'
    rw [← this]; abel
  have mbc : Reading.contactV γ a b c * ((1 ⊗ₖ (γ b * γ c)) * E) = 0 := by
    refine mid _ (spin_zero_mul E _ _ Zb Zc bc') ?_
    have := sum_conj_mul (γ b) (γ c) (γ a) (hγ.sq b) (hγ.sq c) (hγ.sq a) bc' ba' ca'
    rw [← this]; abel
  have mcb : Reading.contactV γ a b c * ((1 ⊗ₖ (γ c * γ b)) * E) = 0 := by
    refine mid _ (spin_zero_mul E _ _ Zc Zb cb') ?_
    have := sum_conj_mul (γ c) (γ b) (γ a) (hγ.sq c) (hγ.sq b) (hγ.sq a) cb' ca' ba'
    rw [← this]; abel
  -- the terms of the assembly
  have pair : ∀ x y : Matrix (Fin 4) (Fin 4) ℂ, (x ⊗ₖ 1) * E = -((1 ⊗ₖ x) * E) →
      Reading.contactV γ a b c * ((x ⊗ₖ y) * E) = -(Reading.contactV γ a b c * ((1 ⊗ₖ (y * x)) * E)) :=
    fun x y hx => by rw [kron_mul_of_spin_zero E x y hx, mul_neg]
  have single : ∀ x : Matrix (Fin 4) (Fin 4) ℂ, (x ⊗ₖ 1) * E = -((1 ⊗ₖ x) * E) →
      Reading.contactV γ a b c * ((1 ⊗ₖ x) * E) = 0 →
      Reading.contactV γ a b c * ((x ⊗ₖ 1) * E) = 0 :=
    fun x hx h0 => by rw [hx, mul_neg, h0, neg_zero]
  have diag : ∀ x : Matrix (Fin 4) (Fin 4) ℂ, (x ⊗ₖ 1) * E = -((1 ⊗ₖ x) * E) → x * x = 1 →
      Reading.contactV γ a b c * ((x ⊗ₖ x) * E) = -((4 : ℂ) • E) :=
    fun x hx hxx => by rw [pair x x hx, hxx, Matrix.one_kronecker_one, one_mul, hE]
  exact sandwich_assembly (γ a) (γ b) (γ c) (Reading.contactV γ a b c) E pa pb pc qa qb qc hE m1a m1b m1c
    (single _ Za m1a) (single _ Zb m1b) (single _ Zc m1c)
    (diag _ Za (hγ.sq a)) (diag _ Zb (hγ.sq b)) (diag _ Zc (hγ.sq c))
    (by rw [pair _ _ Za, mba, neg_zero]) (by rw [pair _ _ Za, mca, neg_zero])
    (by rw [pair _ _ Zb, mab, neg_zero]) (by rw [pair _ _ Zb, mcb, neg_zero])
    (by rw [pair _ _ Zc, mac, neg_zero]) (by rw [pair _ _ Zc, mbc, neg_zero])

/-! ## The sandwiches of the chiral parts -/

/-- `(P_σ ⊗ P_σ) (ρ_A ⊗ ρ_B) (P_σ ⊗ P_σ) = (1/16) ((1 + n_A) ⊗ (1 + n_B)) (P_σ ⊗ P_σ)`. -/
theorem chiralPair_rhoPair_chiralPair (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ) :
    (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ) * rhoPair γ h k αA vA αB vB *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ) =
      (1 / 16 : ℂ) • (((1 + ((vA a : ℂ) • γ a + (vA b : ℂ) • γ b + (vA c : ℂ) • γ c)) ⊗ₖ
        (1 + ((vB a : ℂ) • γ a + (vB b : ℂ) • γ b + (vB c : ℂ) • γ c))) *
        (Reading.chiralProj γ h a b c σ ⊗ₖ Reading.chiralProj γ h a b c σ)) := by
  unfold rhoPair
  rw [Reading.kron_mul_kron, Reading.kron_mul_kron, chiralProj_rho_chiralProj hγ hl σ hσ αA vA,
    chiralProj_rho_chiralProj hγ hl σ hσ αB vB, Reading.kron_smul_smul, Reading.kron_mul_kron]
  norm_num

/-- **`R_σ ρ R_σ = (b/16) R_σ`**, for every `α` and `v`. -/
theorem R_rho_R_diag (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ) :
    Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c σ =
      ((bOf h k vA vB / 16 : ℝ) : ℂ) • Reading.contactR γ h a b c σ := by
  rw [diag_aux _ _ _ _ _ (1 - ((vA a : ℂ) * vB a + (vA b : ℂ) * vB b + (vA c : ℂ) * vB c))
    (contactR_eq hγ hl.hb hl.ab hl.ac hl.bc σ hσ) (chiralPair_comm_V hγ hl.hb hl.ab hl.ac hl.bc σ)
    (chiralPair_rhoPair_chiralPair hγ hl σ hσ αA vA αB vB)
    (diag_core hγ hl.hb hl.ab hl.ac hl.bc σ hσ _ _ _ _ _ _)]
  congr 1
  rw [bOf, sum_space hl]
  push_cast
  ring

/-- **`R_σ ρ R_{-σ} = (a/16) R_σ H R_{-σ}`**, `H = γ_h ⊗ γ_h`, for every `α` and `v`. -/
theorem R_rho_R_cross (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ) :
    Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c (-σ) =
      ((aOf αA αB / 16 : ℝ) : ℂ) •
        (Reading.contactR γ h a b c σ * (γ h ⊗ₖ γ h) * Reading.contactR γ h a b c (-σ)) := by
  refine cross_aux _ _ _ _ _ _ _ _ (contactR_eq hγ hl.hb hl.ab hl.ac hl.bc σ hσ)
    (contactR_eq hγ hl.hb hl.ab hl.ac hl.bc (-σ) (neg_sign hσ))
    (chiralPair_comm_V hγ hl.hb hl.ab hl.ac hl.bc σ) ?_
  unfold rhoPair
  rw [Reading.kron_mul_kron, Reading.kron_mul_kron, Reading.kron_mul_kron, Reading.kron_mul_kron,
    chiralProj_rho_chiralProj_neg hγ hl σ hσ αA vA, chiralProj_rho_chiralProj_neg hγ hl σ hσ αB vB,
    chiralProj_h_chiralProj_neg hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc σ hσ, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]
  congr 1
  rw [aOf]
  push_cast
  ring

/-- **The chiral parts read the pair**: `R_σ ρ R_σ = (b/16) R_σ` for `σ = ±1`, and
`R₊ ρ R₋ = (a/16) R₊ H R₋`. -/
theorem R_rho_R (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (αA : ℝ)
    (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (_hA : αA ^ 2 + ∑ j ∈ Motion.space h k, vA j ^ 2 = 1)
    (_hB : αB ^ 2 + ∑ j ∈ Motion.space h k, vB j ^ 2 = 1) :
    (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c σ =
        ((bOf h k vA vB / 16 : ℝ) : ℂ) • Reading.contactR γ h a b c σ) ∧
    Reading.contactR γ h a b c 1 * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c (-1) =
      ((aOf αA αB / 16 : ℝ) : ℂ) •
        (Reading.contactR γ h a b c 1 * (γ h ⊗ₖ γ h) * Reading.contactR γ h a b c (-1)) :=
  ⟨fun σ hσ => R_rho_R_diag hγ hl σ hσ αA vA αB vB, R_rho_R_cross hγ hl 1 (Or.inl rfl) αA vA αB vB⟩

/-! ## The traces against the vector contact and the chiral parts -/

/-- `Tr[(ρ_A ⊗ ρ_B) R_σ] = b/16`, for every `α` and `v`. -/
theorem trace_rhoPair_mul_R (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ) :
    (rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c σ).trace = ((bOf h k vA vB / 16 : ℝ) : ℂ) := by
  calc (rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c σ).trace
      = (Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB).trace := Matrix.trace_mul_comm _ _
    _ = (Reading.contactR γ h a b c σ * Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB).trace := by
        rw [Reading.contactR_sq hγ hl.hb hl.ab hl.ac hl.bc σ hσ]
    _ = (Reading.contactR γ h a b c σ * (Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB)).trace := by
        rw [mul_assoc]
    _ = (Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c σ).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((bOf h k vA vB / 16 : ℝ) : ℂ) := by
        rw [R_rho_R_diag hγ hl σ hσ αA vA αB vB, Matrix.trace_smul,
          Reading.trace_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc σ hσ, smul_eq_mul, mul_one]

/-- `Tr[(ρ_A ⊗ ρ_B) 𝒱] = b`, for every `α` and `v`. -/
theorem trace_rhoPair_mul_contactV (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (αA : ℝ)
    (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ) :
    (rhoPair γ h k αA vA αB vB * Reading.contactV γ a b c).trace = (bOf h k vA vB : ℂ) := by
  have hmem : ∀ j ∈ ({a, b, c} : Finset (Fin 5)), j ∈ Motion.space h k := fun j hj => by rwa [space_eq hl]
  unfold rhoPair Reading.contactV Reading.pairS
  simp only [mul_sub, mul_one, mul_add, Reading.kron_mul_kron, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_kronecker, trace_rho_one hγ, trace_rho_mul_space hγ (hmem a (by simp)),
    trace_rho_mul_space hγ (hmem b (by simp)), trace_rho_mul_space hγ (hmem c (by simp))]
  rw [bOf, sum_space hl]
  push_cast
  ring

/-- **The traces of the pair against the contacts**: `Tr[(ρ_A ⊗ ρ_B) 𝒱] = b`, and
`Tr[(ρ_A ⊗ ρ_B) 16 R_σ] = b` for `σ = ±1`. -/
theorem trace_pair_contactV (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) (αA : ℝ)
    (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (_hA : αA ^ 2 + ∑ j ∈ Motion.space h k, vA j ^ 2 = 1)
    (_hB : αB ^ 2 + ∑ j ∈ Motion.space h k, vB j ^ 2 = 1) :
    (rhoPair γ h k αA vA αB vB * Reading.contactV γ a b c).trace = (bOf h k vA vB : ℂ) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (rhoPair γ h k αA vA αB vB * ((16 : ℂ) • Reading.contactR γ h a b c σ)).trace =
          (bOf h k vA vB : ℂ) := by
  refine ⟨trace_rhoPair_mul_contactV hγ hl αA vA αB vB, fun σ hσ => ?_⟩
  rw [mul_smul_comm, Matrix.trace_smul, trace_rhoPair_mul_R hγ hl σ hσ αA vA αB vB, smul_eq_mul]
  push_cast
  ring

/-! ## The sums over the spins -/

/-- `Tr(ρ_f K ρ_i K) = (b_i b_f + a_i a_f)/2`, for every `α` and `v`. -/
theorem spinSum_contactK_of (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (αA' : ℝ) (vA' : Fin 5 → ℝ) (αB' : ℝ) (vB' : Fin 5 → ℝ) :
    spinSum (Reading.contactK γ a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
      (((bOf h k vA vB * bOf h k vA' vB' + aOf αA αB * aOf αA' αB') / 2 : ℝ) : ℂ) := by
  have hHp : (γ h ⊗ₖ γ h) * Reading.contactR γ h a b c 1 * (γ h ⊗ₖ γ h) =
      Reading.contactR γ h a b c (-1) :=
    Reading.conj_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc 1
  have hHm : (γ h ⊗ₖ γ h) * Reading.contactR γ h a b c (-1) * (γ h ⊗ₖ γ h) =
      Reading.contactR γ h a b c 1 := by
    have := Reading.conj_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc (-1)
    rwa [neg_neg] at this
  have crossm : ∀ (α₁ : ℝ) (v₁ : Fin 5 → ℝ) (α₂ : ℝ) (v₂ : Fin 5 → ℝ),
      Reading.contactR γ h a b c (-1) * rhoPair γ h k α₁ v₁ α₂ v₂ * Reading.contactR γ h a b c 1 =
        ((aOf α₁ α₂ / 16 : ℝ) : ℂ) •
          (Reading.contactR γ h a b c (-1) * (γ h ⊗ₖ γ h) * Reading.contactR γ h a b c 1) := by
    intro α₁ v₁ α₂ v₂
    have := R_rho_R_cross hγ hl (-1) (Or.inr rfl) α₁ v₁ α₂ v₂
    rwa [neg_neg] at this
  have tpp := trace_diag_aux (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB)
    (Reading.contactR γ h a b c 1) _ _ (R_rho_R_diag hγ hl 1 (Or.inl rfl) αA vA αB vB)
    (R_rho_R_diag hγ hl 1 (Or.inl rfl) αA' vA' αB' vB')
    (Reading.contactR_sq hγ hl.hb hl.ab hl.ac hl.bc 1 (Or.inl rfl))
    (Reading.trace_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc 1 (Or.inl rfl))
  have tmm := trace_diag_aux (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB)
    (Reading.contactR γ h a b c (-1)) _ _ (R_rho_R_diag hγ hl (-1) (Or.inr rfl) αA vA αB vB)
    (R_rho_R_diag hγ hl (-1) (Or.inr rfl) αA' vA' αB' vB')
    (Reading.contactR_sq hγ hl.hb hl.ab hl.ac hl.bc (-1) (Or.inr rfl))
    (Reading.trace_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc (-1) (Or.inr rfl))
  have tpm := trace_cross_aux (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB)
    (Reading.contactR γ h a b c 1) (Reading.contactR γ h a b c (-1)) (γ h ⊗ₖ γ h) _ _
    (R_rho_R_cross hγ hl 1 (Or.inl rfl) αA vA αB vB) (crossm αA' vA' αB' vB') hHp
    (Reading.contactR_sq hγ hl.hb hl.ab hl.ac hl.bc (-1) (Or.inr rfl))
    (Reading.trace_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc (-1) (Or.inr rfl))
  have tmp := trace_cross_aux (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB)
    (Reading.contactR γ h a b c (-1)) (Reading.contactR γ h a b c 1) (γ h ⊗ₖ γ h) _ _
    (crossm αA vA αB vB) (R_rho_R_cross hγ hl 1 (Or.inl rfl) αA' vA' αB' vB') hHm
    (Reading.contactR_sq hγ hl.hb hl.ab hl.ac hl.bc 1 (Or.inl rfl))
    (Reading.trace_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc 1 (Or.inl rfl))
  have e : ∀ X Y Rp Rm : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      X * ((8 : ℂ) • (Rp + Rm)) * Y * ((8 : ℂ) • (Rp + Rm)) =
        (64 : ℂ) • (X * Rp * Y * Rp + X * Rp * Y * Rm + X * Rm * Y * Rp + X * Rm * Y * Rm) := by
    intro X Y Rp Rm
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    module
  rw [spinSum, Reading.contactK_eq_R hγ hl.hb hl.ab hl.ac hl.bc, e, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, tpp, tpm, tmp, tmm, smul_eq_mul]
  push_cast
  ring

/-- `Tr(ρ_f K_L ρ_i K_L) = b_i b_f`, for every `α` and `v`. -/
theorem spinSum_contactKL_of (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (αA' : ℝ) (vA' : Fin 5 → ℝ) (αB' : ℝ) (vB' : Fin 5 → ℝ) :
    spinSum (Reading.contactKL γ h a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
      ((bOf h k vA vB * bOf h k vA' vB' : ℝ) : ℂ) := by
  have tmm := trace_diag_aux (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB)
    (Reading.contactR γ h a b c (-1)) _ _ (R_rho_R_diag hγ hl (-1) (Or.inr rfl) αA vA αB vB)
    (R_rho_R_diag hγ hl (-1) (Or.inr rfl) αA' vA' αB' vB')
    (Reading.contactR_sq hγ hl.hb hl.ab hl.ac hl.bc (-1) (Or.inr rfl))
    (Reading.trace_contactR hγ hl.ha hl.hb hl.hc hl.ab hl.ac hl.bc (-1) (Or.inr rfl))
  have e : ∀ X Y R : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      X * ((16 : ℂ) • R) * Y * ((16 : ℂ) • R) = (256 : ℂ) • (X * R * Y * R) := by
    intro X Y R
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
  rw [spinSum, Reading.contactKL_eq hγ hl.hb hl.ab hl.ac hl.bc, e, Matrix.trace_smul, tmm, smul_eq_mul]
  push_cast
  ring

/-- **The sum over the spins of the contact of the plane.** For two systems in motion before (`A`, `B`) and
after (`A'`, `B'`) the contact: `Tr(ρ_f K ρ_i K) = (b_i b_f + a_i a_f)/2`. -/
theorem spinSum_contactK (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (αA' : ℝ) (vA' : Fin 5 → ℝ) (αB' : ℝ) (vB' : Fin 5 → ℝ)
    (_hA : αA ^ 2 + ∑ j ∈ Motion.space h k, vA j ^ 2 = 1)
    (_hB : αB ^ 2 + ∑ j ∈ Motion.space h k, vB j ^ 2 = 1)
    (_hA' : αA' ^ 2 + ∑ j ∈ Motion.space h k, vA' j ^ 2 = 1)
    (_hB' : αB' ^ 2 + ∑ j ∈ Motion.space h k, vB' j ^ 2 = 1) :
    spinSum (Reading.contactK γ a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
      (((bOf h k vA vB * bOf h k vA' vB' + aOf αA αB * aOf αA' αB') / 2 : ℝ) : ℂ) :=
  spinSum_contactK_of hγ hl αA vA αB vB αA' vA' αB' vB'

/-- **The sum over the spins of the left-chiral contact**: `Tr(ρ_f K_L ρ_i K_L) = b_i b_f`. -/
theorem spinSum_contactKL (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (αA' : ℝ) (vA' : Fin 5 → ℝ) (αB' : ℝ) (vB' : Fin 5 → ℝ)
    (_hA : αA ^ 2 + ∑ j ∈ Motion.space h k, vA j ^ 2 = 1)
    (_hB : αB ^ 2 + ∑ j ∈ Motion.space h k, vB j ^ 2 = 1)
    (_hA' : αA' ^ 2 + ∑ j ∈ Motion.space h k, vA' j ^ 2 = 1)
    (_hB' : αB' ^ 2 + ∑ j ∈ Motion.space h k, vB' j ^ 2 = 1) :
    spinSum (Reading.contactKL γ h a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
      ((bOf h k vA vB * bOf h k vA' vB' : ℝ) : ℂ) :=
  spinSum_contactKL_of hγ hl αA vA αB vB αA' vA' αB' vB'

/-! ## One massless leg, and the control at rest -/

/-- **One massless leg.** With `α = 0` on one leg: `a_i a_f = 0`, and the sum of the contact of the plane is one
half of the sum of its left-chiral part. -/
theorem spinSum_massless_leg (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (αA' : ℝ) (vA' : Fin 5 → ℝ) (αB' : ℝ) (vB' : Fin 5 → ℝ)
    (_hA : αA ^ 2 + ∑ j ∈ Motion.space h k, vA j ^ 2 = 1)
    (_hB : αB ^ 2 + ∑ j ∈ Motion.space h k, vB j ^ 2 = 1)
    (_hA' : αA' ^ 2 + ∑ j ∈ Motion.space h k, vA' j ^ 2 = 1)
    (_hB' : αB' ^ 2 + ∑ j ∈ Motion.space h k, vB' j ^ 2 = 1)
    (h0 : αA = 0 ∨ αB = 0 ∨ αA' = 0 ∨ αB' = 0) :
    aOf αA αB * aOf αA' αB' = 0 ∧
      spinSum (Reading.contactK γ a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
        (1 / 2 : ℂ) *
          spinSum (Reading.contactKL γ h a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) := by
  have ha : aOf αA αB * aOf αA' αB' = 0 := by
    unfold aOf
    rcases h0 with e | e | e | e <;> simp [e]
  refine ⟨ha, ?_⟩
  rw [spinSum_contactK_of hγ hl, spinSum_contactKL_of hγ hl, ha]
  push_cast
  ring

/-- **At rest.** The control: at rest on both sides (`α = 1`, `v = 0` for the four states) both sums are
one, so that their ratio is one and not one half. -/
theorem spinSum_at_rest (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c) :
    spinSum (Reading.contactK γ a b c) (rhoPair γ h k 1 0 1 0) (rhoPair γ h k 1 0 1 0) = 1 ∧
      spinSum (Reading.contactKL γ h a b c) (rhoPair γ h k 1 0 1 0) (rhoPair γ h k 1 0 1 0) = 1 := by
  constructor
  · rw [spinSum_contactK_of hγ hl]
    norm_num [bOf, aOf]
  · rw [spinSum_contactKL_of hγ hl]
    norm_num [bOf]

/-! ## All together -/

/-- **The sums over spins of the contact of the plane.** The sandwiches of the chiral parts, the sums over
the spins, and one massless leg, for two systems in motion before and after the contact of the plane of a
turn. -/
theorem contact_sums (hγ : Motion.Frame γ) {h k a b c : Fin 5} (hl : Lines h k a b c)
    (αA : ℝ) (vA : Fin 5 → ℝ) (αB : ℝ) (vB : Fin 5 → ℝ)
    (αA' : ℝ) (vA' : Fin 5 → ℝ) (αB' : ℝ) (vB' : Fin 5 → ℝ)
    (hA : αA ^ 2 + ∑ j ∈ Motion.space h k, vA j ^ 2 = 1)
    (hB : αB ^ 2 + ∑ j ∈ Motion.space h k, vB j ^ 2 = 1)
    (hA' : αA' ^ 2 + ∑ j ∈ Motion.space h k, vA' j ^ 2 = 1)
    (hB' : αB' ^ 2 + ∑ j ∈ Motion.space h k, vB' j ^ 2 = 1) :
    ((∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        Reading.contactR γ h a b c σ * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c σ =
          ((bOf h k vA vB / 16 : ℝ) : ℂ) • Reading.contactR γ h a b c σ) ∧
      Reading.contactR γ h a b c 1 * rhoPair γ h k αA vA αB vB * Reading.contactR γ h a b c (-1) =
        ((aOf αA αB / 16 : ℝ) : ℂ) •
          (Reading.contactR γ h a b c 1 * (γ h ⊗ₖ γ h) * Reading.contactR γ h a b c (-1))) ∧
    (spinSum (Reading.contactK γ a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
        (((bOf h k vA vB * bOf h k vA' vB' + aOf αA αB * aOf αA' αB') / 2 : ℝ) : ℂ) ∧
      spinSum (Reading.contactKL γ h a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
        ((bOf h k vA vB * bOf h k vA' vB' : ℝ) : ℂ)) ∧
    ((αA = 0 ∨ αB = 0 ∨ αA' = 0 ∨ αB' = 0) →
      aOf αA αB * aOf αA' αB' = 0 ∧
        spinSum (Reading.contactK γ a b c) (rhoPair γ h k αA' vA' αB' vB') (rhoPair γ h k αA vA αB vB) =
          (1 / 2 : ℂ) *
            spinSum (Reading.contactKL γ h a b c) (rhoPair γ h k αA' vA' αB' vB')
              (rhoPair γ h k αA vA αB vB)) :=
  ⟨R_rho_R hγ hl αA vA αB vB hA hB,
    ⟨spinSum_contactK hγ hl αA vA αB vB αA' vA' αB' vB' hA hB hA' hB',
      spinSum_contactKL hγ hl αA vA αB vB αA' vA' αB' vB' hA hB hA' hB'⟩,
    fun h0 => spinSum_massless_leg hγ hl αA vA αB vB αA' vA' αB' vB' hA hB hA' hB' h0⟩

end ClosedDescription.ContactSums
