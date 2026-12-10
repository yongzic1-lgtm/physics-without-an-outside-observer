import Mathlib

/-!
# The curvature of covariant derivatives

**A loop of four steps.** In a complete normed algebra over `ℝ`, the transport along a small closed path of four
steps, `L(t) = exp(tX₄) exp(tX₃) exp(tX₂) exp(tX₁)`, differs from one, to the second order in `t`, by the sum of the
steps `S = X₁ + X₂ + X₃ + X₄` and by `Q = S²/2 + (1/2) Σ_{i>j} [X_i, X_j]` (`loop_second_order`); the remainder is of
the third order (`loop_remainder`). Each exponential agrees with `1 + tX + t²X²/2` up to the third order
(`exp_secondOrder`, from the power series of the exponential), and second-order jets multiply in order
(`SecondOrder.mul`). For a path that closes at the first order, `exp(-tb) exp(-ta) exp(tb) exp(ta)`, what is left at
the second order is the commutator `[b, a]` (`loop_commutator`). A change of frame, the conjugation by a unit, carries
the loop of the steps to the loop of the conjugated steps, for every `t` (`loop_conj`).

**The same for operators.** A covariant derivative `D_μ` (a derivation plus a connection) is written as a square
matrix, so that every statement is finite algebra; its curvature is the commutator `F_μν = [D_μ, D_ν]` (`curv`).

* `F` is antisymmetric (`curv_antisymm`) and satisfies the cyclic identity (`cyclic_identity`).
* A change of frame `D ↦ g D g⁻¹` conjugates `F` and leaves the action unchanged (`curv_conj`).
* Under `D ↦ D + t a`, `F_μν ↦ F_μν + t([D_μ, a_ν] - [D_ν, a_μ]) + t²[a_μ, a_ν]` exactly (`curv_variation`).
* The action `-(1/(4c)) Σ_μν η_μ η_ν tr(F_μν F_μν)` (`action`), with weights `η`, has along `D + t a` the derivative
  `(1/c) Σ_ν tr(a_ν E_ν)` at `t = 0`, where `E_ν = Σ_μ η_μ η_ν [D_μ, F_μν]` (`fieldEq`, `action_variation`): the action
  is a polynomial of degree four in `t` (`trace_sq_expand`), and its linear coefficient is rearranged by the cyclicity
  of the trace and the antisymmetry of `F` (`first_variation`).
* Its stationary point against the work `Σ_ν tr(a_ν J_ν)` of a source `J` is the field equation `E_ν = c J_ν`: the
  trace form is nondegenerate (`stationary_iff`).
* Because the weight `η_μ η_ν` is symmetric while `[D_ν, [D_μ, F_μν]]` is antisymmetric in `μ, ν`
  (`double_bracket_antisymm`), `Σ_ν [D_ν, E_ν] = 0` identically, and the source of the field equation is covariantly
  conserved, `Σ_ν [D_ν, J_ν] = 0` (`covariant_conservation`).
* For a commuting part `K` and connections `A` that commute with one another, the curvature of `K + A` is
  `[K_μ, A_ν] - [K_ν, A_μ]`, linear in the connection (`commuting`, `commuting_linear`); two written-out matrices
  that do not commute have a curvature that is not zero (`curv_example`).

`curvature` gathers the cyclic identity, the variation of the action, the field equation as its stationary point,
and the conservation of the source.

Thing: covariant derivatives, as operators.
Unknown: their curvature and the equation that the stationary action gives it.
Uses: Mathlib (the exponential of a complete normed algebra and its power series, asymptotic comparison,
derivatives, matrices and their trace).
Gives: `loop_second_order` (1), `loop_commutator` (2), `loop_conj` (3), `curv_antisymm` (4), `cyclic_identity` (5),
`curv_conj` (6), `curv_variation` (7), `action_variation` (8), `stationary_iff` (9), `covariant_conservation` (10),
`commuting`, `commuting_linear`, `curv_example` (11), `curvature` (12); `loop_remainder`.
-/

namespace ClosedDescription.Curvature

open Filter Topology Asymptotics NormedSpace

noncomputable section

/-! ## A loop of four steps -/

section Loop

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The second-order jet of `f` at `t = 0` is `(a, b, c)`: `f t - (a + t b + t² c)` is of the order `t³`. -/
def SecondOrder (f : ℝ → 𝔸) (a b c : 𝔸) : Prop :=
  (fun t : ℝ => f t - (a + t • b + t ^ 2 • c)) =O[𝓝 0] fun t => t ^ 3

/-- A real function times a fixed element is of the order of the function. -/
theorem isBigO_smul_const (φ : ℝ → ℝ) (u : 𝔸) (l : Filter ℝ) : (fun t => φ t • u) =O[l] φ :=
  IsBigO.of_bound ‖u‖ (Eventually.of_forall fun t => by simp only [norm_smul]; exact (mul_comm _ _).le)

/-- A function with a second-order jet at `0` is bounded near `0`. -/
theorem SecondOrder.isBigO_one {f : ℝ → 𝔸} {a b c : 𝔸} (h : SecondOrder f a b c) :
    f =O[𝓝 0] (fun _ => (1 : ℝ)) := by
  have hP : (fun t : ℝ => a + t • b + t ^ 2 • c) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((by fun_prop : Continuous fun t : ℝ => a + t • b + t ^ 2 • c).tendsto 0).isBigO_one ℝ
  have h3 : (fun t : ℝ => t ^ 3) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((by fun_prop : Continuous fun t : ℝ => t ^ 3).tendsto 0).isBigO_one ℝ
  have hh : (fun t : ℝ => f t - (a + t • b + t ^ 2 • c)) =O[𝓝 0] fun t => t ^ 3 := h
  simpa using (hh.trans h3).add hP

/-- **Second-order jets multiply in order**: if `f ≈ a + t b + t² c` and `g ≈ a' + t b' + t² c'` up to `O(t³)`,
then `f g ≈ a a' + t (a b' + b a') + t² (a c' + b b' + c a')`. No factor is commuted past another. -/
theorem SecondOrder.mul {f g : ℝ → 𝔸} {a b c a' b' c' : 𝔸}
    (hf : SecondOrder f a b c) (hg : SecondOrder g a' b' c') :
    SecondOrder (fun t => f t * g t) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  have hg1 := hg.isBigO_one
  have hF1 : (fun t : ℝ => a + t • b + t ^ 2 • c) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((by fun_prop : Continuous fun t : ℝ => a + t • b + t ^ 2 • c).tendsto 0).isBigO_one ℝ
  have hf' : (fun t : ℝ => f t - (a + t • b + t ^ 2 • c)) =O[𝓝 0] fun t => t ^ 3 := hf
  have hg' : (fun t : ℝ => g t - (a' + t • b' + t ^ 2 • c')) =O[𝓝 0] fun t => t ^ 3 := hg
  have e1 : (fun t : ℝ => (f t - (a + t • b + t ^ 2 • c)) * g t) =O[𝓝 0] fun t => t ^ 3 := by
    simpa only [mul_one] using hf'.mul hg1
  have e2 : (fun t : ℝ => (a + t • b + t ^ 2 • c) * (g t - (a' + t • b' + t ^ 2 • c'))) =O[𝓝 0]
      fun t => t ^ 3 := by
    simpa only [one_mul] using hF1.mul hg'
  have e3a : (fun t : ℝ => t ^ 3 • (b * c' + c * b')) =O[𝓝 0] fun t => t ^ 3 :=
    isBigO_smul_const (fun t : ℝ => t ^ 3) _ _
  have e3b : (fun t : ℝ => t ^ 4 • (c * c')) =O[𝓝 0] fun t => t ^ 3 :=
    (isBigO_smul_const (fun t : ℝ => t ^ 4) _ _).trans (isLittleO_pow_pow (by norm_num : 3 < 4)).isBigO
  have key : (fun t : ℝ => f t * g t - (a * a' + t • (a * b' + b * a') + t ^ 2 • (a * c' + b * b' + c * a'))) =
      fun t => (f t - (a + t • b + t ^ 2 • c)) * g t + (a + t • b + t ^ 2 • c) * (g t - (a' + t • b' + t ^ 2 • c')) +
        (t ^ 3 • (b * c' + c * b') + t ^ 4 • (c * c')) := by
    funext t
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    module
  show (fun t : ℝ => f t * g t - (a * a' + t • (a * b' + b * a') + t ^ 2 • (a * c' + b * b' + c * a'))) =O[𝓝 0]
    fun t => t ^ 3
  rw [key]
  exact (e1.add e2).add (e3a.add e3b)

/-- **One step to the second order**: `exp (t X) = 1 + t X + t² X²/2 + O(t³)`, from the power series of the
exponential. -/
theorem exp_secondOrder [CompleteSpace 𝔸] (X : 𝔸) :
    SecondOrder (fun t => exp (t • X)) 1 X ((1 / 2 : ℝ) • X ^ 2) := by
  have hp : HasFPowerSeriesAt (exp : 𝔸 → 𝔸) (expSeries ℝ 𝔸) 0 :=
    hasFPowerSeriesAt_exp_zero_of_radius_pos (by simp [expSeries_radius_eq_top ℝ 𝔸])
  have h1 := hp.isBigO_sub_partialSum_pow 3
  have ht : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
    have h := (by fun_prop : Continuous fun t : ℝ => t • X).tendsto 0
    simpa using h
  have h2 := h1.comp_tendsto ht
  have h3 : ((fun y : 𝔸 => ‖y‖ ^ 3) ∘ fun t : ℝ => t • X) =O[𝓝 0] fun t : ℝ => t ^ 3 := by
    refine IsBigO.of_bound (‖X‖ ^ 3) (Eventually.of_forall fun t => ?_)
    show ‖‖t • X‖ ^ 3‖ ≤ ‖X‖ ^ 3 * ‖t ^ 3‖
    rw [norm_pow, norm_norm, norm_smul, mul_pow, norm_pow]
    exact le_of_eq (mul_comm _ _)
  have e : (fun t : ℝ => exp (t • X) - (1 + t • X + t ^ 2 • ((1 / 2 : ℝ) • X ^ 2))) =
      (fun y : 𝔸 => exp (0 + y) - (expSeries ℝ 𝔸).partialSum 3 y) ∘ fun t : ℝ => t • X := by
    funext t
    simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_zero, expSeries_apply_eq, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, pow_zero, pow_one, sq, smul_mul_assoc, mul_smul_comm]
    module
  show (fun t : ℝ => exp (t • X) - (1 + t • X + t ^ 2 • ((1 / 2 : ℝ) • X ^ 2))) =O[𝓝 0] fun t => t ^ 3
  rw [e]
  exact h2.trans h3

/-- **The loop of four steps, with its remainder**: `L(t) - 1 - t S - t² Q` is of the order `t³`, with
`S = X₁ + X₂ + X₃ + X₄` and `Q = S²/2 + (1/2) Σ_{i>j} [X_i, X_j]`. -/
theorem loop_remainder [CompleteSpace 𝔸] (X₁ X₂ X₃ X₄ : 𝔸) :
    (fun t : ℝ => exp (t • X₄) * exp (t • X₃) * exp (t • X₂) * exp (t • X₁) - 1 -
        t • (X₁ + X₂ + X₃ + X₄) - t ^ 2 • ((1 / 2 : ℝ) • (X₁ + X₂ + X₃ + X₄) ^ 2 +
          (1 / 2 : ℝ) • (⁅X₂, X₁⁆ + ⁅X₃, X₁⁆ + ⁅X₄, X₁⁆ + ⁅X₃, X₂⁆ + ⁅X₄, X₂⁆ + ⁅X₄, X₃⁆))) =O[𝓝 0]
      fun t => t ^ 3 := by
  have h := (((exp_secondOrder X₄).mul (exp_secondOrder X₃)).mul (exp_secondOrder X₂)).mul
    (exp_secondOrder X₁)
  unfold SecondOrder at h
  convert h using 1
  funext t
  simp only [one_mul, mul_one, Ring.lie_def, sq, add_mul, mul_add, mul_smul_comm]
  module

/-- **Statement 1. The loop of four steps to the second order.** With `S = X₁ + X₂ + X₃ + X₄` and
`Q = S²/2 + (1/2)([X₂, X₁] + [X₃, X₁] + [X₄, X₁] + [X₃, X₂] + [X₄, X₂] + [X₄, X₃])`,
`(L(t) - 1 - t S - t² Q)/t² → 0` as `t → 0`, `t ≠ 0`. -/
theorem loop_second_order [CompleteSpace 𝔸] (X₁ X₂ X₃ X₄ : 𝔸) :
    let S := X₁ + X₂ + X₃ + X₄
    let Q := (1 / 2 : ℝ) • S ^ 2 +
      (1 / 2 : ℝ) • (⁅X₂, X₁⁆ + ⁅X₃, X₁⁆ + ⁅X₄, X₁⁆ + ⁅X₃, X₂⁆ + ⁅X₄, X₂⁆ + ⁅X₄, X₃⁆)
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
      (exp (t • X₄) * exp (t • X₃) * exp (t • X₂) * exp (t • X₁) - 1 - t • S - t ^ 2 • Q)) (𝓝[≠] 0) (𝓝 0) :=
  ((loop_remainder X₁ X₂ X₃ X₄).trans_isLittleO
    (isLittleO_pow_pow (m := 2) (n := 3) (by norm_num))).tendsto_inv_smul_nhds_zero.mono_left
      nhdsWithin_le_nhds

/-- **Statement 2. A loop that closes at the first order**: `(exp(-tb) exp(-ta) exp(tb) exp(ta) - 1)/t² → [b, a]`
as `t → 0`, `t ≠ 0`. -/
theorem loop_commutator [CompleteSpace 𝔸] (a b : 𝔸) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (exp (-(t • b)) * exp (-(t • a)) * exp (t • b) * exp (t • a) - 1))
      (𝓝[≠] 0) (𝓝 ⁅b, a⁆) := by
  have hR := loop_remainder a b (-a) (-b)
  have hQ : (1 / 2 : ℝ) • (a + b + -a + -b) ^ 2 +
      (1 / 2 : ℝ) • (⁅b, a⁆ + ⁅-a, a⁆ + ⁅-b, a⁆ + ⁅-a, b⁆ + ⁅-b, b⁆ + ⁅-b, -a⁆) = ⁅b, a⁆ := by
    have hS : a + b + -a + -b = 0 := by abel
    rw [hS]
    simp only [Ring.lie_def, sq, zero_mul, smul_zero, zero_add, neg_mul, mul_neg, neg_neg]
    module
  have hS : a + b + -a + -b = 0 := by abel
  rw [hQ, hS] at hR
  simp only [smul_neg, smul_zero, sub_zero] at hR
  have ho : (fun t : ℝ => exp (-(t • b)) * exp (-(t • a)) * exp (t • b) * exp (t • a) - 1 - t ^ 2 • ⁅b, a⁆)
      =o[𝓝 0] fun t => t ^ 2 :=
    hR.trans_isLittleO (isLittleO_pow_pow (by norm_num : 2 < 3))
  have h2 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (exp (-(t • b)) * exp (-(t • a)) * exp (t • b) * exp (t • a) - 1 -
      t ^ 2 • ⁅b, a⁆) + ⁅b, a⁆) (𝓝[≠] 0) (𝓝 (0 + ⁅b, a⁆)) :=
    (ho.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds).add_const ⁅b, a⁆
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [smul_sub, smul_smul, inv_mul_cancel₀ ht2, one_smul, sub_add_cancel]

/-- The exponential series in a complete normed algebra over `ℝ`. -/
theorem hasSum_exp_series [CompleteSpace 𝔸] (X : 𝔸) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) (exp X) :=
  expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) X ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)

/-- A change of frame passes through the exponential: `exp (g X g⁻¹) = g exp(X) g⁻¹` for a unit `g`, term by
term in the exponential series. -/
theorem exp_conj [CompleteSpace 𝔸] (g : 𝔸ˣ) (X : 𝔸) : exp (↑g * X * ↑g⁻¹) = ↑g * exp X * ↑g⁻¹ := by
  have h1 := hasSum_exp_series (↑g * X * ↑g⁻¹)
  have h2 := ((hasSum_exp_series X).mul_left (↑g : 𝔸)).mul_right (↑g⁻¹ : 𝔸)
  have e : (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (↑g * X * ↑g⁻¹) ^ k) =
      fun k : ℕ => ↑g * (((k.factorial : ℝ)⁻¹) • X ^ k) * ↑g⁻¹ := by
    funext k
    rw [Units.conj_pow, mul_smul_comm, smul_mul_assoc]
  rw [e] at h1
  exact h1.unique h2

/-- **Statement 3. A change of frame**: for a unit `g`, the loop of the conjugated steps `g X_i g⁻¹` is the
conjugate of the loop, for every `t`. -/
theorem loop_conj [CompleteSpace 𝔸] (g : 𝔸ˣ) (X₁ X₂ X₃ X₄ : 𝔸) (t : ℝ) :
    exp (t • (↑g * X₄ * ↑g⁻¹)) * exp (t • (↑g * X₃ * ↑g⁻¹)) * exp (t • (↑g * X₂ * ↑g⁻¹)) *
        exp (t • (↑g * X₁ * ↑g⁻¹)) =
      ↑g * (exp (t • X₄) * exp (t • X₃) * exp (t • X₂) * exp (t • X₁)) * ↑g⁻¹ := by
  have h : ∀ X : 𝔸, exp (t • (↑g * X * ↑g⁻¹)) = ↑g * exp (t • X) * ↑g⁻¹ := by
    intro X
    rw [← exp_conj, mul_smul_comm, smul_mul_assoc]
  rw [h X₄, h X₃, h X₂, h X₁]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end Loop

/-! ## Covariant derivatives as matrices -/

section Matrices

variable {𝕜 : Type*} [Field 𝕜] {ι n : Type*} [Fintype ι]

/-- The curvature of the covariant derivatives `D_μ`: `F_μν = [D_μ, D_ν] = D_μ D_ν - D_ν D_μ`. -/
def curv (D : n → Matrix ι ι 𝕜) (μ ν : n) : Matrix ι ι 𝕜 := D μ * D ν - D ν * D μ

/-- The left side of the field equation, `E_ν = Σ_μ η_μ η_ν [D_μ, F_μν]`. -/
def fieldEq [Fintype n] (η : n → 𝕜) (D : n → Matrix ι ι 𝕜) (ν : n) : Matrix ι ι 𝕜 :=
  ∑ μ, (η μ * η ν) • (D μ * curv D μ ν - curv D μ ν * D μ)

/-- The action quadratic in the curvature, `-(1/(4c)) Σ_μν η_μ η_ν tr(F_μν F_μν)`. -/
def action [Fintype n] (η : n → 𝕜) (c : 𝕜) (D : n → Matrix ι ι 𝕜) : 𝕜 :=
  -(1 / (4 * c)) * ∑ μ, ∑ ν, η μ * η ν * (curv D μ ν * curv D μ ν).trace

/-- **Statement 4.** `F_νμ = -F_μν` and `F_μμ = 0`. -/
theorem curv_antisymm (D : n → Matrix ι ι 𝕜) (μ ν : n) : curv D ν μ = -curv D μ ν ∧ curv D μ μ = 0 :=
  ⟨by simp only [curv, neg_sub], by simp only [curv, sub_self]⟩

/-- **Statement 5. The cyclic identity**: `[D_κ, F_μν] + [D_μ, F_νκ] + [D_ν, F_κμ] = 0`. -/
theorem cyclic_identity [DecidableEq ι] (D : n → Matrix ι ι 𝕜) (κ μ ν : n) :
    ⁅D κ, curv D μ ν⁆ + ⁅D μ, curv D ν κ⁆ + ⁅D ν, curv D κ μ⁆ = 0 := by
  simp only [curv, Ring.lie_def]
  noncomm_ring

/-- A change of frame conjugates the curvature: if `g' g = 1`, then `F(g D g') = g F(D) g'`. -/
theorem curv_conj_eq [DecidableEq ι] (D : n → Matrix ι ι 𝕜) (g g' : Matrix ι ι 𝕜) (hg' : g' * g = 1)
    (μ ν : n) : curv (fun μ => g * D μ * g') μ ν = g * curv D μ ν * g' := by
  have h1 : ∀ X : Matrix ι ι 𝕜, g' * (g * X) = X := fun X => by rw [← mul_assoc, hg', one_mul]
  simp only [curv, mul_assoc, h1, mul_sub, sub_mul]

/-- A change of frame leaves the action unchanged. -/
theorem action_conj [DecidableEq ι] [Fintype n] (η : n → 𝕜) (c : 𝕜) (D : n → Matrix ι ι 𝕜)
    (g g' : Matrix ι ι 𝕜) (hg' : g' * g = 1) :
    action η c (fun μ => g * D μ * g') = action η c D := by
  have h1 : ∀ X : Matrix ι ι 𝕜, g' * (g * X) = X := fun X => by rw [← mul_assoc, hg', one_mul]
  unfold action
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [curv_conj_eq D g g' hg' μ ν]
  congr 1
  rw [show g * curv D μ ν * g' * (g * curv D μ ν * g') = g * (curv D μ ν * curv D μ ν * g') by
    simp only [mul_assoc, h1], Matrix.trace_mul_comm]
  simp only [mul_assoc, hg', mul_one]

/-- **Statement 6. A change of frame**: for `g g' = 1` and `g' g = 1`, the curvature of `g D g'` is `g F g'`, and
the action of `g D g'` is the action of `D`. -/
theorem curv_conj [DecidableEq ι] [Fintype n] (η : n → 𝕜) (c : 𝕜) (D : n → Matrix ι ι 𝕜)
    (g g' : Matrix ι ι 𝕜) (hg : g * g' = 1) (hg' : g' * g = 1) (μ ν : n) :
    curv (fun μ => g * D μ * g') μ ν = g * curv D μ ν * g' ∧
      action η c (fun μ => g * D μ * g') = action η c D :=
  ⟨curv_conj_eq D g g' hg' μ ν, action_conj η c D g g' hg'⟩

/-- **Statement 7. The exact variation of the curvature**: for every `t`,
`F(D + t a)_μν = F_μν + t ([D_μ, a_ν] - [D_ν, a_μ]) + t² [a_μ, a_ν]`. -/
theorem curv_variation [DecidableEq ι] (D a : n → Matrix ι ι 𝕜) (t : 𝕜) (μ ν : n) :
    curv (fun μ => D μ + t • a μ) μ ν = curv D μ ν + t • (⁅D μ, a ν⁆ - ⁅D ν, a μ⁆) + t ^ 2 • ⁅a μ, a ν⁆ := by
  simp only [curv, Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- The trace of the square of `F + t G + t² H` is a polynomial of degree four in `t`. -/
theorem trace_sq_expand (F G H : Matrix ι ι 𝕜) (t : 𝕜) :
    ((F + t • G + t ^ 2 • H) * (F + t • G + t ^ 2 • H)).trace =
      (F * F).trace + t * ((F * G).trace + (G * F).trace) +
        t ^ 2 * ((G * G).trace + (F * H).trace + (H * F).trace) +
          t ^ 3 * ((G * H).trace + (H * G).trace) + t ^ 4 * (H * H).trace := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The cyclicity of the trace: `tr(F [D, a]) = -tr(a [D, F])`. -/
theorem trace_mul_lie [DecidableEq ι] (F D a : Matrix ι ι 𝕜) :
    (F * ⁅D, a⁆).trace = -(a * ⁅D, F⁆).trace := by
  rw [Ring.lie_def, Ring.lie_def, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, ← mul_assoc F D a,
    Matrix.trace_mul_comm (F * D) a, Matrix.trace_mul_comm F (a * D), mul_assoc a D F]
  ring

/-- **The linear coefficient of the action** along `D + t a`, rearranged: by the symmetry of the weights, the
antisymmetry of `F` and the cyclicity of the trace it is `(1/c) Σ_ν tr(a_ν E_ν)`. -/
theorem first_variation [CharZero 𝕜] [DecidableEq ι] [Fintype n] (η : n → 𝕜) (c : 𝕜)
    (D a : n → Matrix ι ι 𝕜) :
    -(1 / (4 * c)) * ∑ μ, ∑ ν, η μ * η ν * ((curv D μ ν * (⁅D μ, a ν⁆ - ⁅D ν, a μ⁆)).trace +
      ((⁅D μ, a ν⁆ - ⁅D ν, a μ⁆) * curv D μ ν).trace) = (1 / c) * ∑ ν, (a ν * fieldEq η D ν).trace := by
  have hsum : ∀ μ ν, η μ * η ν * ((curv D μ ν * (⁅D μ, a ν⁆ - ⁅D ν, a μ⁆)).trace +
      ((⁅D μ, a ν⁆ - ⁅D ν, a μ⁆) * curv D μ ν).trace) =
      2 * (η μ * η ν * (curv D μ ν * ⁅D μ, a ν⁆).trace) -
        2 * (η μ * η ν * (curv D μ ν * ⁅D ν, a μ⁆).trace) := by
    intro μ ν
    rw [Matrix.trace_mul_comm (⁅D μ, a ν⁆ - ⁅D ν, a μ⁆) (curv D μ ν), mul_sub, Matrix.trace_sub]
    ring
  have hswap : ∑ μ, ∑ ν, η μ * η ν * (curv D μ ν * ⁅D ν, a μ⁆).trace =
      -∑ μ, ∑ ν, η μ * η ν * (curv D μ ν * ⁅D μ, a ν⁆).trace := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(curv_antisymm D x y).1, neg_mul, Matrix.trace_neg]
    ring
  have hE : ∑ ν, (a ν * fieldEq η D ν).trace =
      ∑ μ, ∑ ν, η μ * η ν * (a ν * ⁅D μ, curv D μ ν⁆).trace := by
    simp only [fieldEq, Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Ring.lie_def]
  have hA : ∑ μ, ∑ ν, η μ * η ν * (curv D μ ν * ⁅D μ, a ν⁆).trace =
      -∑ μ, ∑ ν, η μ * η ν * (a ν * ⁅D μ, curv D μ ν⁆).trace := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [trace_mul_lie, mul_neg]
  rw [hE]
  simp only [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap, hA]
  ring

/-- **Statement 9. The stationary point is the field equation**: for `c ≠ 0`, the derivative of the action equals
the work `Σ_ν tr(a_ν J_ν)` of a source `J` along every variation `a` exactly when `E_ν = c J_ν` for every `ν`. -/
theorem stationary_iff [Fintype n] (η : n → 𝕜) (c : 𝕜) (hc : c ≠ 0) (D J : n → Matrix ι ι 𝕜) :
    (∀ a : n → Matrix ι ι 𝕜, (1 / c) * ∑ ν, (a ν * fieldEq η D ν).trace = ∑ ν, (a ν * J ν).trace) ↔
      ∀ ν, fieldEq η D ν = c • J ν := by
  classical
  have hsingle : ∀ (ν₀ : n) (X : Matrix ι ι 𝕜) (M : n → Matrix ι ι 𝕜),
      ∑ ν, ((Pi.single ν₀ X : n → Matrix ι ι 𝕜) ν * M ν).trace = (X * M ν₀).trace := by
    intro ν₀ X M
    rw [Fintype.sum_eq_single ν₀]
    · rw [Pi.single_eq_same]
    · intro ν hν
      simp [hν]
  constructor
  · intro h ν₀
    have h1 : ∀ X : Matrix ι ι 𝕜, (X * ((1 / c) • fieldEq η D ν₀)).trace = (X * J ν₀).trace := by
      intro X
      have h2 := h (Pi.single ν₀ X)
      rw [hsingle, hsingle] at h2
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, h2]
    have h3 : (1 / c) • fieldEq η D ν₀ = J ν₀ := Matrix.ext_iff_trace_mul_left.mpr h1
    rw [← h3, smul_smul, mul_one_div_cancel hc, one_smul]
  · intro h a
    simp only [h, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hc, one_mul]

/-- The commutator with the left side of the field equation, term by term. -/
theorem lie_fieldEq [DecidableEq ι] [Fintype n] (η : n → 𝕜) (D : n → Matrix ι ι 𝕜) (ν : n) :
    ⁅D ν, fieldEq η D ν⁆ = ∑ μ, (η μ * η ν) • ⁅D ν, ⁅D μ, curv D μ ν⁆⁆ := by
  simp only [fieldEq, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
    smul_mul_assoc, ← smul_sub]

/-- `[D_ν, [D_μ, F_μν]]` is antisymmetric in `μ, ν` (the Jacobi identity and `[F_νμ, F_μν] = 0`). -/
theorem double_bracket_antisymm [DecidableEq ι] (D : n → Matrix ι ι 𝕜) (μ ν : n) :
    ⁅D ν, ⁅D μ, curv D μ ν⁆⁆ = -⁅D μ, ⁅D ν, curv D ν μ⁆⁆ := by
  simp only [curv, Ring.lie_def]
  noncomm_ring

/-- `Σ_ν [D_ν, E_ν] = 0`: a symmetric weight against an antisymmetric array. -/
theorem conservation_identity [CharZero 𝕜] [DecidableEq ι] [Fintype n] (η : n → 𝕜)
    (D : n → Matrix ι ι 𝕜) : ∑ ν, ⁅D ν, fieldEq η D ν⁆ = 0 := by
  simp only [lie_fieldEq]
  have h : ∑ ν, ∑ μ, (η μ * η ν) • ⁅D ν, ⁅D μ, curv D μ ν⁆⁆ =
      -∑ ν, ∑ μ, (η μ * η ν) • ⁅D ν, ⁅D μ, curv D μ ν⁆⁆ := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [double_bracket_antisymm D x y, smul_neg, mul_comm (η x) (η y)]
  set T := ∑ ν, ∑ μ, (η μ * η ν) • ⁅D ν, ⁅D μ, curv D μ ν⁆⁆
  have h2 : (2 : 𝕜) • T = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  calc T = ((2 : 𝕜)⁻¹ * 2) • T := by rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = 0 := by rw [mul_smul, h2, smul_zero]

/-- **Statement 10. The source is covariantly conserved**: `Σ_ν [D_ν, E_ν] = 0`; hence, for `c ≠ 0`, if
`E_ν = c J_ν` for every `ν`, then `Σ_ν [D_ν, J_ν] = 0`. -/
theorem covariant_conservation [CharZero 𝕜] [DecidableEq ι] [Fintype n] (η : n → 𝕜) (c : 𝕜) (hc : c ≠ 0)
    (D J : n → Matrix ι ι 𝕜) :
    ∑ ν, ⁅D ν, fieldEq η D ν⁆ = 0 ∧ ((∀ ν, fieldEq η D ν = c • J ν) → ∑ ν, ⁅D ν, J ν⁆ = 0) := by
  refine ⟨conservation_identity η D, fun h => ?_⟩
  have h1 : c • ∑ ν, ⁅D ν, J ν⁆ = 0 := by
    rw [← conservation_identity η D, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [h ν]
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  calc ∑ ν, ⁅D ν, J ν⁆ = (c⁻¹ * c) • ∑ ν, ⁅D ν, J ν⁆ := by rw [inv_mul_cancel₀ hc, one_smul]
    _ = 0 := by rw [mul_smul, h1, smul_zero]

/-- **Statement 11. Commuting connections**: if the `K_μ` commute, the curvature of `K + A` is
`([K_μ, A_ν] - [K_ν, A_μ]) + [A_μ, A_ν]`; if moreover the `A_μ` commute with one another, the last term is zero
and the curvature `[K_μ, A_ν] - [K_ν, A_μ]` is linear in the connection. -/
theorem commuting [DecidableEq ι] (K A : n → Matrix ι ι 𝕜) (hK : ∀ μ ν, K μ * K ν = K ν * K μ) (μ ν : n) :
    curv (fun μ => K μ + A μ) μ ν = (⁅K μ, A ν⁆ - ⁅K ν, A μ⁆) + ⁅A μ, A ν⁆ ∧
      ((∀ μ ν, A μ * A ν = A ν * A μ) →
        ⁅A μ, A ν⁆ = 0 ∧ curv (fun μ => K μ + A μ) μ ν = ⁅K μ, A ν⁆ - ⁅K ν, A μ⁆) := by
  have h1 : curv (fun μ => K μ + A μ) μ ν = (⁅K μ, A ν⁆ - ⁅K ν, A μ⁆) + ⁅A μ, A ν⁆ := by
    have h := curv_variation K A 1 μ ν
    simp only [one_smul, one_pow] at h
    rw [h, curv, hK μ ν, sub_self, zero_add]
  refine ⟨h1, fun hA => ?_⟩
  have h2 : ⁅A μ, A ν⁆ = 0 := by rw [Ring.lie_def, hA μ ν, sub_self]
  exact ⟨h2, by rw [h1, h2, add_zero]⟩

/-- The curvature of `K + A` for commuting connections, `[K_μ, A_ν] - [K_ν, A_μ]`, is linear in the connection:
additive and homogeneous in `A`. -/
theorem commuting_linear [DecidableEq ι] (K A B : n → Matrix ι ι 𝕜) (s : 𝕜) (μ ν : n) :
    ⁅K μ, A ν + s • B ν⁆ - ⁅K ν, A μ + s • B μ⁆ =
      (⁅K μ, A ν⁆ - ⁅K ν, A μ⁆) + s • (⁅K μ, B ν⁆ - ⁅K ν, B μ⁆) := by
  simp only [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

/-- **The control of statement 11**: two matrices, written out, whose curvature is not zero:
`[[0, 1], [0, 0]]` and `[[0, 0], [1, 0]]` have `F_01 = [[1, 0], [0, -1]]`. -/
theorem curv_example :
    curv ![!![(0 : 𝕜), 1; 0, 0], !![0, 0; 1, 0]] 0 1 = !![1, 0; 0, -1] ∧
      curv ![!![(0 : 𝕜), 1; 0, 0], !![0, 0; 1, 0]] 0 1 ≠ 0 := by
  have h : curv ![!![(0 : 𝕜), 1; 0, 0], !![0, 0; 1, 0]] 0 1 = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [curv]
  refine ⟨h, ?_⟩
  rw [h]
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp at h00

end Matrices

/-! ## The variation of the action -/

section Variation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι n : Type*} [Fintype ι]

/-- A polynomial of degree four has at `0` the derivative of its linear coefficient. -/
theorem hasDerivAt_quartic (p₀ p₁ p₂ p₃ p₄ : 𝕜) :
    HasDerivAt (fun t : 𝕜 => p₀ + t * p₁ + t ^ 2 * p₂ + t ^ 3 * p₃ + t ^ 4 * p₄) p₁ 0 := by
  have h := ((((hasDerivAt_id (0 : 𝕜)).mul_const p₁).const_add p₀).add
    ((hasDerivAt_pow 2 (0 : 𝕜)).mul_const p₂)).add ((hasDerivAt_pow 3 (0 : 𝕜)).mul_const p₃) |>.add
    ((hasDerivAt_pow 4 (0 : 𝕜)).mul_const p₄)
  exact h.congr_deriv (by simp)

/-- The derivative at `0` of a weighted sum of traces of squares of `F + t G + t² H`. -/
theorem hasDerivAt_weighted_quartic [Fintype n] (w : n → n → 𝕜) (F G H : n → n → Matrix ι ι 𝕜) :
    HasDerivAt (fun t : 𝕜 => ∑ μ, ∑ ν, w μ ν *
        ((F μ ν + t • G μ ν + t ^ 2 • H μ ν) * (F μ ν + t • G μ ν + t ^ 2 • H μ ν)).trace)
      (∑ μ, ∑ ν, w μ ν * ((F μ ν * G μ ν).trace + (G μ ν * F μ ν).trace)) 0 := by
  refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
  have hq := (hasDerivAt_quartic ((F μ ν * F μ ν).trace) ((F μ ν * G μ ν).trace + (G μ ν * F μ ν).trace)
    ((G μ ν * G μ ν).trace + (F μ ν * H μ ν).trace + (H μ ν * F μ ν).trace)
    ((G μ ν * H μ ν).trace + (H μ ν * G μ ν).trace) ((H μ ν * H μ ν).trace)).const_mul (w μ ν)
  refine hq.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [trace_sq_expand]

/-- **Statement 8. The variation of the action**: along `D + t a`, the action has at `t = 0` the derivative
`(1/c) Σ_ν tr(a_ν E_ν)`. -/
theorem action_variation [CharZero 𝕜] [Fintype n] (η : n → 𝕜) (c : 𝕜) (D a : n → Matrix ι ι 𝕜) :
    HasDerivAt (fun t : 𝕜 => action η c (fun μ => D μ + t • a μ))
      ((1 / c) * ∑ ν, (a ν * fieldEq η D ν).trace) 0 := by
  classical
  have e : (fun t : 𝕜 => action η c (fun μ => D μ + t • a μ)) = fun t => -(1 / (4 * c)) *
      ∑ μ, ∑ ν, η μ * η ν * ((curv D μ ν + t • (⁅D μ, a ν⁆ - ⁅D ν, a μ⁆) + t ^ 2 • ⁅a μ, a ν⁆) *
        (curv D μ ν + t • (⁅D μ, a ν⁆ - ⁅D ν, a μ⁆) + t ^ 2 • ⁅a μ, a ν⁆)).trace := by
    funext t
    simp only [action, curv_variation]
  rw [e]
  exact ((hasDerivAt_weighted_quartic (fun μ ν => η μ * η ν) (curv D) (fun μ ν => ⁅D μ, a ν⁆ - ⁅D ν, a μ⁆)
    (fun μ ν => ⁅a μ, a ν⁆)).const_mul (-(1 / (4 * c)))).congr_deriv (first_variation η c D a)

/-- **Statement 12. The curvature of covariant derivatives**: the cyclic identity; the variation of the action;
its stationary point against the work of a source is the field equation `E_ν = c J_ν`; and the source of that
equation is covariantly conserved. -/
theorem curvature [CharZero 𝕜] [DecidableEq ι] [Fintype n] (η : n → 𝕜) (c : 𝕜) (hc : c ≠ 0)
    (D : n → Matrix ι ι 𝕜) :
    (∀ κ μ ν, ⁅D κ, curv D μ ν⁆ + ⁅D μ, curv D ν κ⁆ + ⁅D ν, curv D κ μ⁆ = 0) ∧
    (∀ a : n → Matrix ι ι 𝕜, HasDerivAt (fun t : 𝕜 => action η c (fun μ => D μ + t • a μ))
        ((1 / c) * ∑ ν, (a ν * fieldEq η D ν).trace) 0) ∧
    (∀ J : n → Matrix ι ι 𝕜,
        (∀ a : n → Matrix ι ι 𝕜, (1 / c) * ∑ ν, (a ν * fieldEq η D ν).trace = ∑ ν, (a ν * J ν).trace) ↔
          ∀ ν, fieldEq η D ν = c • J ν) ∧
    ∑ ν, ⁅D ν, fieldEq η D ν⁆ = 0 ∧
    (∀ J : n → Matrix ι ι 𝕜, (∀ ν, fieldEq η D ν = c • J ν) → ∑ ν, ⁅D ν, J ν⁆ = 0) :=
  ⟨cyclic_identity D, fun a => action_variation η c D a, fun J => stationary_iff η c hc D J,
    conservation_identity η D, fun J => (covariant_conservation η c hc D J).2⟩

end Variation

end

end ClosedDescription.Curvature
