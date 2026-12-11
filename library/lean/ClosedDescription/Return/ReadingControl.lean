import Mathlib
import ClosedDescription.Return.Reading

/-!
# A control on the reading of the closed loops of a return

The reading `readX` of a first return to the reference turn `e = (o; k → h)` counts the closed loops of the
return on the three lines `C` other than `h` and `k`; it enters the rest energy with the share one sixth. This
chapter takes one return, computes its reading, and compares two updates of the phase built on it.

* **One return of eight turns.** For two different lines `p ≠ q` the word `p q p q` passes `g_p`, `{p, q}`,
  `g_q` and is back at the origin after four lines and not before (`isFirstReturn_pqpq`): an excursion
  (`excursion`). For three different lines `h, k, a`, the excursion along `h` and back along `a` followed by
  the excursion along `h` and back along `k` is a first return to the reference turn
  (`isReturnWord_twoExcursions`) of eight turns (`turns_twoExcursions`). Its first arrival at the origin is
  along `a`, a line of `C`, its second along `k` (`lenC_twoExcursions`), so its reading of the closed loops is
  `c_1 = 121/125` (`readX_twoExcursions`). The excursion `h k h k` alone is also a first return, with the
  reading `0` (`isReturnWord_single`, `readX_single`); for `a = k` the two excursions are not a return
  (`not_isReturnWord_twoExcursions_self`).
* **Two updates of the phase.** `update λ v X = 1 + (e^{-iλvX} - 1)/6` uses the reading `X` once (`λ = 1`)
  or twice (`λ = 2`). Both are `1` at zero phase (`update_zero`), and `|update|² = (13 + 5 cos λvX)/18`
  (`normSq_update`), a return probability between `4/9` and `1` at every phase (`normSq_update_bounds`).
  At `v = π/X` with `X = 121/125` the update used once returns with the probability `4/9`,
  the update used twice with the probability `1` (`two_updates`; on the return itself,
  `two_updates_on_return`). At zero phase the update reads `λX/6` (`slope`), and the two rest energies differ
  by `ln(5/2)/6 > 0` (`two_rest_energies`); the rest energy of the library uses the share once
  (`restEnergyRatio_eq_once`).
* **The same slope, two operations.** The rate `e^{-ivX/6}` and the update used once are both `1` at zero
  phase with the same derivative `-iX/6` (`same_slope`); their second derivatives there are `-X²/6` and
  `-X²/36` (`second_derivatives`). The update used once on each of `m` small phases `v/m` composes to the
  rate: `(update 1 (v/m) X)^m → e^{-ivX/6}` (`tendsto_update_pow`), with
  `|(update 1 (v/m) X)^m - e^{-ivX/6}| ≤ 7 v² X²/(72 m)` (`norm_update_pow_sub_rate_le`).

Both updates are consistent and agree at zero phase; a return probability tells them apart. Which of them is
meant belongs to what is studied; the reading at zero phase does not fix it.

Thing: one first return to the reference turn, of eight turns, made of two excursions `p q p q`; the updates
of the phase that use its reading once or twice.
Unknown: its reading of the closed loops; how the two updates and the rate differ.
Uses: `Reading` (`Exc`, `middles`, `mem_middles`, `Leaves`, `Cont`, `IsReturnWord`, `turns`, `InC`, `lenC`,
`cW`, `readX`); `RepeatedReturns` (`IsFirstReturn`, `NoRepeat`, `endpoint`); `Problem.Graph` (`vEmpty`);
`CompleteReturn.norm_exp_mul_I_sub_one_sub_le`; `RestEnergy` (`restEnergyRatio`, `transmissionLog`, `level`);
Mathlib.
Gives: `excursion`, `twoExcursions`, `isReturnWord_twoExcursions`, `readX_twoExcursions` (`121/125`),
`update`, `normSq_update`, `normSq_update_bounds`, `two_updates` (`4/9` and `1`), `slope`, `rate`,
`same_slope`, `second_derivatives`, `tendsto_update_pow`.
-/

namespace ClosedDescription.ReadingControl

open Filter Topology
open Problem.Graph ClosedDescription.RepeatedReturns ClosedDescription.Reading

noncomputable section

/-! ## One return of eight turns -/

/-- From the origin the word `p q p q` of two different lines passes `g_p`, `{p, q}`, `g_q` and arrives at
the origin. -/
theorem endpoints_pqpq : ∀ p q : Fin 5, p ≠ q →
    endpoint vEmpty [p, q, p, q] = vEmpty ∧ endpoint vEmpty [p] ≠ vEmpty ∧
      endpoint vEmpty [p, q] ≠ vEmpty ∧ endpoint vEmpty [p, q, p] ≠ vEmpty := by
  decide +kernel

/-- **The word `p q p q` of two different lines is a first return to the origin.** -/
theorem isFirstReturn_pqpq {p q : Fin 5} (hpq : p ≠ q) : IsFirstReturn [p, q, p, q] := by
  obtain ⟨h4, h1, h2, h3⟩ := endpoints_pqpq p q hpq
  refine ⟨List.cons_ne_nil _ _, ⟨hpq, hpq.symm, hpq, trivial⟩, h4, ?_⟩
  intro j hj0 hj
  have hj4 : j < 4 := by simpa using hj
  interval_cases j
  · exact h1
  · exact h2
  · exact h3

/-- The middle `[q, p]` of the word `p q p q`: two lines between the departure along `p` and the arrival
along `q`. -/
theorem mem_middles_pqpq {p q : Fin 5} (hpq : p ≠ q) : [q, p] ∈ middles p q 2 :=
  mem_middles.2 ⟨rfl, isFirstReturn_pqpq hpq⟩

/-- **The excursion `p q p q`** of two different lines: it leaves the origin along `p`, takes the lines `q`
and `p`, and arrives back along `q`. -/
def excursion (p q : Fin 5) (hpq : p ≠ q) : Exc :=
  ⟨p, q, 2, [q, p], mem_middles_pqpq hpq⟩

theorem excursion_word (p q : Fin 5) (hpq : p ≠ q) : (excursion p q hpq).word = [p, q, p, q] := rfl

theorem excursion_len (p q : Fin 5) (hpq : p ≠ q) : (excursion p q hpq).len = 4 := rfl

/-- **One return of eight turns**: along `h` and back along `a`, then along `h` and back along `k`. -/
def twoExcursions (h k a : Fin 5) (hhk : h ≠ k) (hha : h ≠ a) : List Exc :=
  [excursion h a hha, excursion h k hhk]

/-- **The two excursions are a first return to the reference turn** `e = (o; k → h)`: after the arrival
along `a` the departure along `h` is not the closing turn (`a ≠ k`); after the arrival along `k` it is. -/
theorem isReturnWord_twoExcursions (h k a : Fin 5) (hhk : h ≠ k) (hha : h ≠ a) (hka : k ≠ a) :
    IsReturnWord h k (twoExcursions h k a hhk hha) := by
  refine ⟨rfl, ⟨hha, ?_⟩, rfl⟩
  rintro ⟨hak, -⟩
  exact hka hak.symm

/-- The return has eight turns. -/
theorem turns_twoExcursions (h k a : Fin 5) (hhk : h ≠ k) (hha : h ≠ a) :
    turns (twoExcursions h k a hhk hha) = 8 := rfl

theorem lenC_cons_pos (h k : Fin 5) (x : Exc) (l : List Exc) (hx : InC h k x.last) :
    lenC h k (x :: l) = lenC h k l + 1 := by
  simp [lenC, hx]

theorem lenC_cons_neg (h k : Fin 5) (x : Exc) (l : List Exc) (hx : ¬ InC h k x.last) :
    lenC h k (x :: l) = 0 := by
  simp [lenC, hx]

/-- The first arrival at the origin is along `a`, one of the three lines `C`; the second is along `k`. -/
theorem lenC_twoExcursions (h k a : Fin 5) (hhk : h ≠ k) (hha : h ≠ a) (hka : k ≠ a) :
    lenC h k (twoExcursions h k a hhk hha) = 1 := by
  rw [twoExcursions, lenC_cons_pos h k (excursion h a hha) _ ⟨hha.symm, hka.symm⟩,
    lenC_cons_neg h k (excursion h k hhk) _ (fun hc => hc.2 rfl)]

/-- **The reading of the closed loops of the return is `c_1 = 121/125`.** -/
theorem readX_twoExcursions (h k a : Fin 5) (hhk : h ≠ k) (hha : h ≠ a) (hka : k ≠ a) :
    readX h k (twoExcursions h k a hhk hha) = 121 / 125 := by
  rw [readX, lenC_twoExcursions h k a hhk hha hka]
  norm_num [cW]

/-- **Control.** The excursion `h k h k` alone is a first return to the reference turn (of four turns). -/
theorem isReturnWord_single (h k : Fin 5) (hhk : h ≠ k) : IsReturnWord h k [excursion h k hhk] :=
  ⟨rfl, rfl⟩

theorem turns_single (h k : Fin 5) (hhk : h ≠ k) : turns [excursion h k hhk] = 4 := rfl

/-- Its first arrival is along `k`, not a line of `C`: its reading of the closed loops is `0`. -/
theorem readX_single (h k : Fin 5) (hhk : h ≠ k) : readX h k [excursion h k hhk] = 0 := by
  rw [readX, lenC_cons_neg h k (excursion h k hhk) [] (fun hc => hc.2 rfl)]
  simp

/-- At the degenerate value `a = k` the two excursions are not a first return to the reference turn: after
the first arrival along `k` the departure along `h` already closes it. -/
theorem not_isReturnWord_twoExcursions_self (h k : Fin 5) (hhk : h ≠ k) :
    ¬ IsReturnWord h k (twoExcursions h k k hhk hhk) := by
  rintro ⟨-, ⟨-, hL⟩, -⟩
  exact hL ⟨rfl, rfl⟩

/-- At `a = k` the first arrival is along `k`: the reading of the closed loops is `0`. -/
theorem readX_twoExcursions_self (h k : Fin 5) (hhk : h ≠ k) :
    readX h k (twoExcursions h k k hhk hhk) = 0 := by
  rw [readX, twoExcursions, lenC_cons_neg h k (excursion h k hhk) _ (fun hc => hc.2 rfl)]
  simp

/-! ## Two updates of the phase -/

/-- The update of the phase that uses the reading `X` of the closed loops `lam` times on the phase `v`. -/
def update (lam v X : ℝ) : ℂ := 1 + (Complex.exp (-Complex.I * (lam * v * X)) - 1) / 6

/-- At zero phase the update is the identity. -/
theorem update_zero (lam X : ℝ) : update lam 0 X = 1 := by
  simp [update]

/-- `e^{-iθ} = cos θ - i sin θ`. -/
theorem exp_neg_I_mul (θ : ℝ) :
    Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The update in its real and imaginary parts: `(5 + cos θ)/6 - i (sin θ)/6`, `θ = λvX`. -/
theorem update_eq (lam v X : ℝ) :
    update lam v X = (((5 + Real.cos (lam * v * X)) / 6 : ℝ) : ℂ) +
      ((-Real.sin (lam * v * X) / 6 : ℝ) : ℂ) * Complex.I := by
  have e : (lam : ℂ) * (v : ℂ) * (X : ℂ) = ((lam * v * X : ℝ) : ℂ) := by push_cast; ring
  rw [update, e, exp_neg_I_mul]
  push_cast
  ring

/-- **The return probability of the update**: `|update|² = (13 + 5 cos λvX)/18`. -/
theorem normSq_update (lam v X : ℝ) :
    Complex.normSq (update lam v X) = (13 + 5 * Real.cos (lam * v * X)) / 18 := by
  rw [update_eq, Complex.normSq_add_mul_I]
  linear_combination (1 / 36 : ℝ) * Real.sin_sq_add_cos_sq (lam * v * X)

/-- **Both updates are consistent**: at every phase the return probability lies between `4/9` and `1`. -/
theorem normSq_update_bounds (lam v X : ℝ) :
    4 / 9 ≤ Complex.normSq (update lam v X) ∧ Complex.normSq (update lam v X) ≤ 1 := by
  rw [normSq_update]
  constructor <;> linarith [Real.neg_one_le_cos (lam * v * X), Real.cos_le_one (lam * v * X)]

/-- At `v = π/X` (`X ≠ 0`) the update used once returns with the probability `4/9`, the update used twice
with the probability `1`. -/
theorem two_updates_of_ne_zero {X : ℝ} (hX : X ≠ 0) :
    Complex.normSq (update 1 (Real.pi / X) X) = 4 / 9 ∧
      Complex.normSq (update 2 (Real.pi / X) X) = 1 := by
  have e : Real.pi / X * X = Real.pi := div_mul_cancel₀ _ hX
  constructor
  · rw [normSq_update, mul_assoc, e, one_mul, Real.cos_pi]
    norm_num
  · rw [normSq_update, mul_assoc, e, Real.cos_two_pi]
    norm_num

/-- **The two updates are told apart by a return probability**: with `X = 121/125` and `v = π/X`, `4/9` for
the update used once and `1` for the update used twice. -/
theorem two_updates :
    Complex.normSq (update 1 (Real.pi / (121 / 125)) (121 / 125)) = 4 / 9 ∧
      Complex.normSq (update 2 (Real.pi / (121 / 125)) (121 / 125)) = 1 :=
  two_updates_of_ne_zero (by norm_num)

/-- The same on the return of eight turns, with `X` its reading of the closed loops. -/
theorem two_updates_on_return (h k a : Fin 5) (hhk : h ≠ k) (hha : h ≠ a) (hka : k ≠ a) :
    Complex.normSq (update 1 (Real.pi / readX h k (twoExcursions h k a hhk hha))
        (readX h k (twoExcursions h k a hhk hha))) = 4 / 9 ∧
      Complex.normSq (update 2 (Real.pi / readX h k (twoExcursions h k a hhk hha))
        (readX h k (twoExcursions h k a hhk hha))) = 1 := by
  rw [readX_twoExcursions h k a hhk hha hka]
  exact two_updates

/-- The phase `c v` of a constant `c` has the derivative `c`. -/
theorem hasDerivAt_const_mul_ofReal (c : ℂ) (t : ℝ) : HasDerivAt (fun v : ℝ => c * (v : ℂ)) c t := by
  simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c

theorem hasDerivAt_phase (lam X t : ℝ) :
    HasDerivAt (fun v : ℝ => -Complex.I * ((lam : ℂ) * (v : ℂ) * (X : ℂ)))
      (-Complex.I * ((lam : ℂ) * (X : ℂ))) t := by
  convert hasDerivAt_const_mul_ofReal (-Complex.I * ((lam : ℂ) * (X : ℂ))) t using 1
  funext v
  ring

/-- The derivative of the update in the phase: `e^{-iλvX} (-iλX)/6`. -/
theorem hasDerivAt_update (lam X t : ℝ) :
    HasDerivAt (fun v : ℝ => update lam v X)
      (Complex.exp (-Complex.I * (lam * t * X)) * (-Complex.I * (lam * X)) / 6) t :=
  (((hasDerivAt_phase lam X t).cexp.sub_const 1).div_const 6).const_add 1

/-- **At zero phase the update with `lam` reads `lam X / 6`.** -/
theorem slope (lam X : ℝ) :
    HasDerivAt (fun v : ℝ => update lam v X) (-Complex.I * (lam * X / 6)) 0 := by
  refine (hasDerivAt_update lam X 0).congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  ring

/-- **Two rest energies**: the share of the reading used twice and once; they differ by `ln(5/2)/6 > 0`
whatever the level `s`. -/
theorem two_rest_energies (s : ℝ) :
    (1836 + 2 * (Real.log (5 / 2) / 6) + s) - (1836 + 1 * (Real.log (5 / 2) / 6) + s) =
        Real.log (5 / 2) / 6 ∧ 0 < Real.log (5 / 2) / 6 :=
  ⟨by ring, div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩

/-- The rest energy of the library is the one in which the share of the reading is used once. -/
theorem restEnergyRatio_eq_once :
    RestEnergy.restEnergyRatio = 1836 + 1 * (Real.log (5 / 2) / 6) + RestEnergy.level := by
  rw [RestEnergy.restEnergyRatio, RestEnergy.transmissionLog]
  ring

/-! ## The same slope, two different operations -/

/-- The rate of the phase: `e^{-ivX/6}`. -/
def rate (v X : ℝ) : ℂ := Complex.exp (-Complex.I * (v * X / 6))

theorem hasDerivAt_phase_six (X t : ℝ) :
    HasDerivAt (fun v : ℝ => -Complex.I * ((v : ℂ) * (X : ℂ) / 6)) (-Complex.I * ((X : ℂ) / 6)) t := by
  convert hasDerivAt_const_mul_ofReal (-Complex.I * ((X : ℂ) / 6)) t using 1
  funext v
  ring

theorem hasDerivAt_rate (X t : ℝ) :
    HasDerivAt (fun v : ℝ => rate v X)
      (Complex.exp (-Complex.I * (t * X / 6)) * (-Complex.I * (X / 6))) t :=
  (hasDerivAt_phase_six X t).cexp

/-- **The same slope**: the rate and the update used once are `1` at zero phase, with the same derivative
`-iX/6` there. -/
theorem same_slope (X : ℝ) :
    (rate 0 X = 1 ∧ update 1 0 X = 1) ∧
      HasDerivAt (fun v : ℝ => rate v X) (-Complex.I * (X / 6)) 0 ∧
      HasDerivAt (fun v : ℝ => update 1 v X) (-Complex.I * (X / 6)) 0 := by
  refine ⟨⟨by simp [rate], update_zero 1 X⟩, ?_, ?_⟩
  · refine (hasDerivAt_rate X 0).congr_deriv ?_
    simp only [Complex.ofReal_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero, one_mul]
  · refine (ReadingControl.slope 1 X).congr_deriv ?_
    simp only [Complex.ofReal_one, one_mul]

theorem hasDerivAt_deriv_update (lam X t : ℝ) :
    HasDerivAt (deriv fun v : ℝ => update lam v X)
      (Complex.exp (-Complex.I * (lam * t * X)) * (-Complex.I * (lam * X)) *
        (-Complex.I * (lam * X)) / 6) t := by
  have hd : (deriv fun v : ℝ => update lam v X) =
      fun s : ℝ => Complex.exp (-Complex.I * (lam * s * X)) * (-Complex.I * (lam * X)) / 6 :=
    funext fun s => (hasDerivAt_update lam X s).deriv
  rw [hd]
  exact ((hasDerivAt_phase lam X t).cexp.mul_const (-Complex.I * ((lam : ℂ) * (X : ℂ)))).div_const 6

theorem hasDerivAt_deriv_rate (X t : ℝ) :
    HasDerivAt (deriv fun v : ℝ => rate v X)
      (Complex.exp (-Complex.I * (t * X / 6)) * (-Complex.I * (X / 6)) * (-Complex.I * (X / 6))) t := by
  have hd : (deriv fun v : ℝ => rate v X) =
      fun s : ℝ => Complex.exp (-Complex.I * (s * X / 6)) * (-Complex.I * (X / 6)) :=
    funext fun s => (hasDerivAt_rate X s).deriv
  rw [hd]
  exact (hasDerivAt_phase_six X t).cexp.mul_const (-Complex.I * ((X : ℂ) / 6))

/-- **Two different operations**: at zero phase the second derivative of the update used once is `-X²/6`,
that of the rate `-X²/36`; they differ by `-5X²/36`. -/
theorem second_derivatives (X : ℝ) :
    deriv (deriv fun v : ℝ => update 1 v X) 0 = -((X : ℂ) ^ 2) / 6 ∧
      deriv (deriv fun v : ℝ => rate v X) 0 = -((X : ℂ) ^ 2) / 36 ∧
      deriv (deriv fun v : ℝ => update 1 v X) 0 - deriv (deriv fun v : ℝ => rate v X) 0 =
        -(5 * (X : ℂ) ^ 2) / 36 := by
  have h1 : deriv (deriv fun v : ℝ => update 1 v X) 0 = -((X : ℂ) ^ 2) / 6 := by
    rw [(hasDerivAt_deriv_update 1 X 0).deriv]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, one_mul, Complex.exp_zero]
    linear_combination ((X : ℂ) ^ 2 / 6) * Complex.I_sq
  have h2 : deriv (deriv fun v : ℝ => rate v X) 0 = -((X : ℂ) ^ 2) / 36 := by
    rw [(hasDerivAt_deriv_rate X 0).deriv]
    simp only [Complex.ofReal_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero, one_mul]
    linear_combination ((X : ℂ) ^ 2 / 36) * Complex.I_sq
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  ring

/-- `|a^n - b^n| ≤ n |a - b|` for two complex numbers of modulus at most one. -/
theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    have hbn : ‖b ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg b) hb
    rw [e]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ = ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * (n * ‖a - b‖) + ‖a - b‖ * 1 :=
          add_le_add (mul_le_mul ha ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hbn (norm_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- The update has modulus at most one. -/
theorem norm_update_le_one (lam v X : ℝ) : ‖update lam v X‖ ≤ 1 := by
  have h2 : ‖update lam v X‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (normSq_update_bounds lam v X).2
  nlinarith [norm_nonneg (update lam v X)]

/-- The rate has modulus one. -/
theorem norm_rate (v X : ℝ) : ‖rate v X‖ = 1 := by
  rw [rate, show -Complex.I * ((v : ℂ) * (X : ℂ) / 6) = ((-(v * X / 6) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The update used once and the rate differ at the phase `t` by at most `7 (tX)²/72`: their values and
slopes at zero phase agree. -/
theorem norm_update_sub_rate_le (t X : ℝ) :
    ‖update 1 t X - rate t X‖ ≤ 7 / 72 * (t * X) ^ 2 := by
  have e1 : -Complex.I * (((1 : ℝ) : ℂ) * (t : ℂ) * (X : ℂ)) = ((-(t * X) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : -Complex.I * ((t : ℂ) * (X : ℂ) / 6) = ((-(t * X / 6) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e : update 1 t X - rate t X =
      ((1 / 6 : ℝ) : ℂ) * (Complex.exp (((-(t * X) : ℝ) : ℂ) * Complex.I) - 1 -
          ((-(t * X) : ℝ) : ℂ) * Complex.I) -
        (Complex.exp (((-(t * X / 6) : ℝ) : ℂ) * Complex.I) - 1 -
          ((-(t * X / 6) : ℝ) : ℂ) * Complex.I) := by
    rw [update, rate, e1, e2]
    push_cast
    ring
  have b1 : ‖Complex.exp (((-(t * X) : ℝ) : ℂ) * Complex.I) - 1 - ((-(t * X) : ℝ) : ℂ) * Complex.I‖ ≤
      (t * X) ^ 2 / 2 := by
    have h := CompleteReturn.norm_exp_mul_I_sub_one_sub_le (-(t * X))
    rwa [neg_sq] at h
  have b2 : ‖Complex.exp (((-(t * X / 6) : ℝ) : ℂ) * Complex.I) - 1 -
      ((-(t * X / 6) : ℝ) : ℂ) * Complex.I‖ ≤ (t * X) ^ 2 / 72 := by
    have h := CompleteReturn.norm_exp_mul_I_sub_one_sub_le (-(t * X / 6))
    calc _ ≤ (-(t * X / 6)) ^ 2 / 2 := h
      _ = (t * X) ^ 2 / 72 := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  linarith

/-- The rate is the `m`-th power of the rate at `v/m`. -/
theorem rate_pow (v X : ℝ) {m : ℕ} (hm : m ≠ 0) : rate (v / m) X ^ m = rate v X := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hja : (m : ℂ) * ((v / m : ℝ) : ℂ) = v := by
    push_cast
    field_simp
  rw [rate, rate, ← Complex.exp_nat_mul]
  congr 1
  calc (m : ℂ) * (-Complex.I * (((v / m : ℝ) : ℂ) * X / 6))
      = -Complex.I * ((m : ℂ) * ((v / m : ℝ) : ℂ) * X / 6) := by ring
    _ = -Complex.I * (v * X / 6) := by rw [hja]

/-- The update used once on each of `m` phases `v/m` differs from the rate by at most `7 v² X²/(72 m)`. -/
theorem norm_update_pow_sub_rate_le (v X : ℝ) {m : ℕ} (hm : m ≠ 0) :
    ‖(update 1 (v / m) X) ^ m - rate v X‖ ≤ 7 / 72 * (v * X) ^ 2 / m := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← rate_pow v X hm]
  calc ‖update 1 (v / m) X ^ m - rate (v / m) X ^ m‖
      ≤ m * ‖update 1 (v / m) X - rate (v / m) X‖ :=
        norm_pow_sub_pow_le (norm_update_le_one 1 (v / m) X) (norm_rate (v / m) X).le m
    _ ≤ m * (7 / 72 * (v / m * X) ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_update_sub_rate_le (v / m) X) (Nat.cast_nonneg m)
    _ = 7 / 72 * (v * X) ^ 2 / m := by
        field_simp

/-- **The update used once on each of `m` small phases composes to the rate**:
`(update 1 (v/m) X)^m → e^{-ivX/6}`. -/
theorem tendsto_update_pow (v X : ℝ) :
    Tendsto (fun m : ℕ => (update 1 (v / m) X) ^ m) atTop (𝓝 (rate v X)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (7 / 72 * (v * X) ^ 2))
  filter_upwards [eventually_ne_atTop 0] with m hm
  exact norm_update_pow_sub_rate_le v X hm

end

end ClosedDescription.ReadingControl
