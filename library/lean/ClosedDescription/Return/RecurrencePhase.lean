import Mathlib
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.CommonPhase
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.Laws.Motion
import ClosedDescription.Return.Reading

/-!
# The phase of a recurrence

Between two occurrences of a transition a system has a phase. In one recurrence it has three parts:
one unit for each detection; the transmission at the origin, where the pair is found again; and the level of
the transition in its own field. The amplitude of a recurrence at the phase `v` is the product of the three,
and the rest energy is the rate of that phase.

* **The transmission enters through its powers.** `T = 1 - (3/5) P`, with `P` the projector on the channel,
  has the value `1` on the complement of the channel and `2/5` on it: `Tⁿ = (1 - P) + (2/5)ⁿ P`,
  `T P = (2/5) P`, `T (1 - P) = 1 - P` (`transmission_pow`). At the origin `(Tⁿ)_oo = 5/6 + (1/6)(2/5)ⁿ`
  (`transmission_pow_origin`): the `n`-th moment of `e^{-X}` for the quantity `X` that is `ln (5/2)` with the
  weight `P_oo` of the origin on the channel and `0` otherwise (`originPMF`, `originLog`).
* **The value of a function of the transmission at the origin**, `atOrigin f = (1 - P_oo) f 1 + P_oo f (2/5)`.
  It agrees with the matrix on every power (`atOrigin_pow`). Its value at `-ln` is the logarithm of the
  transmission with the sign of a rest energy, `(1/6) ln (5/2)`, the number `RestEnergy.transmissionLog`
  (`transmissionLog_eq_atOrigin`). Its value at `x ↦ x^{iv}` is `5/6 + (1/6) e^{-iv ln (5/2)}`, of modulus at
  most one (`atOrigin_phase`): the characteristic function of `X`. Over many recurrences at a fixed total
  phase only the mean of `X` remains (`tendsto_atOrigin_pow`, by `CompleteReturn.tendsto_charFun_pow`).
* **Three factors, one rate.** `amplitude h k hk s v` is the characteristic function of the count of the
  detections over the first returns, times the phase at the origin, times `e^{-ivs}`. It is `1` at `v = 0`
  (`amplitude_zero`), it has the derivative `-i (1836 + (1/6) ln (5/2) + s)` there (`hasDerivAt_amplitude`),
  and its `(j+1)`-th power at `v/(j+1)` tends to `e^{-iv (1836 + (1/6) ln (5/2) + s)}`
  (`tendsto_amplitude_pow`). The count is square integrable: it is at most seven times the length, and the
  square of the length is dominated by the exponential moment of the length (`memLp_detections`).
* **At the level** `s = RestEnergy.level` the rate is the rest energy `R = RestEnergy.restEnergyRatio`, the
  mean of the reading of a first return; the characteristic function of the reading has the same limit
  (`amplitude_at_level`).

`phase_of_a_recurrence` gathers the entry at the origin, the logarithm of the transmission, the three
factors and the level.

Thing: one recurrence of a transition; the transmission at the origin.
Unknown: the rate of the phase of a recurrence.
Uses: `RestEnergy.transmission`, `channelProjector`, `transmission_spectrum`, `transmissionLog`, `transmissionLog_eq`, `level`, `restEnergyRatio`; `CompleteReturn.tendsto_charFun_pow`; `Motion.hasDerivAt_phaseFactor`; `CommonPhase.natCast_le_pow_div`; `Reading.returnPMF`, `detectionsOf`, `detectionsOf_le`, `mean_detections_return`, `turns`, `integrable_rho_pow`, `rho`, `rIn`, `one_lt_rIn`, `natCast_mul_pow_le`, `aesm_word`, `readY`, `mean_readY`, `abs_readY_le_turns`; Mathlib (probability mass functions, `L²`, limits, derivatives).
Gives: `transmission_pow`, `transmission_mul_channelProjector`, `transmission_pow_origin`, `atOrigin`, `atOrigin_pow`, `transmissionLog_eq_atOrigin`, `atOrigin_phase`, `tendsto_atOrigin_pow`, `amplitude`, `tendsto_amplitude_pow`, `hasDerivAt_amplitude`, `amplitude_at_level`, `phase_of_a_recurrence`.
-/

namespace ClosedDescription.RecurrencePhase

open Problem.Graph MeasureTheory Filter Topology

/-! ## The transmission enters through its powers -/

/-- A projector and its complement multiply as two numbers:
`((1 - p) + x p)((1 - p) + y p) = (1 - p) + x y p` when `p p = p`. -/
theorem complement_add_smul_mul (p : Matrix Vtx Vtx ℚ) (hp : p * p = p) (x y : ℚ) :
    ((1 - p) + x • p) * ((1 - p) + y • p) = (1 - p) + (x * y) • p := by
  have hqq : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hqq, hqp, hpq, hp, smul_zero, add_zero,
    zero_add, smul_smul, mul_comm y x]

/-- **The powers of the transmission**: `Tⁿ = (1 - P) + (2/5)ⁿ P`. -/
theorem transmission_pow (n : ℕ) :
    RestEnergy.transmission ^ n =
      (1 - RestEnergy.channelProjector) + (2 / 5 : ℚ) ^ n • RestEnergy.channelProjector := by
  obtain ⟨hPP, hT, -⟩ := RestEnergy.transmission_spectrum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ RestEnergy.transmission n, ih, hT, complement_add_smul_mul _ hPP, ← pow_succ]

/-- The transmission has the value `2/5` on the channel: `T P = (2/5) P`. -/
theorem transmission_mul_channelProjector :
    RestEnergy.transmission * RestEnergy.channelProjector =
      (2 / 5 : ℚ) • RestEnergy.channelProjector := by
  obtain ⟨hPP, hT, -⟩ := RestEnergy.transmission_spectrum
  rw [hT, add_mul, sub_mul, one_mul, hPP, sub_self, zero_add, smul_mul_assoc, hPP]

/-- The transmission has the value `1` on the complement of the channel: `T (1 - P) = 1 - P`. -/
theorem transmission_mul_complement :
    RestEnergy.transmission * (1 - RestEnergy.channelProjector) = 1 - RestEnergy.channelProjector := by
  obtain ⟨hPP, hT, -⟩ := RestEnergy.transmission_spectrum
  have h := complement_add_smul_mul RestEnergy.channelProjector hPP (2 / 5) 0
  simp only [zero_smul, add_zero, mul_zero] at h
  rw [hT]
  exact h

/-! ## The weight of the origin on the channel -/

/-- The weight of the origin on the channel: the entry of the projector at the origin. -/
noncomputable def originWeight : ℝ := (RestEnergy.channelProjector vEmpty vEmpty : ℝ)

theorem originWeight_eq : originWeight = 1 / 6 := by
  rw [originWeight, RestEnergy.transmission_spectrum.2.2]
  norm_num

/-- The values of the transmission: `2/5` on the channel (`true`) and `1` on its complement (`false`). -/
noncomputable def transmissionValue : Bool → ℝ
  | true => 2 / 5
  | false => 1

/-- The weights of the origin on the channel (`true`) and on its complement (`false`). -/
noncomputable def channelWeight : Bool → ℝ
  | true => originWeight
  | false => 1 - originWeight

theorem channelWeight_nonneg (b : Bool) : 0 ≤ channelWeight b := by
  cases b <;> simp only [channelWeight, originWeight_eq] <;> norm_num

/-- The origin as a probability space of two points, the channel and its complement, with the weights
of the origin on them. -/
noncomputable def originPMF : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (channelWeight b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (channelWeight_nonneg true) (channelWeight_nonneg false)]
    simp [channelWeight])

theorem originPMF_apply (b : Bool) : originPMF b = ENNReal.ofReal (channelWeight b) := rfl

/-- The mean of a quantity of the two points. -/
theorem integral_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Bool → E) :
    ∫ b, f b ∂originPMF.toMeasure = (1 - originWeight) • f false + originWeight • f true := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool, originPMF_apply, originPMF_apply,
    ENNReal.toReal_ofReal (channelWeight_nonneg true), ENNReal.toReal_ofReal (channelWeight_nonneg false)]
  simp only [channelWeight]
  abel

/-- The logarithm of the value of the transmission, with the sign of a rest energy: `X = -ln T`. -/
noncomputable def originLog (b : Bool) : ℝ := -Real.log (transmissionValue b)

theorem log_two_fifths : Real.log (2 / 5) = -Real.log (5 / 2) := by
  rw [show (2 / 5 : ℝ) = (5 / 2)⁻¹ by norm_num, Real.log_inv]

/-- On the channel `X = ln (5/2)`. -/
theorem originLog_true : originLog true = Real.log (5 / 2) := by
  simp only [originLog, transmissionValue, log_two_fifths, neg_neg]

/-- On the complement of the channel `X = 0`. -/
theorem originLog_false : originLog false = 0 := by
  simp only [originLog, transmissionValue, Real.log_one, neg_zero]

/-- The mean of `X` is the logarithm of the transmission with the sign of a rest energy. -/
theorem integral_originLog :
    ∫ b, originLog b ∂originPMF.toMeasure = RestEnergy.transmissionLog := by
  rw [integral_origin, originLog_true, originLog_false, originWeight_eq, RestEnergy.transmissionLog]
  simp only [smul_eq_mul]
  ring

/-- `X` takes two values, so it is square integrable. -/
theorem memLp_originLog : MemLp originLog 2 originPMF.toMeasure := by
  have hL : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (Real.log (5 / 2))
    (Filter.Eventually.of_forall fun b => ?_)
  cases b with
  | false => simp only [originLog_false, norm_zero, hL]
  | true => simp only [originLog_true, Real.norm_eq_abs, abs_of_nonneg hL, le_refl]

/-- **The entry of the powers at the origin**: `(Tⁿ)_oo = 5/6 + (1/6)(2/5)ⁿ`; over the reals
`5/6 + (1/6) e^{-n ln (5/2)}`, the `n`-th moment of `e^{-X}`. -/
theorem transmission_pow_origin (n : ℕ) :
    (RestEnergy.transmission ^ n) vEmpty vEmpty = 5 / 6 + 1 / 6 * (2 / 5) ^ n ∧
      (((RestEnergy.transmission ^ n) vEmpty vEmpty : ℚ) : ℝ) =
        5 / 6 + 1 / 6 * Real.exp (-(n * Real.log (5 / 2))) ∧
      (((RestEnergy.transmission ^ n) vEmpty vEmpty : ℚ) : ℝ) =
        ∫ b, Real.exp (-originLog b) ^ n ∂originPMF.toMeasure := by
  have h1 : (RestEnergy.transmission ^ n) vEmpty vEmpty = 5 / 6 + 1 / 6 * (2 / 5) ^ n := by
    rw [transmission_pow, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      RestEnergy.transmission_spectrum.2.2, smul_eq_mul]
    ring
  have hexp : Real.exp (-(n * Real.log (5 / 2))) = (2 / 5 : ℝ) ^ n := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2), ← inv_pow]
    norm_num
  have h2 : (((RestEnergy.transmission ^ n) vEmpty vEmpty : ℚ) : ℝ) = 5 / 6 + 1 / 6 * (2 / 5 : ℝ) ^ n := by
    rw [h1]
    norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, hexp]
  · rw [h2, integral_origin, originLog_true, originLog_false, originWeight_eq, neg_zero, Real.exp_zero,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
    simp only [smul_eq_mul, one_pow]
    norm_num

/-! ## The value of a function of the transmission at the origin -/

/-- **The value of a function of the transmission at the origin**: the two values `1` and `2/5` of the
transmission, with the weights of the origin on the complement of the channel and on the channel. -/
noncomputable def atOrigin (f : ℝ → ℂ) : ℂ :=
  (1 - (originWeight : ℂ)) * f 1 + (originWeight : ℂ) * f (2 / 5)

/-- The value at the origin is the mean of `f (value of T)` over the two points. -/
theorem atOrigin_eq_integral (f : ℝ → ℂ) :
    atOrigin f = ∫ b, f (transmissionValue b) ∂originPMF.toMeasure := by
  rw [integral_origin]
  simp only [atOrigin, transmissionValue, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]

/-- **The definition agrees with the matrix on every power.** -/
theorem atOrigin_pow (n : ℕ) :
    atOrigin (fun x => (x : ℂ) ^ n) = (((RestEnergy.transmission ^ n) vEmpty vEmpty : ℚ) : ℂ) := by
  rw [(transmission_pow_origin n).1, atOrigin, originWeight_eq]
  push_cast
  ring

/-- **The tie of the written number**: the logarithm of the transmission with the sign of a rest energy
is the value of `-ln` at the origin. -/
theorem transmissionLog_eq_atOrigin :
    (RestEnergy.transmissionLog : ℂ) = atOrigin fun x => -(Real.log x : ℂ) := by
  rw [atOrigin, originWeight_eq, Real.log_one, log_two_fifths, RestEnergy.transmissionLog]
  push_cast
  ring

/-- The same, over the reals, with the entry of the projector written out. -/
theorem transmissionLog_eq_origin_mean :
    RestEnergy.transmissionLog =
      -((1 - (RestEnergy.channelProjector vEmpty vEmpty : ℝ)) * Real.log 1 +
        (RestEnergy.channelProjector vEmpty vEmpty : ℝ) * Real.log (2 / 5)) := by
  rw [RestEnergy.transmission_spectrum.2.2, Real.log_one, log_two_fifths, RestEnergy.transmissionLog]
  push_cast
  ring

/-- **The phase at the origin**: the value of `x ↦ x^{iv}` is `5/6 + (1/6) e^{-iv ln (5/2)}`. -/
theorem atOrigin_phase (v : ℝ) :
    atOrigin (fun x => Complex.exp (Complex.I * v * Real.log x)) =
      5 / 6 + 1 / 6 * Complex.exp (-(Complex.I * v * Real.log (5 / 2))) := by
  rw [atOrigin, originWeight_eq, Real.log_one, log_two_fifths]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one, mul_neg]
  ring

theorem norm_exp_phase (v : ℝ) :
    ‖Complex.exp (-(Complex.I * v * Real.log (5 / 2)))‖ = 1 := by
  rw [show -(Complex.I * (v : ℂ) * (Real.log (5 / 2) : ℂ)) =
      ((-(v * Real.log (5 / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The phase at the origin has modulus at most one. -/
theorem norm_atOrigin_phase_le (v : ℝ) :
    ‖atOrigin (fun x => Complex.exp (Complex.I * v * Real.log x))‖ ≤ 1 := by
  rw [atOrigin_phase]
  have he := norm_exp_phase v
  have e1 : ‖(5 / 6 : ℂ)‖ = 5 / 6 := by
    rw [show (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
  have e2 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by
    rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  calc ‖(5 / 6 : ℂ) + 1 / 6 * Complex.exp (-(Complex.I * v * Real.log (5 / 2)))‖
      ≤ ‖(5 / 6 : ℂ)‖ + ‖(1 / 6 : ℂ) * Complex.exp (-(Complex.I * v * Real.log (5 / 2)))‖ :=
        norm_add_le _ _
    _ = 1 := by rw [norm_mul, he, e1, e2]; norm_num

/-- The phase at the origin is the characteristic function of `X`. -/
theorem atOrigin_phase_eq_integral (t : ℝ) :
    atOrigin (fun x => Complex.exp (Complex.I * t * Real.log x)) =
      ∫ b, Complex.exp (-(Complex.I * t * (originLog b : ℂ))) ∂originPMF.toMeasure := by
  rw [atOrigin_eq_integral]
  simp only [originLog, Complex.ofReal_neg, mul_neg, neg_neg]

/-- Over many recurrences only the mean remains (the phase written as a real number cast to `ℂ`). -/
theorem tendsto_atOrigin_pow_ofReal (v : ℝ) :
    Tendsto (fun j : ℕ => (atOrigin fun x =>
        Complex.exp (Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) * (Real.log x : ℂ))) ^ (j + 1))
      atTop (nhds (Complex.exp (-(Complex.I * (v : ℂ) * (RestEnergy.transmissionLog : ℂ))))) := by
  have H := CompleteReturn.tendsto_charFun_pow originPMF.toMeasure originLog memLp_originLog v
  rw [integral_originLog] at H
  refine H.congr fun j => ?_
  simp only [atOrigin_phase_eq_integral]

/-- **Over many recurrences only the mean remains**: the `(j+1)`-th power of the phase at the origin at
`v/(j+1)` tends to `e^{-iv (1/6) ln (5/2)}`. -/
theorem tendsto_atOrigin_pow (v : ℝ) :
    Tendsto (fun j : ℕ => (atOrigin fun x =>
        Complex.exp (Complex.I * (v / ((j : ℝ) + 1)) * Real.log x)) ^ (j + 1))
      atTop (nhds (Complex.exp (-(Complex.I * v * RestEnergy.transmissionLog)))) := by
  refine (tendsto_atOrigin_pow_ofReal v).congr fun j => ?_
  push_cast
  rfl

/-- The phase at the origin has the derivative `-i (1/6) ln (5/2)` at zero. -/
theorem hasDerivAt_atOrigin_phase :
    HasDerivAt (fun v : ℝ => atOrigin fun x => Complex.exp (Complex.I * v * Real.log x))
      (-(Complex.I * (RestEnergy.transmissionLog : ℂ))) 0 := by
  have hB := Motion.hasDerivAt_phaseFactor originPMF.toMeasure originLog
    (memLp_originLog.integrable one_le_two)
  rw [integral_originLog] at hB
  have e : (fun v : ℝ => atOrigin fun x => Complex.exp (Complex.I * v * Real.log x)) =
      fun v : ℝ => ∫ b, Complex.exp (-(Complex.I * (v : ℂ) * (originLog b : ℂ))) ∂originPMF.toMeasure := by
    funext v
    exact atOrigin_phase_eq_integral v
  rw [e]
  exact hB

/-! ## The phase of a recurrence -/

/-- **The amplitude of a recurrence** at the phase `v`: the characteristic function of the count of the
detections over the first returns to the turn `(o; k → h)`, the phase at the origin, and the phase of the
level `s`. -/
noncomputable def amplitude (h k : Fin 5) (hk : h ≠ k) (s v : ℝ) : ℂ :=
  (∫ ω, Complex.exp (-(Complex.I * v * (Reading.detectionsOf h ω.1 : ℂ)))
      ∂(Reading.returnPMF h k hk).toMeasure) *
    (atOrigin fun x => Complex.exp (Complex.I * v * Real.log x)) * Complex.exp (-(Complex.I * v * s))

/-- The amplitude is one at the phase zero. -/
theorem amplitude_zero (h k : Fin 5) (hk : h ≠ k) (s : ℝ) : amplitude h k hk s 0 = 1 := by
  simp only [amplitude, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
    integral_const, probReal_univ, one_smul, atOrigin, mul_one, sub_add_cancel]

/-- The square of the length of a first return is dominated by its exponential moment. -/
theorem turns_sq_le (n : ℕ) :
    (n : ℝ) ^ 2 ≤ 20000001 / (Reading.rIn - 1) * Reading.rho ^ n := by
  have h1 := CommonPhase.natCast_le_pow_div Reading.one_lt_rIn n
  have h2 := Reading.natCast_mul_pow_le n
  have hr : 0 < Reading.rIn - 1 := by linarith [Reading.one_lt_rIn]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) ^ 2 = n * n := by ring
    _ ≤ n * (Reading.rIn ^ n / (Reading.rIn - 1)) := mul_le_mul_of_nonneg_left h1 hn
    _ = (n * Reading.rIn ^ n) / (Reading.rIn - 1) := by ring
    _ ≤ (20000001 * Reading.rho ^ n) / (Reading.rIn - 1) := div_le_div_of_nonneg_right h2 hr.le
    _ = 20000001 / (Reading.rIn - 1) * Reading.rho ^ n := by ring

/-- A quantity of the first returns that is at most a multiple of the length has an integrable square. -/
theorem integrable_sq_of_abs_le (h k : Fin 5) (hk : h ≠ k) (f : Reading.Word h k → ℝ) (C : ℝ)
    (hf : ∀ ω, |f ω| ≤ C * (Reading.turns ω.1 : ℝ)) :
    Integrable (fun ω => f ω ^ 2) (Reading.returnPMF h k hk).toMeasure := by
  refine ((Reading.integrable_rho_pow h k hk).const_mul (C ^ 2 * (20000001 / (Reading.rIn - 1)))).mono'
    (Reading.aesm_word h k hk _) (Filter.Eventually.of_forall fun ω => ?_)
  show ‖f ω ^ 2‖ ≤ C ^ 2 * (20000001 / (Reading.rIn - 1)) * Reading.rho ^ Reading.turns ω.1
  have hT := turns_sq_le (Reading.turns ω.1)
  have h0 : 0 ≤ C ^ 2 := sq_nonneg C
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc f ω ^ 2 = |f ω| ^ 2 := (sq_abs _).symm
    _ ≤ (C * (Reading.turns ω.1 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf ω) 2
    _ = C ^ 2 * (Reading.turns ω.1 : ℝ) ^ 2 := by ring
    _ ≤ C ^ 2 * (20000001 / (Reading.rIn - 1) * Reading.rho ^ Reading.turns ω.1) :=
        mul_le_mul_of_nonneg_left hT h0
    _ = C ^ 2 * (20000001 / (Reading.rIn - 1)) * Reading.rho ^ Reading.turns ω.1 := by ring

/-- **The count of the detections is square integrable**: it is at most seven times the length. -/
theorem memLp_detections (h k : Fin 5) (hk : h ≠ k) :
    MemLp (fun ω : Reading.Word h k => (Reading.detectionsOf h ω.1 : ℝ)) 2
      (Reading.returnPMF h k hk).toMeasure := by
  refine (memLp_two_iff_integrable_sq (Reading.aesm_word h k hk _)).2 ?_
  refine integrable_sq_of_abs_le h k hk _ 7 fun ω => ?_
  show |(Reading.detectionsOf h ω.1 : ℝ)| ≤ 7 * (Reading.turns ω.1 : ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Reading.detectionsOf_le h k hk ω.1 ω.2

/-- The reading of a first return is square integrable: it is at most `100007` times the length. -/
theorem memLp_readY (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    MemLp (fun ω : Reading.Word h k => Reading.readY e h k ω.1) 2
      (Reading.returnPMF h k hk).toMeasure := by
  refine (memLp_two_iff_integrable_sq (Reading.aesm_word h k hk _)).2 ?_
  exact integrable_sq_of_abs_le h k hk _ 100007 fun ω => Reading.abs_readY_le_turns e h k hk ω

/-- The first factor over many recurrences: only the mean count `1836` remains. -/
theorem tendsto_detections_pow (h k : Fin 5) (hk : h ≠ k) (v : ℝ) :
    Tendsto (fun j : ℕ => (∫ ω, Complex.exp (-(Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) *
        ((Reading.detectionsOf h ω.1 : ℝ) : ℂ))) ∂(Reading.returnPMF h k hk).toMeasure) ^ (j + 1))
      atTop (nhds (Complex.exp (-(Complex.I * (v : ℂ) * ((1836 : ℝ) : ℂ))))) := by
  have H := CompleteReturn.tendsto_charFun_pow (Reading.returnPMF h k hk).toMeasure
    (fun ω => (Reading.detectionsOf h ω.1 : ℝ)) (memLp_detections h k hk) v
  rw [Reading.mean_detections_return h k hk] at H
  exact H

/-- The phase of the level: its `(j+1)`-th power at `v/(j+1)` is its value at `v`. -/
theorem exp_level_pow (s v : ℝ) (j : ℕ) :
    Complex.exp (-(Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) * (s : ℂ))) ^ (j + 1) =
      Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ))) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have e : ((j + 1 : ℕ) : ℂ) * (((v / ((j : ℝ) + 1)) : ℝ) : ℂ) = (v : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    push_cast
    field_simp
  calc ((j + 1 : ℕ) : ℂ) * -(Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) * (s : ℂ))
      = -(Complex.I * (((j + 1 : ℕ) : ℂ) * ((v / ((j : ℝ) + 1) : ℝ) : ℂ)) * (s : ℂ)) := by ring
    _ = -(Complex.I * (v : ℂ) * (s : ℂ)) := by rw [e]

/-- **Three factors, one rate**: the `(j+1)`-th power of the amplitude at `v/(j+1)` tends to
`e^{-iv (1836 + (1/6) ln (5/2) + s)}`. -/
theorem tendsto_amplitude_pow (h k : Fin 5) (hk : h ≠ k) (s v : ℝ) :
    Tendsto (fun j : ℕ => amplitude h k hk s (v / ((j : ℝ) + 1)) ^ (j + 1)) atTop
      (nhds (Complex.exp (-(Complex.I * v * (1836 + RestEnergy.transmissionLog + s))))) := by
  have hA := tendsto_detections_pow h k hk v
  have hB := tendsto_atOrigin_pow_ofReal v
  have hlim : Complex.exp (-(Complex.I * v * (1836 + RestEnergy.transmissionLog + s))) =
      Complex.exp (-(Complex.I * (v : ℂ) * ((1836 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * (v : ℂ) * (RestEnergy.transmissionLog : ℂ))) *
          Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlim]
  have hC : Tendsto (fun _ : ℕ => Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ)))) atTop
      (nhds (Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ))))) := tendsto_const_nhds
  refine ((hA.mul hB).mul hC).congr fun j => ?_
  simp only [amplitude, mul_pow, exp_level_pow, Complex.ofReal_natCast]

/-- **The derivative of the amplitude at zero** is `-i (1836 + (1/6) ln (5/2) + s)`. -/
theorem hasDerivAt_amplitude (h k : Fin 5) (hk : h ≠ k) (s : ℝ) :
    HasDerivAt (amplitude h k hk s) (-(Complex.I * (1836 + RestEnergy.transmissionLog + s))) 0 := by
  have hA := Motion.hasDerivAt_phaseFactor (Reading.returnPMF h k hk).toMeasure
    (fun ω => (Reading.detectionsOf h ω.1 : ℝ)) ((memLp_detections h k hk).integrable one_le_two)
  rw [Reading.mean_detections_return h k hk] at hA
  have hB := hasDerivAt_atOrigin_phase
  have hC : HasDerivAt (fun v : ℝ => Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ))))
      (Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (s : ℂ))) * (-(Complex.I * (s : ℂ)))) 0 := by
    have h1 : HasDerivAt (fun v : ℝ => -(Complex.I * (v : ℂ) * (s : ℂ))) (-(Complex.I * (s : ℂ))) 0 := by
      have h2 := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const (-(Complex.I * (s : ℂ)))
      have e1 : (fun y : ℝ => (y : ℂ) * -(Complex.I * (s : ℂ))) =
          (fun v : ℝ => -(Complex.I * (v : ℂ) * (s : ℂ))) := by
        funext y
        ring
      rw [e1, Complex.ofReal_one, one_mul] at h2
      exact h2
    exact h1.cexp
  have H := (hA.fun_mul hB).fun_mul hC
  have hfun : amplitude h k hk s = fun v : ℝ =>
      (∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (((Reading.detectionsOf h ω.1 : ℕ) : ℝ) : ℂ)))
          ∂(Reading.returnPMF h k hk).toMeasure) *
        (atOrigin fun x => Complex.exp (Complex.I * v * Real.log x)) *
          Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ))) := by
    funext v
    simp only [amplitude, Complex.ofReal_natCast]
  rw [hfun]
  refine H.congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, integral_const,
    probReal_univ, one_smul, one_mul, mul_one, atOrigin, sub_add_cancel]
  push_cast
  ring

/-! ## At the level -/

/-- **At the level** the rate of the three factors is the rest energy, which is the mean of the reading of
a first return; the characteristic function of the reading has the same limit. -/
theorem amplitude_at_level (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (v : ℝ) :
    Tendsto (fun j : ℕ => amplitude h k hk RestEnergy.level (v / ((j : ℝ) + 1)) ^ (j + 1)) atTop
        (nhds (Complex.exp (-(Complex.I * v * RestEnergy.restEnergyRatio)))) ∧
      ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure =
        RestEnergy.restEnergyRatio ∧
      Tendsto (fun j : ℕ => (∫ ω, Complex.exp (-(Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) *
          (Reading.readY e h k ω.1 : ℂ))) ∂(Reading.returnPMF h k hk).toMeasure) ^ (j + 1)) atTop
        (nhds (Complex.exp (-(Complex.I * v * RestEnergy.restEnergyRatio)))) := by
  have hR : (RestEnergy.restEnergyRatio : ℂ) =
      1836 + (RestEnergy.transmissionLog : ℂ) + (RestEnergy.level : ℂ) := by
    exact_mod_cast (show RestEnergy.restEnergyRatio =
      1836 + RestEnergy.transmissionLog + RestEnergy.level from rfl)
  refine ⟨?_, (Reading.mean_readY e h k hk).2, ?_⟩
  · rw [hR]
    exact tendsto_amplitude_pow h k hk RestEnergy.level v
  · have H := CompleteReturn.tendsto_charFun_pow (Reading.returnPMF h k hk).toMeasure
      (fun ω => Reading.readY e h k ω.1) (memLp_readY e h k hk) v
    rw [(Reading.mean_readY e h k hk).2] at H
    exact H

/-! ## One statement -/

/-- **The phase of a recurrence.** The entry of the powers of the transmission at the origin; the
logarithm of the transmission as the value of `-ln` at the origin (and over the reals, with the entry of
the projector); the amplitude of a recurrence, one at the phase zero, with its derivative there and its
rate `1836 + (1/6) ln (5/2) + s`; at the level, the rate is the rest energy, the mean of the reading of a
first return. -/
theorem phase_of_a_recurrence (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    (∀ n : ℕ, (RestEnergy.transmission ^ n) vEmpty vEmpty = 5 / 6 + 1 / 6 * (2 / 5) ^ n ∧
      (((RestEnergy.transmission ^ n) vEmpty vEmpty : ℚ) : ℝ) =
        5 / 6 + 1 / 6 * Real.exp (-(n * Real.log (5 / 2)))) ∧
    ((RestEnergy.transmissionLog : ℂ) = atOrigin fun x => -(Real.log x : ℂ)) ∧
    RestEnergy.transmissionLog =
      -((1 - (RestEnergy.channelProjector vEmpty vEmpty : ℝ)) * Real.log 1 +
        (RestEnergy.channelProjector vEmpty vEmpty : ℝ) * Real.log (2 / 5)) ∧
    (∀ s : ℝ, amplitude h k hk s 0 = 1 ∧
      HasDerivAt (amplitude h k hk s) (-(Complex.I * (1836 + RestEnergy.transmissionLog + s))) 0 ∧
      ∀ v : ℝ, Tendsto (fun j : ℕ => amplitude h k hk s (v / ((j : ℝ) + 1)) ^ (j + 1)) atTop
        (nhds (Complex.exp (-(Complex.I * v * (1836 + RestEnergy.transmissionLog + s)))))) ∧
    (∀ v : ℝ, Tendsto (fun j : ℕ => amplitude h k hk RestEnergy.level (v / ((j : ℝ) + 1)) ^ (j + 1))
      atTop (nhds (Complex.exp (-(Complex.I * v * RestEnergy.restEnergyRatio))))) ∧
    ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure = RestEnergy.restEnergyRatio :=
  ⟨fun n => ⟨(transmission_pow_origin n).1, (transmission_pow_origin n).2.1⟩,
    transmissionLog_eq_atOrigin, transmissionLog_eq_origin_mean,
    fun s => ⟨amplitude_zero h k hk s, hasDerivAt_amplitude h k hk s,
      fun v => tendsto_amplitude_pow h k hk s v⟩,
    fun v => (amplitude_at_level e h k hk v).1, (Reading.mean_readY e h k hk).2⟩

end ClosedDescription.RecurrencePhase
