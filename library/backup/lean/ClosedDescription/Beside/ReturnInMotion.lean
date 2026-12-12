import Mathlib
import ClosedDescription.Return.RecurrencePhase

/-!
# The complete return of a turn, in one step with a displacement

A turn of angle `θ` moves by one step with a displacement `q` as
`e^{-iqγ_j/2} e^{-iθγ_h} e^{-iqγ_j/2} = cos ω - i sin ω N` with `cos ω = cos θ cos q`: at rest the frequency is
`θ`, and the curvature of `ω` in `q` is `cot θ` (`Motion.one_step`, `Motion.dispersion_rest`,
`Motion.dispersion_curvature`). The amplitude of a recurrence of the turn at the phase `v` is a product of three
factors, with the value one and the derivative `-i (1836 + (1/6) ln (5/2) + s)` at zero
(`RecurrencePhase.amplitude`, `amplitude_zero`, `hasDerivAt_amplitude`); at the level `s = s*` that rate is the
rest energy `R`. This file puts the complete return in the place of the turn.

* **Conjugation and modulus.** Each of the three factors of the amplitude at `-v` is the conjugate of the factor
  at `v`, and each has modulus at most one (`amplitude_neg`, `norm_amplitude_le_one`).
* **The phase of the complete return**, `θ(v) = -arg` of the amplitude at the level (`returnPhase`), is zero at
  `v = 0` and has the slope `R` there (`returnPhase_zero`, `hasDerivAt_returnPhase`); for small positive `v` it
  lies in `(0, π)` (`eventually_returnPhase_mem`).
* **On a doublet.** For every matrix `Ξ` and every complex `z`,
  `z (1 + Ξ)/2 + z̄ (1 - Ξ)/2 = |z| (cos θ - i sin θ Ξ)` with `θ = -arg z` (`doublet_rotation`). Hence the
  complete return read with the amplitude at `v` on `(1 + Ξ)/2` and with the amplitude at `-v` on `(1 - Ξ)/2` is
  the rotation by `θ(v)` times the modulus of the amplitude (`return_on_doublet`).
* **One step with a displacement**, with `θ(v)` in the place of the angle of the turn (`return_one_step`); at
  rest its frequency is `θ(v)` and its curvature is `cot θ(v)` (`return_dispersion`).
* **Rest frequency and inertia against the turn.** The turn itself has the phase `v`. The ratio of the rest
  frequencies, `θ(v)/v`, and the curvature of the turn over the curvature of the complete return,
  `cot v / cot θ(v) = tan θ(v) / tan v`, tend to the one number `R` as `v` tends to zero from above
  (`tendsto_rest_frequency`, `tendsto_tan_ratio`, `tendsto_inertia`).

`complete_return_in_motion` gathers the slope, the limits and the enclosure
`1836.152673412073 < R < 1836.152673412075`.

Thing: the complete return of a turn, in one step with a displacement.
Unknown: its rest frequency and its inertia, against the turn.
Uses: `RecurrencePhase` (`amplitude`, `amplitude_zero`, `hasDerivAt_amplitude`, `atOrigin`, `norm_atOrigin_phase_le`); `Motion` (`Frame`, `one_step`, `dispersion_rest`, `dispersion_curvature`, `tendsto_div_of_hasDerivAt`, `tendsto_tan_div_tan_of_hasDerivAt`); `RestEnergy` (`level`, `restEnergyRatio`, `restEnergyRatio_enclosure`, `transmissionLog`); `Reading` (`returnPMF`, `detectionsOf`); Mathlib (conjugation, the principal argument and logarithm, derivatives, limits).
Gives: `amplitude_neg`, `norm_amplitude_le_one` (1); `returnPhase`, `returnPhase_zero`, `hasDerivAt_returnPhase` (2); `eventually_returnPhase_mem` (3); `doublet_rotation`, `return_on_doublet` (4); `return_one_step`, `return_dispersion` (5); `tendsto_rest_frequency` (6); `tendsto_tan_ratio`, `tendsto_inertia` (7); `complete_return_in_motion` (8).
-/

namespace ClosedDescription.ReturnInMotion

open Filter Topology MeasureTheory

/-- **The phase of the complete return**: `θ(v) = -arg` of the amplitude of a recurrence at the level. It
stands where the angle of the turn stood. -/
noncomputable def returnPhase (h k : Fin 5) (hk : h ≠ k) (v : ℝ) : ℝ :=
  -Complex.arg (RecurrencePhase.amplitude h k hk RestEnergy.level v)

/-! ## Conjugation and modulus -/

/-- The conjugate of `e^{i t a}` is `e^{i (-t) a}`, for real `t` and `a`. -/
theorem conj_exp_I_mul (t a : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ) * (a : ℂ))) =
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (a : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

variable (h k : Fin 5) (hk : h ≠ k)

/-- **Conjugation.** Each of the three factors of the amplitude at `-v` is the conjugate of the factor at `v`:
the mean of `e^{-ivN}` with `N` real, the phase at the origin with its two real weights, and `e^{-ivs}`. -/
theorem amplitude_neg (s v : ℝ) :
    RecurrencePhase.amplitude h k hk s (-v) =
      (starRingEnd ℂ) (RecurrencePhase.amplitude h k hk s v) := by
  have h1 : (∫ ω, Complex.exp (-(Complex.I * ((-v : ℝ) : ℂ) * (Reading.detectionsOf h ω.1 : ℂ)))
        ∂(Reading.returnPMF h k hk).toMeasure) =
      (starRingEnd ℂ) (∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Reading.detectionsOf h ω.1 : ℂ)))
        ∂(Reading.returnPMF h k hk).toMeasure) := by
    rw [← integral_conj]
    congr 1
    funext ω
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, Complex.ofReal_neg]
    ring
  have h2 : (RecurrencePhase.atOrigin fun x =>
        Complex.exp (Complex.I * ((-v : ℝ) : ℂ) * (Real.log x : ℂ))) =
      (starRingEnd ℂ) (RecurrencePhase.atOrigin fun x =>
        Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ))) := by
    simp only [RecurrencePhase.atOrigin, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal,
      conj_exp_I_mul]
  have h3 : Complex.exp (-(Complex.I * ((-v : ℝ) : ℂ) * (s : ℂ))) =
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ)))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  simp only [RecurrencePhase.amplitude, map_mul]
  rw [h1, h2, h3]

/-- **Modulus.** The amplitude has modulus at most one: the mean of a phase factor over a probability space,
the phase at the origin (`RecurrencePhase.norm_atOrigin_phase_le`) and a phase factor. -/
theorem norm_amplitude_le_one (s v : ℝ) : ‖RecurrencePhase.amplitude h k hk s v‖ ≤ 1 := by
  have h1 : ‖∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Reading.detectionsOf h ω.1 : ℂ)))
      ∂(Reading.returnPMF h k hk).toMeasure‖ ≤ 1 := by
    have hn0 : ∀ n : ℕ, ‖Complex.exp (-(Complex.I * (v : ℂ) * (n : ℂ)))‖ = 1 := by
      intro n
      rw [Complex.norm_exp]
      simp
    have hn : ∀ ω : Reading.Word h k,
        ‖Complex.exp (-(Complex.I * (v : ℂ) * (Reading.detectionsOf h ω.1 : ℂ)))‖ = 1 :=
      fun ω => hn0 _
    calc ‖∫ ω, Complex.exp (-(Complex.I * (v : ℂ) * (Reading.detectionsOf h ω.1 : ℂ)))
          ∂(Reading.returnPMF h k hk).toMeasure‖
        ≤ ∫ ω, ‖Complex.exp (-(Complex.I * (v : ℂ) * (Reading.detectionsOf h ω.1 : ℂ)))‖
          ∂(Reading.returnPMF h k hk).toMeasure := norm_integral_le_integral_norm _
      _ = ∫ _ω, (1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure := by simp only [hn]
      _ = 1 := by simp
  have h2 := RecurrencePhase.norm_atOrigin_phase_le v
  have h3 : ‖Complex.exp (-(Complex.I * (v : ℂ) * (s : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  simp only [RecurrencePhase.amplitude, norm_mul, h3, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2

/-! ## The phase of the complete return -/

/-- At the phase zero the complete return has the phase zero. -/
theorem returnPhase_zero : returnPhase h k hk 0 = 0 := by
  rw [returnPhase, RecurrencePhase.amplitude_zero, Complex.arg_one, neg_zero]

/-- **The slope of the phase of the complete return is the rest energy**: the amplitude is `1 - i R v + o(v)`,
and `-arg` of it has the slope `R` at zero. -/
theorem hasDerivAt_returnPhase :
    HasDerivAt (returnPhase h k hk) RestEnergy.restEnergyRatio 0 := by
  have hC := RecurrencePhase.hasDerivAt_amplitude h k hk RestEnergy.level
  have hC0 := RecurrencePhase.amplitude_zero h k hk RestEnergy.level
  have hslit : RecurrencePhase.amplitude h k hk RestEnergy.level 0 ∈ Complex.slitPlane := by
    rw [hC0]
    exact Complex.one_mem_slitPlane
  have hlog := hC.clog_real hslit
  have him := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) Complex.imCLM.hasFDerivAt hlog
  have hneg := him.neg
  have hR : RestEnergy.restEnergyRatio =
      1836 + RestEnergy.transmissionLog + RestEnergy.level := rfl
  convert hneg using 1
  · funext v
    simp only [returnPhase, Pi.neg_apply, Function.comp_apply, Complex.imCLM_apply, Complex.log_im]
  · rw [hC0, div_one, hR]
    simp

/-- **For small positive `v` the phase of the complete return lies in `(0, π)`**: it starts with the
positive slope `R`; and `-arg z < π` for every `z`. -/
theorem eventually_returnPhase_mem :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < returnPhase h k hk v ∧ returnPhase h k hk v < Real.pi := by
  have hR : 0 < RestEnergy.restEnergyRatio := by
    linarith [RestEnergy.restEnergyRatio_enclosure.1]
  have hT := Motion.tendsto_div_of_hasDerivAt (hasDerivAt_returnPhase h k hk) (returnPhase_zero h k hk)
  filter_upwards [hT.eventually (lt_mem_nhds hR), self_mem_nhdsWithin] with v hv hv0
  refine ⟨?_, ?_⟩
  · have hv0' : 0 < v := hv0
    have hmul := mul_pos hv hv0'
    rwa [div_mul_cancel₀ _ hv0'.ne'] at hmul
  · have harg := Complex.neg_pi_lt_arg (RecurrencePhase.amplitude h k hk RestEnergy.level v)
    simp only [returnPhase]
    linarith

/-! ## On a doublet -/

/-- **A pair of conjugate amplitudes on a doublet is a rotation times a modulus.** For every matrix `Ξ` and
every complex `z`, `z (1 + Ξ)/2 + z̄ (1 - Ξ)/2 = |z| (cos θ - i sin θ Ξ)` with `θ = -arg z`; no property of `Ξ`
is needed. -/
theorem doublet_rotation {n : Type*} [Fintype n] [DecidableEq n] (Ξ : Matrix n n ℂ) (z : ℂ) :
    z • ((1 / 2 : ℂ) • (1 + Ξ)) + (starRingEnd ℂ z) • ((1 / 2 : ℂ) • (1 - Ξ)) =
      (‖z‖ : ℂ) • ((Real.cos (-Complex.arg z) : ℂ) • (1 : Matrix n n ℂ) -
        (Complex.I * Real.sin (-Complex.arg z)) • Ξ) := by
  have hre : (z + (starRingEnd ℂ) z) / 2 = ((z.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have him : (z - (starRingEnd ℂ) z) / 2 = ((z.im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  have hc : ‖z‖ * Real.cos (-Complex.arg z) = z.re := by
    rw [Real.cos_neg, Complex.norm_mul_cos_arg]
  have hs : ‖z‖ * Real.sin (-Complex.arg z) = -z.im := by
    rw [Real.sin_neg, mul_neg, Complex.norm_mul_sin_arg]
  calc z • ((1 / 2 : ℂ) • (1 + Ξ)) + (starRingEnd ℂ z) • ((1 / 2 : ℂ) • (1 - Ξ))
      = ((z + (starRingEnd ℂ) z) / 2) • (1 : Matrix n n ℂ) +
          ((z - (starRingEnd ℂ) z) / 2) • Ξ := by module
    _ = ((z.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (((z.im : ℝ) : ℂ) * Complex.I) • Ξ := by
        rw [hre, him]
    _ = ((‖z‖ * Real.cos (-Complex.arg z) : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          (Complex.I * ((‖z‖ * Real.sin (-Complex.arg z) : ℝ) : ℂ)) • Ξ := by
        rw [hc, hs]
        push_cast
        module
    _ = _ := by
        push_cast
        module

/-- **The complete return on a doublet**: read with the amplitude at `v` on `(1 + Ξ)/2` and with the amplitude
at `-v` on `(1 - Ξ)/2`, it is `|amplitude| (cos θ(v) - i sin θ(v) Ξ)`. -/
theorem return_on_doublet {n : Type*} [Fintype n] [DecidableEq n] (Ξ : Matrix n n ℂ) (v : ℝ) :
    RecurrencePhase.amplitude h k hk RestEnergy.level v • ((1 / 2 : ℂ) • (1 + Ξ)) +
        RecurrencePhase.amplitude h k hk RestEnergy.level (-v) • ((1 / 2 : ℂ) • (1 - Ξ)) =
      (‖RecurrencePhase.amplitude h k hk RestEnergy.level v‖ : ℂ) •
        ((Real.cos (returnPhase h k hk v) : ℂ) • (1 : Matrix n n ℂ) -
          (Complex.I * Real.sin (returnPhase h k hk v)) • Ξ) := by
  rw [amplitude_neg]
  exact doublet_rotation Ξ _

/-! ## One step with a displacement -/

/-- **One step with a displacement, with the phase of the complete return in the place of the angle of the
turn**: `e^{-iqγ_j/2} e^{-iθ(v)γ_a} e^{-iqγ_j/2} = cos θ(v) cos q - i (sin θ(v) γ_a + cos θ(v) sin q γ_j)`. -/
theorem return_one_step {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : Motion.Frame γ) (a j : Fin 5)
    (haj : a ≠ j) (q v : ℝ) :
    ((Real.cos (q / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * Real.sin (q / 2)) • γ j) *
        ((Real.cos (returnPhase h k hk v) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (Complex.I * Real.sin (returnPhase h k hk v)) • γ a) *
        ((Real.cos (q / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * Real.sin (q / 2)) • γ j) =
      ((Real.cos (returnPhase h k hk v) * Real.cos q : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Complex.I • (((Real.sin (returnPhase h k hk v) : ℝ) : ℂ) • γ a +
          ((Real.cos (returnPhase h k hk v) * Real.sin q : ℝ) : ℂ) • γ j) :=
  Motion.one_step hγ a j haj (returnPhase h k hk v) q

/-- **The dispersion of the complete return**: at rest its frequency is `θ(v)` and its curvature `cot θ(v)`. -/
theorem return_dispersion (v : ℝ) (h0 : 0 < returnPhase h k hk v) (hπ : returnPhase h k hk v < Real.pi) :
    Real.arccos (Real.cos (returnPhase h k hk v) * Real.cos 0) = returnPhase h k hk v ∧
      deriv (deriv fun q : ℝ => Real.arccos (Real.cos (returnPhase h k hk v) * Real.cos q)) 0 =
        Real.cos (returnPhase h k hk v) / Real.sin (returnPhase h k hk v) :=
  ⟨Motion.dispersion_rest _ h0.le hπ.le, Motion.dispersion_curvature _ h0 hπ⟩

/-! ## Rest frequency and inertia against the turn -/

/-- **Rest energy.** Against the turn, whose phase is `v`, the ratio of the rest frequencies tends to `R`. -/
theorem tendsto_rest_frequency :
    Tendsto (fun v : ℝ => returnPhase h k hk v / v) (𝓝[>] 0) (𝓝 RestEnergy.restEnergyRatio) :=
  Motion.tendsto_div_of_hasDerivAt (hasDerivAt_returnPhase h k hk) (returnPhase_zero h k hk)

/-- `tan θ(v) / tan v` tends to `R`. -/
theorem tendsto_tan_ratio :
    Tendsto (fun v : ℝ => Real.tan (returnPhase h k hk v) / Real.tan v) (𝓝[>] 0)
      (𝓝 RestEnergy.restEnergyRatio) :=
  Motion.tendsto_tan_div_tan_of_hasDerivAt (hasDerivAt_returnPhase h k hk) (returnPhase_zero h k hk)

/-- **Inertia.** The curvature of the turn over the curvature of the complete return,
`cot v / cot θ(v) = tan θ(v) / tan v`, tends to `R`. -/
theorem tendsto_inertia :
    Tendsto (fun v : ℝ => deriv (deriv fun q : ℝ => Real.arccos (Real.cos v * Real.cos q)) 0 /
        deriv (deriv fun q : ℝ => Real.arccos (Real.cos (returnPhase h k hk v) * Real.cos q)) 0)
      (𝓝[>] 0) (𝓝 RestEnergy.restEnergyRatio) := by
  refine (tendsto_tan_ratio h k hk).congr' ?_
  filter_upwards [eventually_returnPhase_mem h k hk, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with v hθ hv0 hvπ
  rw [Motion.dispersion_curvature v (Set.mem_Ioi.1 hv0) (Set.mem_Iio.1 hvπ),
    Motion.dispersion_curvature _ hθ.1 hθ.2, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-! ## One statement -/

/-- **The complete return in motion.** Its phase has the slope `R` at zero; against the turn, the ratio of the
rest frequencies and the ratio of the curvatures (`tan θ(v) / tan v = cot v / cot θ(v)`) tend to `R`; and
`1836.152673412073 < R < 1836.152673412075`. -/
theorem complete_return_in_motion :
    HasDerivAt (returnPhase h k hk) RestEnergy.restEnergyRatio 0 ∧
      Tendsto (fun v : ℝ => returnPhase h k hk v / v) (𝓝[>] 0) (𝓝 RestEnergy.restEnergyRatio) ∧
      Tendsto (fun v : ℝ => Real.tan (returnPhase h k hk v) / Real.tan v) (𝓝[>] 0)
        (𝓝 RestEnergy.restEnergyRatio) ∧
      Tendsto (fun v : ℝ => deriv (deriv fun q : ℝ => Real.arccos (Real.cos v * Real.cos q)) 0 /
          deriv (deriv fun q : ℝ => Real.arccos (Real.cos (returnPhase h k hk v) * Real.cos q)) 0)
        (𝓝[>] 0) (𝓝 RestEnergy.restEnergyRatio) ∧
      ((1836.152673412073 : ℝ) < RestEnergy.restEnergyRatio ∧
        RestEnergy.restEnergyRatio < 1836.152673412075) :=
  ⟨hasDerivAt_returnPhase h k hk, tendsto_rest_frequency h k hk, tendsto_tan_ratio h k hk,
    tendsto_inertia h k hk, RestEnergy.restEnergyRatio_enclosure⟩

end ClosedDescription.ReturnInMotion
