import Mathlib
import Problem.OneSpace
import ClosedDescription.Unit.Observables
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.Frames

/-!
# The sign of an exchange between two ends

Two systems paired by `J` (unitary and antisymmetric, `IsPairing`) have the antiunitary map `Θ w = J w̄`
(`Problem.OneSpace.Theta`). The amplitude of the pair is `A(v, w) = ⟨Θ w, v⟩`. Since `Θ` conjugates and the
inner product conjugates once more, `A` is linear in both systems: `A(v, w) = wᵀ J† v` (`amplitude_eq`). Two
ends whose marked parts carry the phases `kA`, `kB` relative to their unmarked parts multiply the amplitude by
`kA kB`, not by `k̄A kB` (`amplitude_smul`, `amplitude_not_conjLinear`, `amplitude_standard_instance`); the
exchange of the two systems changes its sign (`amplitude_swap`).

* **The level shift of one turn.** A turn coupled to its own field has the level `s*`, the negative root of
  `s + a⁵ + a⁶ H(s) = 0` with `a = 5/38` and the response `H` (`RestEnergy.level`). The response is positive
  there, so `s* + a⁵ = -a⁶ H(s*) < 0`: the term that the field returns to the turn itself is negative
  (`level_shift`).
* **The sign of two ends.** Under a coupling that is bilinear in the two sources, through a real symmetric
  kernel `G`, the cross term is `B(x + y, x + y) - B(x, x) - B(y, y) = 2 B(x, y)` (`bil_mutual`). For the ends
  `x = kA JA`, `y = kB JB` with real profiles, `-½ Re` of it is `-Re(kA kB) JA·G JB` (`mutual_term`). The
  sign `-Re(kA kB)` (`exchangeSign`) is `-1` for two unmarked ends, `+1` for two marks of one orientation
  (`c² = -1`, `c = ±i`), `-1` for a mark and its conjugate (`exchangeSign_one_one`,
  `exchangeSign_self_of_sq`, `exchangeSign_conj`); for `|c| = 1` two equal marks have the sign `+1` exactly
  when `c² = -1` (`exchangeSign_self_eq_one_iff`). If `JA·G JB > 0` (for instance when all entries are
  positive) the mutual term (`mutualTerm`, `mutualTerm_def`) is negative, positive and negative in the three
  cases (`mutualTerm_sign`, `mutualTerm_sign_of_pos`). A
  marking that is found and that both systems carry has `c² = -1` (`Frames.frame_solution`): two ends with
  that mark have the sign `+1`, a mark and its conjugate `-1` (`exchangeSign_of_marking`).
* **A control.** With the Hermitian form `∑ x̄ᵢ Gᵢⱼ yⱼ` in place of the bilinear one the same mutual term is
  `-Re(k̄A kB) JA·G JB` (`herm_mutual_term`): `-JA·G JB` for two equal marks of modulus one, the sign of two
  unmarked ends (`hermMutualTerm_equal_marks`). If `JA·G JB ≠ 0` the two forms give the same mutual term
  exactly when one of the two phases is real (`mutualTerm_eq_herm_iff`): they differ exactly on two marked
  ends.
* `exchange_sign` collects the product `kA kB`, the level shift, the three signs and the mutual term.

Thing: two ends of an exchange, each with the phase of its marked part relative to its unmarked part.
Unknown: the sign of their mutual term.
Uses: `Observables` (`IsPairing`, `theta_add`, `inner_theta_theta`, `inner_theta_swap`, `standardPairing_isPairing`; of `Problem.OneSpace`: `Theta`, `isUnitVec_single`); `RestEnergy` (`response`, `levelEquation`, `level`, `level_neg`, `level_root`); `Frames` (`frames`, `frame_solution`; with `Markings.marking`, `IsFrame`, `Kind.Indistinguishable`); Mathlib.
Gives: `amplitude`, `amplitude_smul`, `amplitude_not_conjLinear` (1); `level_shift` (2); `exchangeSign`, `exchangeSign_one_one`, `exchangeSign_self_of_sq`, `exchangeSign_conj`, `exchangeSign_self_eq_one_iff` (3); `bil`, `bil_mutual`, `mutual_term`, `mutualTerm`, `mutualTerm_eq` (4); `mutualTerm_sign` (5); `herm`, `herm_mutual_term`, `mutualTerm_eq_herm_iff` (6); `exchange_sign` (7).
-/

noncomputable section

namespace ClosedDescription.ExchangeSign

universe u

open Matrix
open Problem.OneSpace (Theta)

/-! ## 1. The amplitude of a pair is bilinear -/

/-- The amplitude of a pair, `A(v, w) = ⟨Θ w, v⟩`, with the antiunitary map `Θ w = J w̄` of the pairing. -/
def amplitude (J : Matrix (Fin 4) (Fin 4) ℂ) (v w : Fin 4 → ℂ) : ℂ := star (Theta J w) ⬝ᵥ v

/-- `Θ (k w) = k̄ Θ w`. -/
theorem theta_smul (J : Matrix (Fin 4) (Fin 4) ℂ) (k : ℂ) (w : Fin 4 → ℂ) :
    Theta J (k • w) = star k • Theta J w := by
  unfold Theta
  rw [star_smul, Matrix.mulVec_smul]

/-- `A(v, w) = wᵀ J† v`: a bilinear form, with no complex conjugation. -/
theorem amplitude_eq (J : Matrix (Fin 4) (Fin 4) ℂ) (v w : Fin 4 → ℂ) :
    amplitude J v w = w ⬝ᵥ (Jᴴ *ᵥ v) := by
  unfold amplitude Theta
  rw [Matrix.star_mulVec, star_star, Matrix.dotProduct_mulVec]

theorem amplitude_add_left (J : Matrix (Fin 4) (Fin 4) ℂ) (v v' w : Fin 4 → ℂ) :
    amplitude J (v + v') w = amplitude J v w + amplitude J v' w := by
  unfold amplitude
  exact dotProduct_add _ _ _

theorem amplitude_add_right (J : Matrix (Fin 4) (Fin 4) ℂ) (v w w' : Fin 4 → ℂ) :
    amplitude J v (w + w') = amplitude J v w + amplitude J v w' := by
  unfold amplitude
  rw [theta_add, star_add, add_dotProduct]

theorem amplitude_smul_left (J : Matrix (Fin 4) (Fin 4) ℂ) (k : ℂ) (v w : Fin 4 → ℂ) :
    amplitude J (k • v) w = k * amplitude J v w := by
  unfold amplitude
  rw [dotProduct_smul, smul_eq_mul]

/-- The amplitude is linear, not conjugate-linear, in the second system. -/
theorem amplitude_smul_right (J : Matrix (Fin 4) (Fin 4) ℂ) (k : ℂ) (v w : Fin 4 → ℂ) :
    amplitude J v (k • w) = k * amplitude J v w := by
  unfold amplitude
  rw [theta_smul, star_smul, star_star, smul_dotProduct, smul_eq_mul]

/-- **(1)** Two ends whose marked parts carry the phases `kA`, `kB` multiply the amplitude by `kA kB`. -/
theorem amplitude_smul (J : Matrix (Fin 4) (Fin 4) ℂ) (kA kB : ℂ) (vA vB : Fin 4 → ℂ) :
    amplitude J (kA • vA) (kB • vB) = kA * kB * amplitude J vA vB := by
  rw [amplitude_smul_right, amplitude_smul_left]
  ring

/-- The exchange of the two systems changes the sign of the amplitude of a pairing. -/
theorem amplitude_swap {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) (v w : Fin 4 → ℂ) :
    amplitude J v w = -amplitude J w v := by
  unfold amplitude
  exact inner_theta_swap hJ w v

/-- `A(Θ w, w) = ⟨w, w⟩` for a pairing. -/
theorem amplitude_theta_self {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) (w : Fin 4 → ℂ) :
    amplitude J (Theta J w) w = star w ⬝ᵥ w := by
  unfold amplitude
  exact inner_theta_theta hJ w w

theorem re_star (z : ℂ) : (star z).re = z.re := rfl

theorem im_star (z : ℂ) : (star z).im = -z.im := rfl

theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

/-- **(1)** The amplitude is not conjugate-linear in the second system: for every pairing there are two
states for which the phase `i` on the second multiplies the amplitude by `i`, not by `ī = -i`. -/
theorem amplitude_not_conjLinear {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) :
    ∃ v w : Fin 4 → ℂ, amplitude J v (Complex.I • w) ≠ star Complex.I * amplitude J v w := by
  refine ⟨Theta J (Pi.single 0 1), Pi.single 0 1, ?_⟩
  have h1 : amplitude J (Theta J (Pi.single 0 1)) (Pi.single 0 1) = 1 := by
    rw [amplitude_theta_self hJ]
    exact Problem.OneSpace.isUnitVec_single 0
  rw [amplitude_smul_right, h1, mul_one, mul_one]
  intro h
  have him := congrArg Complex.im h
  rw [im_star, Complex.I_im] at him
  norm_num at him

/-- At the standard pairing. -/
theorem amplitude_not_conjLinear_standard :
    ∃ v w : Fin 4 → ℂ, amplitude standardPairing v (Complex.I • w) ≠
      star Complex.I * amplitude standardPairing v w :=
  amplitude_not_conjLinear standardPairing_isPairing

/-- **(1)** One explicit instance at the standard pairing: with `w = e₀` and `v = Θ e₀`, the phase `i` on
the second system gives the amplitude `i`, while `ī A(v, w) = -i`. -/
theorem amplitude_standard_instance :
    amplitude standardPairing (Theta standardPairing (Pi.single 0 1)) (Complex.I • Pi.single 0 1) =
        Complex.I ∧
      star Complex.I * amplitude standardPairing (Theta standardPairing (Pi.single 0 1)) (Pi.single 0 1) =
        -Complex.I := by
  have h1 : amplitude standardPairing (Theta standardPairing (Pi.single 0 1)) (Pi.single 0 1) = 1 := by
    rw [amplitude_theta_self standardPairing_isPairing]
    exact Problem.OneSpace.isUnitVec_single 0
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  refine ⟨?_, ?_⟩
  · rw [amplitude_smul_right, h1, mul_one]
  · rw [h1, mul_one, hI]

/-! ## 2. The level shift of a turn coupled to its own field is negative -/

theorem level_shift_eq :
    RestEnergy.level + (5 / 38 : ℝ) ^ 5 =
      -((5 / 38 : ℝ) ^ 6 * RestEnergy.response RestEnergy.level) := by
  have h := RestEnergy.level_root
  unfold RestEnergy.levelEquation at h
  linear_combination h

theorem response_level_pos : 0 < RestEnergy.response RestEnergy.level := by
  have hl := RestEnergy.level_neg
  have h4 : (0 : ℝ) < 4 - RestEnergy.level := by linarith
  have h8 : (0 : ℝ) < 8 - RestEnergy.level := by linarith
  unfold RestEnergy.response
  exact add_pos (div_pos (by norm_num) h4) (div_pos (by norm_num) h8)

theorem level_shift_neg : RestEnergy.level + (5 / 38 : ℝ) ^ 5 < 0 := by
  have h := mul_pos (by norm_num : (0 : ℝ) < (5 / 38 : ℝ) ^ 6) response_level_pos
  rw [level_shift_eq]
  linarith

/-- **(2)** The level of a turn coupled to its own field: `s* + a⁵ = -a⁶ H(s*)`, the response is positive at
`s*`, and so the shift `s* + a⁵` that the field returns to the turn itself is negative (`a = 5/38`). -/
theorem level_shift :
    RestEnergy.level + (5 / 38 : ℝ) ^ 5 =
        -((5 / 38 : ℝ) ^ 6 * RestEnergy.response RestEnergy.level) ∧
      0 < RestEnergy.response RestEnergy.level ∧ RestEnergy.level + (5 / 38 : ℝ) ^ 5 < 0 :=
  ⟨level_shift_eq, response_level_pos, level_shift_neg⟩

/-! ## 3. The sign of two ends -/

/-- The sign of the mutual term of two ends with the phases `kA`, `kB`: `-Re(kA kB)`. -/
def exchangeSign (kA kB : ℂ) : ℝ := -(kA * kB).re

/-- **(3)** Two unmarked ends: `-1`. -/
theorem exchangeSign_one_one : exchangeSign 1 1 = -1 := by
  simp [exchangeSign]

theorem exchangeSign_comm (kA kB : ℂ) : exchangeSign kA kB = exchangeSign kB kA := by
  rw [exchangeSign, exchangeSign, mul_comm]

/-- **(3)** Two marks of one orientation, `c² = -1`: `+1`. -/
theorem exchangeSign_self_of_sq {c : ℂ} (hc : c ^ 2 = -1) : exchangeSign c c = 1 := by
  rw [exchangeSign, ← sq, hc]
  simp

theorem normSq_eq_one {c : ℂ} (hc : ‖c‖ = 1) : c.re * c.re + c.im * c.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.norm_mul_self_eq_normSq, hc, mul_one]

/-- **(3)** A mark and its conjugate, `|c| = 1`: `-1`. -/
theorem exchangeSign_conj {c : ℂ} (hc : ‖c‖ = 1) : exchangeSign c (star c) = -1 := by
  have h := normSq_eq_one hc
  rw [exchangeSign, Complex.mul_re, re_star, im_star]
  linear_combination -h

/-- **(3)** For `|c| = 1` two equal marks have the sign `+1` exactly when `c² = -1`. -/
theorem exchangeSign_self_eq_one_iff {c : ℂ} (hc : ‖c‖ = 1) :
    exchangeSign c c = 1 ↔ c ^ 2 = -1 := by
  refine ⟨fun h => ?_, exchangeSign_self_of_sq⟩
  have hre : (c ^ 2).re = -1 := by
    rw [exchangeSign, ← sq] at h
    linarith
  have hn : (c ^ 2).re * (c ^ 2).re + (c ^ 2).im * (c ^ 2).im = 1 :=
    normSq_eq_one (by rw [norm_pow, hc, one_pow])
  have him : (c ^ 2).im = 0 := by
    rw [hre] at hn
    have h0 : (c ^ 2).im * (c ^ 2).im = 0 := by linear_combination hn
    exact mul_self_eq_zero.1 h0
  apply Complex.ext
  · rw [hre]
    simp
  · rw [him]
    simp

theorem exchangeSign_I_I : exchangeSign Complex.I Complex.I = 1 :=
  exchangeSign_self_of_sq Complex.I_sq

theorem exchangeSign_negI_negI : exchangeSign (-Complex.I) (-Complex.I) = 1 :=
  exchangeSign_self_of_sq (by rw [sq, neg_mul_neg, Complex.I_mul_I])

theorem exchangeSign_I_negI : exchangeSign Complex.I (-Complex.I) = -1 := by
  simp [exchangeSign]

/-- **(3)** The values at the two marks `i`, `-i`. -/
theorem exchangeSign_values :
    exchangeSign 1 1 = -1 ∧ exchangeSign Complex.I Complex.I = 1 ∧
      exchangeSign (-Complex.I) (-Complex.I) = 1 ∧ exchangeSign Complex.I (-Complex.I) = -1 :=
  ⟨exchangeSign_one_one, exchangeSign_I_I, exchangeSign_negI_negI, exchangeSign_I_negI⟩

/-- A marking that is found, that both systems carry and whose two uses still differ from no marking has
`c² = -1` (`Frames.frame_solution`): two ends with that mark have the sign `+1`, a mark and its conjugate
`-1`. -/
theorem exchangeSign_of_marking {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsPairing J) (hγ : IsFrame J γ) {P : Matrix (Fin 6) (Fin 6) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {c : ℂ} (hc : ‖c‖ = 1)
    (hfound : ¬ (Frames.frames J γ).Indistinguishable (Markings.marking P c) 1)
    (hboth : (Frames.frames J γ).Indistinguishable (Markings.marking P c * Markings.marking P c) 1)
    (hjoint : ∀ μ : ℂ, Markings.marking P c * Markings.marking P c ≠ μ • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    exchangeSign c c = 1 ∧ exchangeSign c (star c) = -1 := by
  have h2 := (Frames.frame_solution hJ hγ hPh hPP hP0 hP1 hc hfound hboth hjoint).2.1
  exact ⟨exchangeSign_self_of_sq h2, exchangeSign_conj hc⟩

/-! ## 4. The mutual term under a bilinear coupling -/

section Coupling

variable {X : Type*} [Fintype X]

/-- The coupling of two sources `x`, `y` through a real kernel `G`, bilinear in the two sources. -/
def bil (G : Matrix X X ℝ) (x y : X → ℂ) : ℂ := ∑ i, ∑ j, x i * (G i j : ℂ) * y j

/-- The Hermitian coupling of two sources through a real kernel `G` (the control). -/
def herm (G : Matrix X X ℝ) (x y : X → ℂ) : ℂ := ∑ i, ∑ j, star (x i) * (G i j : ℂ) * y j

/-- An end: the real profile `J` with the phase `k`. -/
def phased (k : ℂ) (J : X → ℝ) : X → ℂ := fun i => k * (J i : ℂ)

/-- The mutual term of two ends under the bilinear coupling,
`-½ Re [B(x + y, x + y) - B(x, x) - B(y, y)]` with `x = kA JA`, `y = kB JB`. -/
def mutualTerm (G : Matrix X X ℝ) (kA kB : ℂ) (JA JB : X → ℝ) : ℝ :=
  -(1 / 2) * (bil G (phased kA JA + phased kB JB) (phased kA JA + phased kB JB)
    - bil G (phased kA JA) (phased kA JA) - bil G (phased kB JB) (phased kB JB)).re

/-- The same mutual term under the Hermitian coupling. -/
def hermMutualTerm (G : Matrix X X ℝ) (kA kB : ℂ) (JA JB : X → ℝ) : ℝ :=
  -(1 / 2) * (herm G (phased kA JA + phased kB JB) (phased kA JA + phased kB JB)
    - herm G (phased kA JA) (phased kA JA) - herm G (phased kB JB) (phased kB JB)).re

variable (G : Matrix X X ℝ)

/-- `mutualTerm` is the mutual term of the ends `x = kA JA`, `y = kB JB`, as it is written in `mutual_term`. -/
theorem mutualTerm_def (kA kB : ℂ) (JA JB : X → ℝ) :
    mutualTerm G kA kB JA JB =
      (let x : X → ℂ := fun i => kA * (JA i : ℂ)
       let y : X → ℂ := fun i => kB * (JB i : ℂ);
       -(1 / 2) * (bil G (x + y) (x + y) - bil G x x - bil G y y).re) :=
  rfl

/-- `hermMutualTerm` is the same mutual term under the Hermitian form, as it is written in
`herm_mutual_term`. -/
theorem hermMutualTerm_def (kA kB : ℂ) (JA JB : X → ℝ) :
    hermMutualTerm G kA kB JA JB =
      (let x : X → ℂ := fun i => kA * (JA i : ℂ)
       let y : X → ℂ := fun i => kB * (JB i : ℂ);
       -(1 / 2) * (herm G (x + y) (x + y) - herm G x x - herm G y y).re) :=
  rfl

theorem dotProduct_eq_sum (u w : X → ℝ) : u ⬝ᵥ w = ∑ i, u i * w i := rfl

theorem mulVec_apply_sum (w : X → ℝ) (i : X) : (G *ᵥ w) i = ∑ j, G i j * w j := rfl

/-- For a symmetric kernel, `JB·G JA = JA·G JB`. -/
theorem dot_symm (hG : Gᵀ = G) (u w : X → ℝ) : w ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hG]

theorem bil_add_left (x x' y : X → ℂ) : bil G (x + x') y = bil G x y + bil G x' y := by
  simp only [bil, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem bil_add_right (x y y' : X → ℂ) : bil G x (y + y') = bil G x y + bil G x y' := by
  simp only [bil, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Through a symmetric kernel the bilinear coupling is symmetric. -/
theorem bil_comm (hG : Gᵀ = G) (x y : X → ℂ) : bil G y x = bil G x y := by
  unfold bil
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : G j i = G i j := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hG i) j
  rw [h]
  ring

/-- **(4)** The mutual term of two sources under a bilinear coupling through a symmetric kernel:
`B(x + y, x + y) - B(x, x) - B(y, y) = 2 B(x, y)`. -/
theorem bil_mutual (hG : Gᵀ = G) (x y : X → ℂ) :
    bil G (x + y) (x + y) - bil G x x - bil G y y = 2 * bil G x y := by
  rw [bil_add_left, bil_add_right, bil_add_right, bil_comm G hG x y]
  ring

/-- `B(kA JA, kB JB) = kA kB JA·G JB` for real profiles. -/
theorem bil_phased (kA kB : ℂ) (JA JB : X → ℝ) :
    bil G (phased kA JA) (phased kB JB) = kA * kB * ((JA ⬝ᵥ (G *ᵥ JB) : ℝ) : ℂ) := by
  simp only [bil, phased, dotProduct_eq_sum, mulVec_apply_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mutualTerm_eq (hG : Gᵀ = G) (kA kB : ℂ) (JA JB : X → ℝ) :
    mutualTerm G kA kB JA JB = exchangeSign kA kB * (JA ⬝ᵥ (G *ᵥ JB)) := by
  rw [mutualTerm, bil_mutual G hG, bil_phased, exchangeSign]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- **(4)** With `x = kA JA`, `y = kB JB` for real profiles `JA`, `JB`, the mutual term under a bilinear
coupling through a symmetric kernel is `-Re(kA kB) JA·G JB`. -/
theorem mutual_term (hG : Gᵀ = G) (JA JB : X → ℝ) (kA kB : ℂ) :
    let x : X → ℂ := fun i => kA * (JA i : ℂ)
    let y : X → ℂ := fun i => kB * (JB i : ℂ);
    -(1 / 2) * (bil G (x + y) (x + y) - bil G x x - bil G y y).re =
      exchangeSign kA kB * (JA ⬝ᵥ (G *ᵥ JB)) :=
  mutualTerm_eq G hG kA kB JA JB

/-- If all entries of the kernel and of the two profiles are positive, `JA·G JB > 0`. -/
theorem dot_pos_of_pos [Nonempty X] {JA JB : X → ℝ} (hGp : ∀ i j, 0 < G i j) (hA : ∀ i, 0 < JA i)
    (hB : ∀ i, 0 < JB i) : 0 < JA ⬝ᵥ (G *ᵥ JB) := by
  rw [dotProduct_eq_sum]
  refine Finset.sum_pos (fun i _ => mul_pos (hA i) ?_) Finset.univ_nonempty
  rw [mulVec_apply_sum]
  exact Finset.sum_pos (fun j _ => mul_pos (hGp i j) (hB j)) Finset.univ_nonempty

/-- **(5)** The sign of the mutual term: if `JA·G JB > 0` it is negative for two unmarked ends, positive
for two marks `c` with `c² = -1`, and negative for a mark `c` of modulus one and its conjugate. -/
theorem mutualTerm_sign (hG : Gᵀ = G) (JA JB : X → ℝ) (hD : 0 < JA ⬝ᵥ (G *ᵥ JB)) :
    mutualTerm G 1 1 JA JB < 0 ∧ (∀ c : ℂ, c ^ 2 = -1 → 0 < mutualTerm G c c JA JB) ∧
      ∀ c : ℂ, ‖c‖ = 1 → mutualTerm G c (star c) JA JB < 0 := by
  refine ⟨?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [mutualTerm_eq G hG, exchangeSign_one_one]
    linarith
  · rw [mutualTerm_eq G hG, exchangeSign_self_of_sq hc]
    linarith
  · rw [mutualTerm_eq G hG, exchangeSign_conj hc]
    linarith

/-- **(5)** The same, for a kernel and two profiles with positive entries. -/
theorem mutualTerm_sign_of_pos [Nonempty X] (hG : Gᵀ = G) {JA JB : X → ℝ} (hGp : ∀ i j, 0 < G i j)
    (hA : ∀ i, 0 < JA i) (hB : ∀ i, 0 < JB i) :
    mutualTerm G 1 1 JA JB < 0 ∧ (∀ c : ℂ, c ^ 2 = -1 → 0 < mutualTerm G c c JA JB) ∧
      ∀ c : ℂ, ‖c‖ = 1 → mutualTerm G c (star c) JA JB < 0 :=
  mutualTerm_sign G hG JA JB (dot_pos_of_pos G hGp hA hB)

/-! ## 6. The control: the Hermitian form -/

theorem herm_add_left (x x' y : X → ℂ) : herm G (x + x') y = herm G x y + herm G x' y := by
  simp only [herm, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem herm_add_right (x y y' : X → ℂ) : herm G x (y + y') = herm G x y + herm G x y' := by
  simp only [herm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem herm_mutual (x y : X → ℂ) :
    herm G (x + y) (x + y) - herm G x x - herm G y y = herm G x y + herm G y x := by
  rw [herm_add_left, herm_add_right, herm_add_right]
  ring

/-- `H(kA JA, kB JB) = k̄A kB JA·G JB` for real profiles. -/
theorem herm_phased (kA kB : ℂ) (JA JB : X → ℝ) :
    herm G (phased kA JA) (phased kB JB) = star kA * kB * ((JA ⬝ᵥ (G *ᵥ JB) : ℝ) : ℂ) := by
  simp only [herm, phased, star_mul', star_ofReal_eq, dotProduct_eq_sum, mulVec_apply_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hermMutualTerm_eq (hG : Gᵀ = G) (kA kB : ℂ) (JA JB : X → ℝ) :
    hermMutualTerm G kA kB JA JB = -(star kA * kB).re * (JA ⬝ᵥ (G *ᵥ JB)) := by
  rw [hermMutualTerm, herm_mutual, herm_phased, herm_phased, dot_symm G hG JA JB]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, re_star, im_star, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **(6)** With the Hermitian form the same mutual term is `-Re(k̄A kB) JA·G JB`. -/
theorem herm_mutual_term (hG : Gᵀ = G) (JA JB : X → ℝ) (kA kB : ℂ) :
    let x : X → ℂ := fun i => kA * (JA i : ℂ)
    let y : X → ℂ := fun i => kB * (JB i : ℂ);
    -(1 / 2) * (herm G (x + y) (x + y) - herm G x x - herm G y y).re =
      -(star kA * kB).re * (JA ⬝ᵥ (G *ᵥ JB)) :=
  hermMutualTerm_eq G hG kA kB JA JB

/-- **(6)** Under the Hermitian form two equal marks of modulus one have the sign of two unmarked ends. -/
theorem hermMutualTerm_equal_marks (hG : Gᵀ = G) {c : ℂ} (hc : ‖c‖ = 1) (JA JB : X → ℝ) :
    hermMutualTerm G c c JA JB = -(JA ⬝ᵥ (G *ᵥ JB)) := by
  rw [hermMutualTerm_eq G hG]
  have h : (star c * c).re = 1 := by
    rw [Complex.mul_re, re_star, im_star]
    linear_combination normSq_eq_one hc
  rw [h]
  ring

theorem re_star_mul_sub (a b : ℂ) : (star a * b).re - (a * b).re = 2 * (a.im * b.im) := by
  rw [Complex.mul_re, Complex.mul_re, re_star, im_star]
  ring

/-- **(6)** If `JA·G JB ≠ 0`, the bilinear and the Hermitian form give the same mutual term exactly when one
of the two phases is real: they differ exactly on two marked ends. -/
theorem mutualTerm_eq_herm_iff (hG : Gᵀ = G) (kA kB : ℂ) {JA JB : X → ℝ} (hD : JA ⬝ᵥ (G *ᵥ JB) ≠ 0) :
    mutualTerm G kA kB JA JB = hermMutualTerm G kA kB JA JB ↔ kA.im * kB.im = 0 := by
  rw [mutualTerm_eq G hG, hermMutualTerm_eq G hG, exchangeSign]
  have hs := re_star_mul_sub kA kB
  constructor
  · intro h
    have h' : -(kA * kB).re = -(star kA * kB).re := mul_right_cancel₀ hD h
    linarith
  · intro h
    have h' : (star kA * kB).re = (kA * kB).re := by linarith
    rw [h']

end Coupling

/-! ## 7. The theorem -/

/-- **(7) The sign of an exchange.** The amplitude of a pair takes the product `kA kB` of the phases of the
two ends; the level shift of a turn coupled to its own field is negative; the sign `-Re(kA kB)` is `-1` for
two unmarked ends, `+1` for two marks with `c² = -1` and `-1` for a mark of modulus one and its conjugate;
and under a bilinear coupling through a symmetric real kernel the mutual term of the two ends is that sign
times `JA·G JB`. -/
theorem exchange_sign :
    (∀ (J : Matrix (Fin 4) (Fin 4) ℂ) (kA kB : ℂ) (vA vB : Fin 4 → ℂ),
        amplitude J (kA • vA) (kB • vB) = kA * kB * amplitude J vA vB) ∧
    (RestEnergy.level + (5 / 38 : ℝ) ^ 5 =
        -((5 / 38 : ℝ) ^ 6 * RestEnergy.response RestEnergy.level) ∧
      0 < RestEnergy.response RestEnergy.level ∧ RestEnergy.level + (5 / 38 : ℝ) ^ 5 < 0) ∧
    (exchangeSign 1 1 = -1 ∧ (∀ c : ℂ, c ^ 2 = -1 → exchangeSign c c = 1) ∧
      ∀ c : ℂ, ‖c‖ = 1 → exchangeSign c (star c) = -1) ∧
    (∀ (X : Type u) [Fintype X] (G : Matrix X X ℝ), Gᵀ = G →
      (∀ x y : X → ℂ, bil G (x + y) (x + y) - bil G x x - bil G y y = 2 * bil G x y) ∧
      ∀ (JA JB : X → ℝ) (kA kB : ℂ),
        let x : X → ℂ := fun i => kA * (JA i : ℂ)
        let y : X → ℂ := fun i => kB * (JB i : ℂ);
        -(1 / 2) * (bil G (x + y) (x + y) - bil G x x - bil G y y).re =
          exchangeSign kA kB * (JA ⬝ᵥ (G *ᵥ JB))) :=
  ⟨fun J kA kB vA vB => amplitude_smul J kA kB vA vB, level_shift,
    ⟨exchangeSign_one_one, fun _ hc => exchangeSign_self_of_sq hc, fun _ hc => exchangeSign_conj hc⟩,
    fun _ _ G hG => ⟨bil_mutual G hG, fun JA JB kA kB => mutual_term G hG JA JB kA kB⟩⟩

end ClosedDescription.ExchangeSign
