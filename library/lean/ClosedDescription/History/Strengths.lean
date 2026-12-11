import Mathlib
import Problem.System
import ClosedDescription.History.RepeatedReturns

/-!
# The four strengths

Two sources at rest, the frame of the one turned against that of the other at one of four places: no
line of the system set apart, its last line, its last two lines, or the three others. In each sector
the law between the two has one strength, and the four strengths have one form (`sectorStrength`):

`g = [ t or t², times a², times m, times c ]^(1/k)`

* `t`: what is found on the `296` transitions of a source at rest; `t` when the two systems are found
  once together, `t²` when each is found once;
* `a`: what stays, or passes, of each at the meeting;
* `m`: the two among `n` things alike, the same one or different ones;
* `c`: the source's own history under the one norm;
* `k = 1` where the law holds a fact, `k = 2` where it holds the amplitude of one.

The pieces of the four sectors are definitions here; their derivation from the two assumptions is not
part of this module. What this module proves is that the four numbers defined in this way are enclosed
as stated:

* `strengthZero_enclosure`: `5.906152493e-39 < g₀ < 5.906152494e-39`;
* `strengthOne_enclosure`: `1.0268268587e-5 < g₁ < 1.0268268588e-5`;
* `strengthTwo_enclosure`: `137.035999177079 < 1/g₂ < 137.035999177080`;
* `strengthThree_enclosure`: `0.117851130197 < g₃ < 0.117851130198`.

`g₀` and `g₁` stand in their laws with the square of the unit of energy of one step; their ratio has no
unit (`ratio_enclosure`).

**The proofs.** `g₀` is a rational number. `g₃ = (1/72)^(1/2)`. `g₂` is the inverse of
`RepeatedReturns.inverseStrength`. `g₁ = (9/10) W / 296²` with `W = z F'(z)/16` at `z = √H`, `H` the
overlap of the ten pairs of lines: with `ε = 9/16000` the overlap is `H = (10/√(A B))³`,
`A = Σ_t e^(−ε t)`, `B = Σ_t e^(ε t)` over the ten spans `t`, that is `A = S(e^(−ε))`,
`B = S(e^ε)` with the polynomial `S(x) = 3x + 2x² + x³ + x¹⁶ + x¹⁷ + x¹⁸ + x¹⁹` (`overlap_eq_spanSum`,
`spanSum_eq`). The five terms of the exponential series with the remainder bound of `Real.exp_bound`
enclose `e^(±ε)` to eighteen digits (`exp_quarter_bounds`, `exp_neg_quarter_bounds`); `S` is
increasing on `x ≥ 0` (`spanSum_mono`), so `A` and `B` are enclosed (`spanSum_neg_bounds`,
`spanSum_pos_bounds`), and with them `H` to fifteen digits (`overlap_bounds`). For `W` the derivative
`F'(z) = [(4z³ + 5z⁴) D(z) − (z⁴ + z⁵) D'(z)] / D(z)²`, `D(z) = 16 − 8z − 3z² − 3z³`
(`Fz_hasDerivAt`) gives `W = (64z⁴ + 56z⁵ − 38z⁶ − 12z⁷ − 6z⁸) / (16 D(z)²)`; on the enclosure of
`z = √H` the numerator and `D` are enclosed term by term, and `W` to thirteen digits
(`stepNorm_bounds`).

Thing: two systems at rest; a complete return (a first return to a turn with its three records).
Unknown: the numbers.
Uses: `RepeatedReturns`; layer 3.
Gives: `Strengths.sectorStrength` (one form); `Strengths.strengthZero` to `Strengths.strengthThree` with their enclosures.
-/

namespace ClosedDescription.Strengths

open ClosedDescription.RepeatedReturns

/-- The strength of a sector from its pieces. -/
noncomputable def sectorStrength (t a m c : ℝ) (once : Bool) (k : ℕ) : ℝ :=
  ((if once then t else t ^ 2) * a ^ 2 * m * c) ^ (1 / (k : ℝ))

/-! ## The one form for `k = 1` and `k = 2` -/

/-- Where the law holds a fact (`k = 1`) the strength is the product of the pieces. -/
theorem sectorStrength_one (t a m c : ℝ) (once : Bool) :
    sectorStrength t a m c once 1 = (if once then t else t ^ 2) * a ^ 2 * m * c := by
  unfold sectorStrength
  simp only [Nat.cast_one, div_one, Real.rpow_one]

/-- Where the law holds the amplitude of a fact (`k = 2`) the strength is the square root of the
product of the pieces. -/
theorem sectorStrength_two (t a m c : ℝ) (once : Bool) :
    sectorStrength t a m c once 2 = Real.sqrt ((if once then t else t ^ 2) * a ^ 2 * m * c) := by
  unfold sectorStrength
  rw [Real.sqrt_eq_rpow]
  norm_num

theorem sectorStrength_false_one (t a m c : ℝ) :
    sectorStrength t a m c false 1 = t ^ 2 * a ^ 2 * m * c := by
  rw [sectorStrength_one, ite_eq_right Bool.false_ne_true]

theorem sectorStrength_true_one (t a m c : ℝ) :
    sectorStrength t a m c true 1 = t * a ^ 2 * m * c := by
  rw [sectorStrength_one, ite_eq_left rfl]

theorem sectorStrength_true_two (t a m c : ℝ) :
    sectorStrength t a m c true 2 = Real.sqrt (t * a ^ 2 * m * c) := by
  rw [sectorStrength_two, ite_eq_left rfl]

/-! ## The overlap of the ten pairs of lines -/

/-- One span `t` in quarters of a turn at the weight `9/4000` of a step: `e^(εt) = (e^ε)^t`,
`ε = 9/16000`. -/
theorem exp_span (t : ℕ) : Real.exp ((stepWeight : ℝ) * t / 4) = Real.exp (9 / 16000) ^ t := by
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [stepWeight]
  push_cast
  ring

theorem exp_neg_span (t : ℕ) :
    Real.exp (-((stepWeight : ℝ) * t / 4)) = Real.exp (-(9 / 16000)) ^ t := by
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [stepWeight]
  push_cast
  ring

/-- The sum over the ten spans of the powers `x^t`. -/
noncomputable def spanSum (x : ℝ) : ℝ := (spans.map fun t : ℕ => x ^ t).sum

/-- `H = (10/√(S(e^(−ε)) S(e^ε)))³`. -/
theorem overlap_eq_spanSum : overlap =
    (10 / Real.sqrt (spanSum (Real.exp (-(9 / 16000))) * spanSum (Real.exp (9 / 16000)))) ^ 3 := by
  simp only [overlap, spanSum, exp_neg_span, exp_span]

/-- The ten spans `1, 1, 1, 2, 2, 3, 16, 17, 18, 19`. -/
theorem spanSum_eq (x : ℝ) :
    spanSum x = 3 * x + 2 * x ^ 2 + x ^ 3 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19 := by
  simp only [spanSum, spans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem spanSum_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : spanSum x ≤ spanSum y := by
  rw [spanSum_eq, spanSum_eq]
  have h2 := pow_le_pow_left₀ hx hxy 2
  have h3 := pow_le_pow_left₀ hx hxy 3
  have h16 := pow_le_pow_left₀ hx hxy 16
  have h17 := pow_le_pow_left₀ hx hxy 17
  have h18 := pow_le_pow_left₀ hx hxy 18
  have h19 := pow_le_pow_left₀ hx hxy 19
  linarith

/-- `e^ε`, `ε = 9/16000`, from the first five terms of the exponential series and the remainder
`ε⁵/100`. -/
theorem exp_quarter_bounds : (1.0005626582327922567458 : ℝ) ≤ Real.exp (9 / 16000) ∧
    Real.exp (9 / 16000) ≤ 1.0005626582327922578721 := by
  have hx : |(9 / 16000 : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16000)]; norm_num
  obtain ⟨h1, h2⟩ := abs_le.mp (Real.exp_bound hx (n := 5) (by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16000)] at h1 h2
  generalize Real.exp (9 / 16000) = y at h1 h2 ⊢
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

/-- `e^(−ε)` in the same way. -/
theorem exp_neg_quarter_bounds : (0.9994376581734660848708 : ℝ) ≤ Real.exp (-(9 / 16000)) ∧
    Real.exp (-(9 / 16000)) ≤ 0.9994376581734660859971 := by
  have hx : |(-(9 / 16000) : ℝ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16000)]; norm_num
  obtain ⟨h1, h2⟩ := abs_le.mp (Real.exp_bound hx (n := 5) (by norm_num))
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16000)] at h1 h2
  generalize Real.exp (-(9 / 16000)) = y at h1 h2 ⊢
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

/-- `A = S(e^(−ε))`. -/
theorem spanSum_neg_bounds :
    (9.955197110453348492329098 : ℝ) ≤ spanSum (Real.exp (-(9 / 16000))) ∧
      spanSum (Real.exp (-(9 / 16000))) ≤ 9.955197110453348581695285 := by
  obtain ⟨h1, h2⟩ := exp_neg_quarter_bounds
  constructor
  · calc (9.955197110453348492329098 : ℝ) ≤ spanSum 0.9994376581734660848708 := by
          rw [spanSum_eq]; norm_num
      _ ≤ spanSum (Real.exp (-(9 / 16000))) := spanSum_mono (by norm_num) h1
  · calc spanSum (Real.exp (-(9 / 16000))) ≤ spanSum 0.9994376581734660859971 :=
          spanSum_mono (Real.exp_pos _).le h2
      _ ≤ 9.955197110453348581695285 := by rw [spanSum_eq]; norm_num

/-- `B = S(e^ε)`. -/
theorem spanSum_pos_bounds :
    (10.045198400566696519833023 : ℝ) ≤ spanSum (Real.exp (9 / 16000)) ∧
      spanSum (Real.exp (9 / 16000)) ≤ 10.045198400566696610681724 := by
  obtain ⟨h1, h2⟩ := exp_quarter_bounds
  constructor
  · calc (10.045198400566696519833023 : ℝ) ≤ spanSum 1.0005626582327922567458 := by
          rw [spanSum_eq]; norm_num
      _ ≤ spanSum (Real.exp (9 / 16000)) := spanSum_mono (by norm_num) h1
  · calc spanSum (Real.exp (9 / 16000)) ≤ spanSum 1.0005626582327922578721 :=
          spanSum_mono (Real.exp_pos _).le h2
      _ ≤ 10.045198400566696610681724 := by rw [spanSum_eq]; norm_num

/-- The overlap to fifteen digits: `0.999971049329686 < H < 0.999971049329687`. -/
theorem overlap_bounds : (0.999971049329686 : ℝ) < overlap ∧ overlap < 0.999971049329687 := by
  rw [overlap_eq_spanSum]
  obtain ⟨a1, a2⟩ := spanSum_neg_bounds
  obtain ⟨b1, b2⟩ := spanSum_pos_bounds
  generalize spanSum (Real.exp (-(9 / 16000))) = A at a1 a2 ⊢
  generalize spanSum (Real.exp (9 / 16000)) = B at b1 b2 ⊢
  have hX1 : (9.955197110453348492329098 : ℝ) * 10.045198400566696519833023 ≤ A * B :=
    mul_le_mul a1 b1 (by norm_num) (le_trans (by norm_num) a1)
  have hX2 : A * B ≤ (9.955197110453348581695285 : ℝ) * 10.045198400566696610681724 :=
    mul_le_mul a2 b2 (le_trans (by norm_num) b1) (by norm_num)
  have hs1 : (10.00009650409695671885 : ℝ) ≤ Real.sqrt (A * B) :=
    Real.le_sqrt_of_sq_le ((show (10.00009650409695671885 : ℝ) ^ 2 ≤
      9.955197110453348492329098 * 10.045198400566696519833023 by norm_num).trans hX1)
  have hs2 : Real.sqrt (A * B) ≤ 10.00009650409695680897 :=
    calc Real.sqrt (A * B) ≤ Real.sqrt (10.00009650409695680897 ^ 2) :=
          Real.sqrt_le_sqrt (hX2.trans (by norm_num))
      _ = 10.00009650409695680897 := Real.sqrt_sq (by norm_num)
  generalize Real.sqrt (A * B) = s at hs1 hs2 ⊢
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by norm_num) hs1
  constructor
  · calc (0.999971049329686 : ℝ) < (10 / 10.00009650409695680897) ^ 3 := by norm_num
      _ ≤ (10 / s) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (div_le_div_of_nonneg_left (by norm_num) hs0 hs2) 3
  · calc (10 / s) ^ 3 ≤ (10 / 10.00009650409695671885) ^ 3 :=
          pow_le_pow_left₀ (div_nonneg (by norm_num) hs0.le)
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs1) 3
      _ < 0.999971049329687 := by norm_num

/-- A finer enclosure of the overlap of the ten pairs of lines. -/
theorem overlap_enclosure_fine : (0.9999710493296 : ℝ) < overlap ∧ overlap < 0.9999710493298 :=
  ⟨lt_trans (by norm_num) overlap_bounds.1, lt_trans overlap_bounds.2 (by norm_num)⟩

/-! ## The norm of one step -/

/-- The derivative of `F(z) = z⁴(1 + z)/D(z)`, `D(z) = 16 − 8z − 3z² − 3z³`, wherever `D(z) ≠ 0`. -/
theorem Fz_hasDerivAt (z : ℝ) (hD : 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 ≠ 0) :
    HasDerivAt Problem.System.Fz
      (((4 * z ^ 3 + 5 * z ^ 4) * (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) -
        (z ^ 4 + z ^ 5) * (-8 - 6 * z - 9 * z ^ 2)) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ^ 2) z := by
  have hFz : Problem.System.Fz =
      fun w : ℝ => (w ^ 4 + w ^ 5) / (16 - 8 * w - 3 * w ^ 2 - 3 * w ^ 3) := by
    funext w
    unfold Problem.System.Fz
    ring
  have hN : HasDerivAt (fun w : ℝ => w ^ 4 + w ^ 5) (4 * z ^ 3 + 5 * z ^ 4) z := by
    have h := (hasDerivAt_pow 4 z).add (hasDerivAt_pow 5 z)
    convert h using 1
  have hD' : HasDerivAt (fun w : ℝ => 16 - 8 * w - 3 * w ^ 2 - 3 * w ^ 3)
      (-8 - 6 * z - 9 * z ^ 2) z := by
    have h := (((hasDerivAt_const z (16 : ℝ)).sub ((hasDerivAt_id' z).const_mul 8)).sub
      ((hasDerivAt_pow 2 z).const_mul 3)).sub ((hasDerivAt_pow 3 z).const_mul 3)
    convert h using 1
    norm_num
    ring
  rw [hFz]
  exact hN.fun_div hD' hD

/-- The norm of one step of a return at the weight `√H` of a step: `z F'(z) / 16` at `z = √H`. -/
noncomputable def stepNorm : ℝ :=
  Real.sqrt overlap * deriv Problem.System.Fz (Real.sqrt overlap) / 16

/-- `W` to thirteen digits: `0.9996273561503 < W < 0.9996273561505`. -/
theorem stepNorm_bounds : (0.9996273561503 : ℝ) < stepNorm ∧ stepNorm < 0.9996273561505 := by
  obtain ⟨hH1, hH2⟩ := overlap_bounds
  have hz1 : (0.9999855245600738 : ℝ) ≤ Real.sqrt overlap :=
    Real.le_sqrt_of_sq_le
      ((show (0.9999855245600738 : ℝ) ^ 2 ≤ 0.999971049329686 by norm_num).trans hH1.le)
  have hz2 : Real.sqrt overlap ≤ 0.9999855245600744 :=
    calc Real.sqrt overlap ≤ Real.sqrt (0.9999855245600744 ^ 2) :=
          Real.sqrt_le_sqrt (hH2.le.trans (by norm_num))
      _ = 0.9999855245600744 := Real.sqrt_sq (by norm_num)
  unfold stepNorm
  generalize Real.sqrt overlap = z at hz1 hz2 ⊢
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz1
  have p2 := pow_le_pow_left₀ (by norm_num) hz1 2
  have p3 := pow_le_pow_left₀ (by norm_num) hz1 3
  have p4 := pow_le_pow_left₀ (by norm_num) hz1 4
  have p5 := pow_le_pow_left₀ (by norm_num) hz1 5
  have p6 := pow_le_pow_left₀ (by norm_num) hz1 6
  have p7 := pow_le_pow_left₀ (by norm_num) hz1 7
  have p8 := pow_le_pow_left₀ (by norm_num) hz1 8
  have q2 := pow_le_pow_left₀ hz0 hz2 2
  have q3 := pow_le_pow_left₀ hz0 hz2 3
  have q4 := pow_le_pow_left₀ hz0 hz2 4
  have q5 := pow_le_pow_left₀ hz0 hz2 5
  have q6 := pow_le_pow_left₀ hz0 hz2 6
  have q7 := pow_le_pow_left₀ hz0 hz2 7
  have q8 := pow_le_pow_left₀ hz0 hz2 8
  norm_num at p2 p3 p4 p5 p6 p7 p8 q2 q3 q4 q5 q6 q7 q8
  have hD1 : 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 ≤ 2.0003329326038514 := by linarith
  have hD2 : (2.0003329326038375 : ℝ) ≤ 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 := by linarith
  have hN1 : (63.9974523129361 : ℝ) ≤
      64 * z ^ 4 + 56 * z ^ 5 - 38 * z ^ 6 - 12 * z ^ 7 - 6 * z ^ 8 := by linarith
  have hN2 : 64 * z ^ 4 + 56 * z ^ 5 - 38 * z ^ 6 - 12 * z ^ 7 - 6 * z ^ 8 ≤
      (63.9974523129367 : ℝ) := by linarith
  have hD0 : 0 < 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 := lt_of_lt_of_le (by norm_num) hD2
  rw [(Fz_hasDerivAt z hD0.ne').deriv]
  have hW : z * (((4 * z ^ 3 + 5 * z ^ 4) * (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) -
        (z ^ 4 + z ^ 5) * (-8 - 6 * z - 9 * z ^ 2)) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ^ 2) / 16 =
      (64 * z ^ 4 + 56 * z ^ 5 - 38 * z ^ 6 - 12 * z ^ 7 - 6 * z ^ 8) /
        (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ^ 2 / 16 := by
    ring
  rw [hW, div_div]
  generalize 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 = D at hD0 hD1 hD2 ⊢
  generalize 64 * z ^ 4 + 56 * z ^ 5 - 38 * z ^ 6 - 12 * z ^ 7 - 6 * z ^ 8 = N at hN1 hN2 ⊢
  have hS1 : (2.0003329326038375 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD2 2
  have hS2 : D ^ 2 ≤ (2.0003329326038514 : ℝ) ^ 2 := pow_le_pow_left₀ hD0.le hD1 2
  have hP : 0 < D ^ 2 * 16 := mul_pos (pow_pos hD0 2) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hP]
    linarith
  · rw [div_lt_iff₀ hP]
    linarith

/-- `0.99962735614 < z F'(z)/16 < 0.99962735616`. -/
theorem stepNorm_enclosure : (0.99962735614 : ℝ) < stepNorm ∧ stepNorm < 0.99962735616 :=
  ⟨lt_trans (by norm_num) stepNorm_bounds.1, lt_trans stepNorm_bounds.2 (by norm_num)⟩

/-! ## The four strengths -/

/-- What passes of the whole frame of a system at rest through one complete return on each of the three
lines outside the plane: `(2/5)^48 (295/296)^9`. -/
noncomputable def framePassage : ℝ := (2 / 5) ^ 48 * (295 / 296) ^ 9

/-- No line set apart: every transition; the whole frame passes anew at every meeting of a complete
return; the whole frame is one. -/
noncomputable def strengthZero : ℝ := sectorStrength 1 framePassage 1 1 false 1

/-- The last line set apart: one step of each, `1/296` for each; all of the source in the exchange; the
two on different ones of ten; one step of a return. -/
noncomputable def strengthOne : ℝ := sectorStrength (1 / 296) 1 (9 / 10) stepNorm false 1

/-- The last two lines set apart: the `60` transitions along the source's own line among the `296`;
`3/5` stays among five lines; the two on the same one of ten; the line of a step with its history. -/
noncomputable def strengthTwo (e : ZMod 2) : ℝ :=
  sectorStrength (60 / 296) (3 / 5) (1 / 10)
    ((1 + 296 + repeatedReturns e) / (1 + 296 + repeatedReturns e - (stepWeight : ℝ) * overlap)) true 1

/-- The three others set apart: every transition; `1/3` stays among three lines; the two exchange the
same one of eight; the law holds the amplitude. -/
noncomputable def strengthThree : ℝ := sectorStrength 1 (1 / 3) (1 / 8) 1 true 2

theorem strengthZero_eq : strengthZero = (2 / 5) ^ 96 * (295 / 296) ^ 18 := by
  rw [strengthZero, sectorStrength_false_one, framePassage]
  ring

theorem strengthOne_eq : strengthOne = (9 / 10) * stepNorm / 296 ^ 2 := by
  rw [strengthOne, sectorStrength_false_one]
  ring

/-- The strength of the third sector is the inverse of `RepeatedReturns.inverseStrength`. -/
theorem strengthTwo_eq (e : ZMod 2) : strengthTwo e = (inverseStrength e)⁻¹ := by
  have hN : (0 : ℝ) < repeatedReturns e := lt_trans (by norm_num) (repeatedReturns_enclosure e).1
  have hx : (1 + 296 + repeatedReturns e : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 1 + 296 + repeatedReturns e := by linarith
    exact this.ne'
  rw [strengthTwo, inverseStrength, sectorStrength_true_one, one_sub_div hx, mul_inv, inv_div,
    inv_div]
  congr 1
  norm_num

/-- `g₃ = (1/72)^(1/2)`. -/
theorem strengthThree_eq : strengthThree = Real.sqrt (1 / 72) := by
  rw [strengthThree, sectorStrength_true_two]
  norm_num

theorem strengthThree_sq : strengthThree ^ 2 = 1 / 72 := by
  rw [strengthThree_eq, Real.sq_sqrt (by norm_num)]

/-- `5.906152493e-39 < g₀ < 5.906152494e-39`. -/
theorem strengthZero_enclosure :
    (5.906152493e-39 : ℝ) < strengthZero ∧ strengthZero < 5.906152494e-39 := by
  rw [strengthZero_eq]
  constructor <;> norm_num

/-- `1.0268268587e-5 < g₁ < 1.0268268588e-5`. -/
theorem strengthOne_enclosure :
    (1.0268268587e-5 : ℝ) < strengthOne ∧ strengthOne < 1.0268268588e-5 := by
  rw [strengthOne_eq]
  obtain ⟨h1, h2⟩ := stepNorm_enclosure
  constructor
  · calc (1.0268268587e-5 : ℝ) < 9 / 10 * 0.99962735614 / 296 ^ 2 := by norm_num
      _ < 9 / 10 * stepNorm / 296 ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 (by norm_num)) (by norm_num)
  · calc 9 / 10 * stepNorm / 296 ^ 2 < 9 / 10 * 0.99962735616 / 296 ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 (by norm_num)) (by norm_num)
      _ < 1.0268268588e-5 := by norm_num

/-- `137.035999177079 < 1/g₂ < 137.035999177080`. -/
theorem strengthTwo_enclosure (e : ZMod 2) :
    (137.035999177079 : ℝ) < (strengthTwo e)⁻¹ ∧ (strengthTwo e)⁻¹ < 137.035999177080 := by
  rw [strengthTwo_eq, inv_inv]
  exact inverseStrength_enclosure e

/-- `0.117851130197 < g₃ < 0.117851130198`. -/
theorem strengthThree_enclosure :
    (0.117851130197 : ℝ) < strengthThree ∧ strengthThree < 0.117851130198 := by
  rw [strengthThree_eq]
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- The two strengths that stand with the square of the unit of energy, one over the other:
`5.7518484e-34 < g₀/g₁ < 5.7518485e-34`. -/
theorem ratio_enclosure :
    (5.7518484e-34 : ℝ) < strengthZero / strengthOne ∧ strengthZero / strengthOne < 5.7518485e-34 := by
  obtain ⟨h1, h2⟩ := strengthOne_enclosure
  have hpos : (0 : ℝ) < strengthOne := lt_trans (by norm_num) h1
  rw [strengthZero_eq]
  constructor
  · rw [lt_div_iff₀ hpos]
    calc (5.7518484e-34 : ℝ) * strengthOne < 5.7518484e-34 * 1.0268268588e-5 :=
          mul_lt_mul_of_pos_left h2 (by norm_num)
      _ < (2 / 5) ^ 96 * (295 / 296) ^ 18 := by norm_num
  · rw [div_lt_iff₀ hpos]
    calc (2 / 5 : ℝ) ^ 96 * (295 / 296) ^ 18 < 5.7518485e-34 * 1.0268268587e-5 := by norm_num
      _ < 5.7518485e-34 * strengthOne := mul_lt_mul_of_pos_left h1 (by norm_num)

end ClosedDescription.Strengths
