import ClosedDescription.Ends.EndpointWeights.Labels
import ClosedDescription.Ends.EndpointWeights.Frames
import ClosedDescription.Ends.EndpointWeights.Pairing
import ClosedDescription.Ends.EndpointWeights.Chain
import ClosedDescription.Ends.EndpointWeights.Junction
import ClosedDescription.Ends.EndpointWeights.Walk
import ClosedDescription.Ends.EndpointWeights.Colour

/-!
# Endpoint and first-return weights

A turn enters the origin along `k` and leaves along `h`. Its four markings `∅`, `{h}`, `{h, k}`, `C`
(`d = 0, 1, 2, 3`) set apart none, one, two or the three other lines. For each marking the two ends of a
return register a weight

`π_d = s_d · Tr[Π_d (T_d ⊗ T_d)] · c_d`, `T_d = (a_d/n_d) 1`,

with `s_d` the stationary share of the transitions on which the marking can register, `Π_d` the test of
the two recorded labels, `a_d` the return modulus at the junction, `n_d` the number of labels alike and
`c_d` the recurrence factor (of the strengths, not of this chapter). This chapter derives every piece
from the walk of the sixteen joint outcomes:

* **the test**: the effects for equal and unequal labels are forced to be `Π₊ = Σ_p |pp⟩⟨pp|` and
  `Π₋ = 1 - Π₊`; equality is tested where the participant pairing squares to `+1` (`d = 2, 3`), inequality
  at `d = 1`, the sole label at `d = 0`; `Tr[Π₊ (T ⊗ T)] = a²/n`, `Tr[Π₋ (T ⊗ T)] = a²(1 - 1/n)`;
* **the shares**: `R₃` leaves all `M = 296` retained transitions unchanged, `R₂` the `M_h = 60` along
  `h`, `R₁` and `R₀` none; the traced chain on the retained transitions is bistochastic with constant
  fixed vectors, so a set of `M'` of them has the share `M'/M`: `s₃ = 1`, `s₂ = 60/296`,
  `s₁ = 1/296²`, `s₀ = 1`;
* **the junction**: matched with the walk (`9/250` for the same destination at both ends, `1/72` for a
  specified mark per stop, from the crossing-free returns `s = 1/13`), both junction phases are `π`, so
  `a₁ = 1`, `a₂ = 3/5`, `a₃ = 1/3`; the labels alike are `n₂ = 10`, `n₃ = 8` (and `n₁ = 10`, `n₀ = 1`),
  the only positive integer solutions within `n ≤ 16`.

The values: `π₀ = a₀² c₀`, `π₁ = (1/296)² (9/10) c₁`, `π₂ = (60/296)(9/250) c₂`, `π₃ = c₃/72`
(`weightZero_eq` to `weightThree_eq`); the strength of the three-line sector is the amplitude
`π₃^{1/2} = k = 1/√72` (`strengthThree_eq_k`).

Thing: the four markings of a turn; the two ends of a return, each recording a label.
Unknown: the weight `π_d` registered by the two ends.
Uses: `Problem.Graph.B`, `Problem.FirstSteps.P12a_counts`; `RestEnergy.turnWalk`, `RestEnergy.sourceArrivals`, `RestEnergy.turnWalk_fixed_const`, `RestEnergy.turnWalk_row_sum`, `RestEnergy.turnWalk_col_sum`; `Problem.Returns.Phi_identity`, `Problem.Returns.coeff_mul_Q2`; `Problem.System.PhiC`, `Problem.System.P12b_third`; `Problem.Unit.freeXi`; `Problem.Words.sq_list`; the explicit frame of `Problem.Pair`; `Problem.Charges.sixQ`, `Problem.Charges.PD`.
Gives: `EndpointWeights.weightZero` to `EndpointWeights.weightThree` with `EndpointWeights.weightZero_eq` to `EndpointWeights.weightThree_eq`; `EndpointWeights.share_counts`; `EndpointWeights.LabelTest.plus_eq`; `EndpointWeights.trace_plus_uniform`, `EndpointWeights.trace_minus_uniform`; `EndpointWeights.traced_fixed_const`, `EndpointWeights.resolvent_split`; `EndpointWeights.hasSum_crossingFree`; `EndpointWeights.junction_phases`; `EndpointWeights.selection_second`, `EndpointWeights.joint_solution`; `EndpointWeights.kOct_sq`, `EndpointWeights.strengthThree_eq_k`.
-/

namespace ClosedDescription.EndpointWeights

open Matrix
open scoped Kronecker

noncomputable section

/-! ## The shares -/

/-- The stationary shares `s₀ = 1`, `s₁ = 1/M²`, `s₂ = M_h/M`, `s₃ = M/M`, `M = 296`, `M_h = 60`. -/
def share : Fin 4 → ℝ := ![1, (1 / 296) ^ 2, 60 / 296, 296 / 296]

/-- **The shares from the counts**: `s₃ = |M'₃|/M`, `s₂ = |M'₂|/M` with the transitions left unchanged,
`s₁ = (1/M)²` for the two independent endpoint types. -/
theorem share_counts (h : Fin 5) :
    share 3 = ((unchangedTurns h 3).card : ℝ) / (Problem.FirstSteps.firstSteps h).card ∧
      share 2 = ((unchangedTurns h 2).card : ℝ) / (Problem.FirstSteps.firstSteps h).card ∧
        share 1 = (1 / ((Problem.FirstSteps.firstSteps h).card : ℝ)) ^ 2 ∧ share 0 = 1 := by
  obtain ⟨c3, c2, -, -⟩ := card_unchangedTurns h
  obtain ⟨-, hM, -⟩ := Problem.FirstSteps.P12a_counts h
  rw [c3, c2, hM]
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- `s₃ = 1`. -/
theorem share_three : share 3 = 1 := by norm_num [share]

/-! ## The weights -/

/-- **The registered weight** `π = s · Tr[Π (T ⊗ T)] · c` with `T = (a/n) 1`. -/
def registeredWeight (s : ℝ) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ) : ℝ :=
  s * trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a)) * c

/-- `d = 0`: the sole label, `n₀ = 1`, `Π₀ = 1`; the return modulus `a₀` and the recurrence factor
`c₀` are those of the strengths. -/
def weightZero (a0 c : ℝ) : ℝ := registeredWeight (share 0) 1 1 a0 c

/-- `d = 1`: unequal labels among `n₁ = 10`, `a₁ = a(1) = 1`. -/
def weightOne (c : ℝ) : ℝ := registeredWeight (share 1) 10 (1 - plusEffect 10 ℝ) (retModulus 1 Real.pi) c

/-- `d = 2`: equal labels among `n₂ = 10` at five lines, `a₂ = a(5)` at the reflection. -/
def weightTwo (c : ℝ) : ℝ := registeredWeight (share 2) 10 (plusEffect 10 ℝ) (retModulus 5 Real.pi) c

/-- `d = 3`: equal labels among `n₃ = 8` at three lines, `a₃ = a(3)` at the reflection. -/
def weightThree (c : ℝ) : ℝ := registeredWeight (share 3) 8 (plusEffect 8 ℝ) (retModulus 3 Real.pi) c

/-- The form `π = s c a² rank Π / n²` (`rank Π₊ = n`, `rank Π₋ = n² - n`). -/
theorem registeredWeight_plus (s : ℝ) (n : ℕ) (hn : n ≠ 0) (a c : ℝ) :
    registeredWeight s n (plusEffect n ℝ) a c = s * c * a ^ 2 * (n / (n : ℝ) ^ 2) := by
  rw [registeredWeight, trace_plus_uniform hn]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

theorem registeredWeight_minus (s : ℝ) (n : ℕ) (hn : n ≠ 0) (a c : ℝ) :
    registeredWeight s n (1 - plusEffect n ℝ) a c = s * c * a ^ 2 * (((n : ℝ) ^ 2 - n) / (n : ℝ) ^ 2) := by
  rw [registeredWeight, trace_minus_uniform hn]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  try ring

/-- **`π₀ = a₀² c₀`.** -/
theorem weightZero_eq (a0 c : ℝ) : weightZero a0 c = a0 ^ 2 * c := by
  rw [weightZero, registeredWeight, Matrix.one_mul, trace_kronecker]
  simp only [uniformEnd, trace_smul, trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, share,
    Matrix.cons_val_zero]
  ring

/-- **`π₁ = (1/296)² (9/10) c₁`.** -/
theorem weightOne_eq (c : ℝ) : weightOne c = (1 / 296) ^ 2 * (9 / 10) * c := by
  rw [weightOne, registeredWeight_minus _ _ (by norm_num), retModulus_values.1]
  simp only [share]
  norm_num
  try ring

/-- **`π₂ = (60/296)(9/250) c₂`.** -/
theorem weightTwo_eq (c : ℝ) : weightTwo c = (60 / 296) * (9 / 250) * c := by
  rw [weightTwo, registeredWeight_plus _ _ (by norm_num), retModulus_values.2.1]
  simp only [share]
  norm_num
  try ring

/-- **`π₃ = c₃/72`.** -/
theorem weightThree_eq (c : ℝ) : weightThree c = (1 / 72) * c := by
  rw [weightThree, registeredWeight_plus _ _ (by norm_num), retModulus_values.2.2]
  simp only [share]
  norm_num
  try ring

/-- **The fractions on the solution**: `(rank Π_d/n_d²) = (1, 9/10, 1/10, 1/8)`, times `a_d²`:
`9/10`, `9/250`, `1/72`. -/
theorem fractions_on_solution :
    ((1 : ℝ) / 1, ((10 : ℝ) ^ 2 - 10) / 10 ^ 2, (10 : ℝ) / 10 ^ 2, (8 : ℝ) / 8 ^ 2) =
        (1, 9 / 10, 1 / 10, 1 / 8) ∧
      (1 : ℝ) ^ 2 * (9 / 10) = 9 / 10 ∧ (3 / 5 : ℝ) ^ 2 * (1 / 10) = 9 / 250 ∧
        (1 / 3 : ℝ) ^ 2 * (1 / 8) = 1 / 72 := by
  norm_num

/-- At `d = 2` the subnormalized end state is `T₂ = (3/50) 1₁₀`, the weight `p_y = 3/50` of each
destination. -/
theorem endState_two : (3 / 5 : ℝ) / 10 = 3 / 50 := by norm_num

/-- **The strength of the three-line sector is the amplitude**: `g₃ = π₃^{1/2} = k` (with `c₃ = 1`);
the other three are the weights themselves. -/
theorem strengthThree_eq_k : Real.sqrt (weightThree 1) = kOct := by
  rw [weightThree_eq, mul_one, ← kOct_sq, Real.sqrt_sq kOct_pos.le]

/-! ## The poles of the traced chain and of the full chain -/

open ClosedDescription.RestEnergy in
theorem onesM_mul_traced (h : Fin 5) :
    (onesM : Matrix (Retained h) (Retained h) ℚ) * traced h = onesM := by
  ext β α
  simp only [onesM, Matrix.mul_apply, Matrix.of_apply, one_mul]
  exact traced_col_sum h α

theorem traced_mul_onesM (h : Fin 5) :
    traced h * (onesM : Matrix (Retained h) (Retained h) ℚ) = onesM := by
  ext β α
  simp only [onesM, Matrix.mul_apply, Matrix.of_apply, mul_one]
  exact traced_row_sum h β

instance (h : Fin 5) : Nonempty (Retained h) :=
  Fintype.card_pos_iff.1 (by rw [card_retained]; norm_num)

/-- **The unit eigenvalue of the traced chain is simple**: `N(1) = 1 - P + Q` is invertible. -/
theorem traced_N_one (h : Fin 5) : (Nmat (traced h) 1).det ≠ 0 :=
  det_N_one_ne_zero (traced h) (onesM_mul_traced h) (traced_fixed_const h)

/-- **`G(z) = 𝟙𝟙ᵀ/(M(1 - z)) + R(z)`** for the traced chain. -/
theorem traced_resolvent (h : Fin 5) (z : ℚ) (hz : z ≠ 1) (hN : IsUnit (Nmat (traced h) z).det) :
    (1 - z • traced h)⁻¹ = (1 - z)⁻¹ • Qproj + (Nmat (traced h) z)⁻¹ * (1 - Qproj) :=
  resolvent_split (traced h) (traced_mul_onesM h) (onesM_mul_traced h) z hz hN

/-- **The pole of a sum over `M'` retained turns is `|M'|/296`.** -/
theorem traced_pole_sum (h : Fin 5) (z : ℚ) (hz : z ≠ 1) (hN : IsUnit (Nmat (traced h) z).det)
    (S : Finset (Retained h)) :
    ∑ α ∈ S, ((1 - z • traced h)⁻¹ - 1) α α =
      (S.card / 296) * (1 - z)⁻¹ + ∑ α ∈ S, (Rreg (traced h) z - 1) α α := by
  rw [pole_sum (traced h) (traced_mul_onesM h) (onesM_mul_traced h) z hz hN S, card_retained]
  norm_num

/-- On the traced chain the marked turns `T` give `1ᵀ P Δ_T 1 = |T|`. -/
theorem traced_sum_marked (h : Fin 5) (T : Finset (Retained h)) :
    ∑ α ∈ T, ∑ β, traced h β α = T.card := by
  simp [traced_col_sum]

/-- **The same sixty turns**: `60/320` per full step and `60/296` per retained turn. -/
theorem sixty_fractions (h : Fin 5) :
    ((unchangedTurns h 2).card : ℚ) / 320 = 3 / 16 ∧ ((unchangedTurns h 2).card : ℚ) / 296 = 15 / 74 := by
  rw [(card_unchangedTurns h).2.1]
  norm_num

open ClosedDescription.RestEnergy

theorem onesM_mul_turnWalk : (onesM : Matrix Turn Turn ℚ) * turnWalk = onesM := by
  ext β α
  simp only [onesM, Matrix.mul_apply, Matrix.of_apply, one_mul]
  exact turnWalk_col_sum α

theorem turnWalk_mul_onesM : turnWalk * (onesM : Matrix Turn Turn ℚ) = onesM := by
  ext β α
  simp only [onesM, Matrix.mul_apply, Matrix.of_apply, mul_one]
  exact turnWalk_row_sum β

instance : Nonempty Turn := ⟨⟨((Problem.Graph.vEmpty, 0), 1), by decide⟩⟩

/-- `B_T`: the full chain with the steps leaving the marked turns `T`. -/
def markedWalk (T : Finset Turn) : Matrix Turn Turn ℚ :=
  turnWalk * Matrix.diagonal fun α => if α ∈ T then 1 else 0

/-- **`1ᵀ B 1 = 320`.** -/
theorem sum_all_turns : ∑ β, ∑ α, turnWalk β α = 320 := by
  simp only [turnWalk_row_sum, Finset.sum_const, Finset.card_univ, card_turn]
  norm_num

/-- **`1ᵀ B_T 1 = |T|`.** -/
theorem sum_marked_turns (T : Finset Turn) : ∑ β, ∑ α, markedWalk T β α = T.card := by
  simp only [markedWalk, Matrix.mul_diagonal]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, turnWalk_col_sum, one_mul]
  rw [Finset.sum_boole]
  simp

/-- **`Tr(B_T Q) = |T|/320`.** -/
theorem trace_marked_uniform (T : Finset Turn) :
    trace (markedWalk T * (Qproj : Matrix Turn Turn ℚ)) = T.card / 320 := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, Qproj_apply, ← Finset.sum_mul,
    sum_marked_turns, card_turn]
  norm_num
  ring

/-- **The unit eigenvalue of the full chain is simple.** -/
theorem full_N_one : (Nmat turnWalk 1).det ≠ 0 :=
  det_N_one_ne_zero turnWalk onesM_mul_turnWalk fun v hv => turnWalk_fixed_const v hv

/-- **The marked residue**: the pole of `Tr(B_T (1 - zB)⁻¹)` at `z = 1` has the coefficient
`|T|/320`. -/
theorem trace_marked_resolvent (T : Finset Turn) (z : ℚ) (hz : z ≠ 1)
    (hN : IsUnit (Nmat turnWalk z).det) :
    trace (markedWalk T * (1 - z • turnWalk)⁻¹) =
      (T.card / 320) * (1 - z)⁻¹ + trace (markedWalk T * Rreg turnWalk z) := by
  rw [resolvent_split turnWalk turnWalk_mul_onesM onesM_mul_turnWalk z hz hN, Matrix.mul_add,
    trace_add, Matrix.mul_smul, trace_smul, trace_marked_uniform, smul_eq_mul, Rreg]
  ring

/-- **At a common phase `χ` both `B` and `B_T` acquire `χ`**: the zero moves from `z` to `z/χ`. -/
theorem phase_scaling (χ u : ℚ) : 1 - u • (χ • turnWalk) = 1 - (u * χ) • turnWalk := by
  rw [smul_smul]

/-- **The count matrices obey the generating identity** `Σ_k N_k x^k ((1 + 3x²) - xA) = 1 - x²`,
coefficient by coefficient. -/
theorem Nline_gen (k : ℕ) :
    Nline (k + 3) + (3 : ℚ) • Nline (k + 1) - Aline * Nline (k + 2) = 0 ∧ Nline 0 = 1 ∧
      Nline 1 - Aline * Nline 0 = 0 ∧ Nline 2 + (3 : ℚ) • Nline 0 - Aline * Nline 1 = -1 := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [Nline]; abel
  · rw [Nline, Nline, Matrix.mul_one, sub_self]
  · rw [Nline, Nline, Nline]
    module

/-- **Ten unordered pairs** at five lines. -/
theorem ten_pairs : (Finset.univ.filter fun y : Finset (Fin 5) => y.card = 2).card = 10 := by
  decide

/-! ## The second component of the line kernel -/

theorem gLine_bound : ∀ k, |gLine k| ≤ 3 ^ k
  | 0 => by norm_num [gLine]
  | 1 => by norm_num [gLine]
  | 2 => by norm_num [gLine]
  | k + 3 => by
      have h2 := abs_le.1 (gLine_bound (k + 2))
      have h1 := abs_le.1 (gLine_bound (k + 1))
      have e1 : (3 : ℚ) ^ (k + 3) = 3 * 3 ^ (k + 2) := by ring
      have e2 : (3 : ℚ) ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
      have hp : (0 : ℚ) ≤ 3 ^ (k + 1) := by positivity
      rw [gLine, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`Σ_k g_k x^k = (1 - x²)/(1 + x + 3x²) = 51/55` at `x = 1/16`.** -/
theorem hasSum_gLine : HasSum (fun k => (gLine k : ℝ) * (1 / 16) ^ k) (51 / 55) := by
  set f : ℕ → ℝ := fun k => (gLine k : ℝ) * (1 / 16) ^ k with hf
  have hb : ∀ k, |f k| ≤ (3 / 16) ^ k := by
    intro k
    have h' : |(gLine k : ℝ)| ≤ 3 ^ k := by
      have := gLine_bound k
      have e : |(gLine k : ℝ)| = ((|gLine k| : ℚ) : ℝ) := by push_cast; rfl
      rw [e]
      exact_mod_cast this
    simp only [hf, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    calc |(gLine k : ℝ)| * (1 / 16) ^ k ≤ 3 ^ k * (1 / 16) ^ k :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = (3 / 16) ^ k := by rw [← mul_pow]; norm_num
  have hgeo : Summable (fun k : ℕ => (3 / 16 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable f := by
    have hpos : Summable (fun k => f k + (3 / 16 : ℝ) ^ k) :=
      Summable.of_nonneg_of_le (fun k => by have := (abs_le.1 (hb k)).1; linarith)
        (fun k => by have := (abs_le.1 (hb k)).2; linarith) (hgeo.mul_left 2)
    have := hpos.sub hgeo
    simpa using this
  obtain ⟨S, hS⟩ := hs
  have hshift : ∀ k : ℕ, HasSum (fun n => f (n + k)) (S - ∑ i ∈ Finset.range k, f i) := fun k =>
    (hasSum_nat_add_iff k).2 (by rw [sub_add_cancel]; exact hS)
  have hrec : (fun n => f (n + 3)) =
      fun n => -(1 / 16) * f (n + 2) - 3 * (1 / 16) ^ 2 * f (n + 1) := by
    funext n
    simp only [hf, gLine]
    push_cast
    ring
  have h3 := hshift 3
  rw [hrec] at h3
  have h3' := ((hshift 2).mul_left (-(1 / 16))).sub ((hshift 1).mul_left (3 * (1 / 16) ^ 2))
  have hu := h3.unique h3'
  have f0 : f 0 = 1 := by simp [hf, gLine]
  have f1 : f 1 = -(1 / 16) := by simp [hf, gLine]
  have f2 : f 2 = -3 / 256 := by simp [hf, gLine]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, f0, f1, f2] at hu
  have hS' : S = 51 / 55 := by linarith
  rw [← hS']
  exact hS

/-- **`C = ¼ Σ_{k≥1} N_k/16^k = P/13 - (1 - P)/55`**, entry by entry. -/
theorem hasSum_C_entry (p q : Fin 5) :
    HasSum (fun k : ℕ => (1 / 4 : ℝ) * ((Nline (k + 1) p q : ℚ) : ℝ) / 16 ^ (k + 1))
      ((1 / 13) * (Pline p q : ℝ) - (1 / 55) * (Qline p q : ℝ)) := by
  have hf : HasSum (fun k : ℕ => (1 / 4 : ℝ) * ((fLine (k + 1) : ℚ) : ℝ) / 16 ^ (k + 1)) (1 / 13) := by
    have hgeo := (hasSum_geometric_of_lt_one (r := (3 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 16)
    convert hgeo using 1
    · funext k
      simp only [fLine]
      push_cast
      rw [div_pow, pow_succ]
      field_simp
      try ring
    · norm_num
  have hg : HasSum (fun k : ℕ => (1 / 4 : ℝ) * ((gLine (k + 1) : ℚ) : ℝ) / 16 ^ (k + 1)) (-1 / 55) := by
    have h1 := ((hasSum_nat_add_iff (f := fun k => (gLine k : ℝ) * (1 / 16) ^ k) 1).2
      (by rw [sub_add_cancel]; exact hasSum_gLine)).mul_left (1 / 4)
    simp only [Finset.sum_range_one, gLine] at h1
    convert h1 using 1
    · funext k
      rw [_root_.one_div_pow]
      ring
    · norm_num
  convert (hf.mul_right (Pline p q : ℝ)).add (hg.mul_right (Qline p q : ℝ)) using 1
  · funext k
    rw [Nline_split]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · ring

/-! ## Where the pairing squares to `+1` -/

/-- **`Θ_D² = +1` exactly where some transitions are left unchanged, exactly for `d = 2, 3`.** -/
theorem agree (h : Fin 5) :
    (thetaSign 3 = 1 ∧ (unchangedTurns h 3).Nonempty) ∧
      (thetaSign 2 = 1 ∧ (unchangedTurns h 2).Nonempty) ∧
        (thetaSign 1 ≠ 1 ∧ ¬ (unchangedTurns h 1).Nonempty) ∧
          (thetaSign 0 ≠ 1 ∧ ¬ (unchangedTurns h 0).Nonempty) := by
  obtain ⟨c3, c2, c1, c0⟩ := card_unchangedTurns h
  obtain ⟨t0, t1, t2, t3⟩ := thetaSign_values
  refine ⟨⟨t3, ?_⟩, ⟨t2, ?_⟩, ⟨by rw [t1]; norm_num, ?_⟩, ⟨by rw [t0]; norm_num, ?_⟩⟩
  · rw [← Finset.card_pos, c3]; norm_num
  · rw [← Finset.card_pos, c2]; norm_num
  · rw [← Finset.card_pos, c1]; norm_num
  · rw [← Finset.card_pos, c0]; norm_num

end

end ClosedDescription.EndpointWeights
