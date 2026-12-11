import Mathlib
import ClosedDescription.Return.Reading

/-!
# The pole between two ends at a momentum

A first return to the reference turn that starts on the sheet `a` of positions is displaced by
`(-1)^a x(ω)`, where `x(ω) = ε ∑_r (-1)^(r-1) v_{t_r}` is the displacement of its lines, and it ends on the
sheet `a + T`. Its kernel on the two sheets at the momentum `p`, read by a weight `W`, is the two by two
matrix of integrals over the first returns
`[F_W(p, z)]_{ab} = E[W z^T e^{(-1)^a i p·x} [b = a + T mod 2]]`.
The response between two ends on different returns is `G = F_A (1 - F_1)^{-1} F_B`.

The file shows:
* the lines of a first return are as many as its turns, so `|x(ω)| ≤ 2 ε T/√5` (`norm_shift_le`);
* at zero momentum the kernel is `(E W z^T) P₊ + (E W (-z)^T) P₋` (`kernel_zero`);
* for a weight that grows at most linearly with `T`, every entry of the kernel has a complex derivative
  in `z` and a derivative in `p`, each an integral dominated by a multiple of `ρ^T`, and the entry and both
  derivatives are continuous in `(p, z)` (`kernel_entries_smooth`);
* the determinant `D(p, z) = det(1 - F_1(p, z))` is real for real `z` (`det_real`); at zero momentum it is
  `(1 - E z^T)(1 - E (-z)^T)`, and its derivative at `z = 1` is `-E T (1 - E(-1)^T) = -320 (1 - κ) ≠ 0`
  (`det_zero`);
* by the implicit function theorem, `D(p, z) = 0` has near `(0, 1)` exactly one root `z_*(p)`, with
  `z_*(0) = 1`, differentiable at `0` (`exists_root`);
* at that root the response has a simple pole: `(1 - z/z_*) G → -(z_* ∂_z D)^{-1} F_A adj(1 - F_1) F_B`
  (`residue`), and this residue tends to `(E A · E B / E T) P₊` as `p → 0` (`residue_limit`); for the
  weights `1` and the reading `Y` the limits are `P₊/320`, `(R/320) P₊` and `(R²/320) P₊`
  (`residue_limit_readings`);
* at `p = 0` the residue is `(E A · E B/320) P₊` itself, and along real `z < 1` it is the limit of
  `(1 - z) G(0, z)`, the residue of the pole between two ends at rest (`residue_at_rest`).

Thing: two ends on different first returns of the turn, on the two sheets of positions, at a momentum.
Unknown: the pole of what joins them and its residue.
Uses: `Reading` (`Exc`, `turns`, `Word`, `returnPMF`, `mean_turns`, `parityPlus`, `parityMinus`,
`abs_mean_parity_lt_one`, `rho`, `rIn`, `integrable_rho_pow`, `aesm_word`, `readY`, `mean_readY`,
`abs_readY_le_turns`, `displacement`, `norm_displacement_le`); `CommonPhase` (`natCast_le_pow_div`);
Mathlib (differentiation under the integral, `implicitFunctionOfBivariate`).
Gives: `length_lines`, `norm_shift_le`, `kernel`, `Admissible`, `kernel_zero`, `kernel_entries_smooth`,
`det_real`, `det_zero`, `exists_root`, `residue`, `residue_limit`, `residue_limit_readings`,
`residue_at_rest`, `pole_at_momentum`.
-/

namespace ClosedDescription.PoleAtMomentum

open Filter Topology MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The lines of a first return and its displacement -/

/-- The lines of a list of excursions: the words of the excursions one after the other. -/
def lines (l : List Reading.Exc) : List (Fin 5) := (l.map Reading.Exc.word).flatten

theorem lines_cons (x : Reading.Exc) (l : List Reading.Exc) :
    lines (x :: l) = x.word ++ lines l := by
  simp only [lines, List.map_cons, List.flatten_cons]

theorem length_word (x : Reading.Exc) : x.word.length = x.len := by
  have h := x.mid_length
  simp only [Reading.Exc.word, Reading.Exc.len, List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- **A first return has as many lines as turns.** -/
theorem length_lines (l : List Reading.Exc) : (lines l).length = Reading.turns l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lines_cons, List.length_append, ih, length_word, Reading.turns_cons, Reading.Exc.len]

variable (v : Fin 5 → E) (ε : ℝ)

/-- **The displacement of a first return**: the displacement of its lines. -/
def shift {h k : Fin 5} (ω : Reading.Word h k) : E := Reading.displacement v ε (lines ω.1)

/-- **`|x(ω)| ≤ 2 ε T/√5`** for a first return of `T` turns. -/
theorem norm_shift_le
    (hv : ∀ s t, inner ℝ (v s) (v t) = (if s = t then (1 : ℝ) else 0) - 1 / 5) (hε : 0 ≤ ε)
    {h k : Fin 5} (ω : Reading.Word h k) :
    ‖shift v ε ω‖ ≤ 2 * ε * Reading.turns ω.1 / Real.sqrt 5 := by
  have h1 := Reading.norm_displacement_le v hv ε hε (lines ω.1)
  rw [length_lines] at h1
  exact h1

/-- The sum of the lengths of the five directions. -/
def vnorm : ℝ := ∑ s, ‖v s‖

omit [InnerProductSpace ℝ E] in
theorem vnorm_nonneg : 0 ≤ vnorm v := Finset.sum_nonneg fun s _ => norm_nonneg (v s)

/-- `|x(w)| ≤ |ε| (∑_s |v_s|) T` for a word of `T` lines, for any five directions. -/
theorem norm_displacement_le_vnorm (w : List (Fin 5)) :
    ‖Reading.displacement v ε w‖ ≤ |ε| * vnorm v * w.length := by
  unfold Reading.displacement
  rw [norm_smul, Real.norm_eq_abs]
  have hterm : ∀ r : Fin w.length, ‖((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖ ≤ vnorm v := by
    intro r
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact Finset.single_le_sum (f := fun s => ‖v s‖) (fun s _ => norm_nonneg (v s))
      (Finset.mem_univ _)
  have hsum : ‖∑ r : Fin w.length, ((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖ ≤ w.length * vnorm v := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin w.length, ‖((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖
        ≤ ∑ _r : Fin w.length, vnorm v := Finset.sum_le_sum fun r _ => hterm r
      _ = w.length * vnorm v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc |ε| * ‖∑ r : Fin w.length, ((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖
      ≤ |ε| * (w.length * vnorm v) := mul_le_mul_of_nonneg_left hsum (abs_nonneg ε)
    _ = |ε| * vnorm v * w.length := by ring

theorem norm_lines_displacement_le (l : List Reading.Exc) :
    ‖Reading.displacement v ε (lines l)‖ ≤ |ε| * vnorm v * Reading.turns l := by
  have h1 := norm_displacement_le_vnorm v ε (lines l)
  rw [length_lines] at h1
  exact h1

/-! ## The kernel of one first return on the two sheets -/

/-- The sign of a sheet: `1` on the sheet `0`, `-1` on the sheet `1`. -/
def sheetSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

theorem sheetSign_zero : sheetSign 0 = 1 := by simp [sheetSign]

theorem sheetSign_one : sheetSign 1 = -1 := by simp [sheetSign]

theorem abs_sheetSign (a : Fin 2) : |sheetSign a| = 1 := by
  unfold sheetSign
  split_ifs <;> simp

/-- The term of a list of excursions `l` that starts on the sheet `a`, at the momentum `p`:
`z^T e^{(-1)^a i p·x}`. -/
def term (a : Fin 2) (l : List Reading.Exc) (p : E) (z : ℂ) : ℂ :=
  z ^ Reading.turns l *
    Complex.exp (Complex.I * ((sheetSign a * inner ℝ p (Reading.displacement v ε (lines l)) : ℝ) : ℂ))

/-- The integrand of the entry `a b` of the kernel: a first return from the sheet `a` ends on the sheet
`a + T`. -/
def entryF {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2) (p : E) (z : ℂ)
    (ω : Reading.Word h k) : ℂ :=
  if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then (W ω : ℂ) * term v ε a ω.1 p z else 0

/-- **The kernel of one first return on the two sheets** at the momentum `p`, read by the weight `W`:
`[F_W(p, z)]_{ab} = E[W z^T e^{(-1)^a i p·x} [b = a + T mod 2]]`. -/
def kernel {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ) (p : E) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => ∫ ω, entryF v ε W a b p z ω ∂(Reading.returnPMF h k hk).toMeasure

theorem kernel_apply {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ) (p : E) (z : ℂ)
    (a b : Fin 2) :
    kernel v ε hk W p z a b = ∫ ω, (if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then
      (W ω : ℂ) * term v ε a ω.1 p z else 0) ∂(Reading.returnPMF h k hk).toMeasure := rfl

/-- A weight is **admissible** when it grows at most linearly with the number of turns. -/
def Admissible {h k : Fin 5} (W : Reading.Word h k → ℝ) : Prop :=
  ∃ c : ℝ, ∀ ω, |W ω| ≤ c * (1 + Reading.turns ω.1)

/-- The weight one is admissible. -/
theorem admissible_one {h k : Fin 5} : Admissible (1 : Reading.Word h k → ℝ) :=
  ⟨1, fun ω => by
    have : (0 : ℝ) ≤ Reading.turns ω.1 := Nat.cast_nonneg _
    simp only [Pi.one_apply, abs_one, one_mul]
    linarith⟩

/-- The reading `Y` of a first return is admissible: `|Y| ≤ 100007 T`. -/
theorem admissible_readY {h k : Fin 5} (hk : h ≠ k) (e : ZMod 2) :
    Admissible (fun ω : Reading.Word h k => Reading.readY e h k ω.1) :=
  ⟨100007, fun ω => by
    have h1 := Reading.abs_readY_le_turns e h k hk ω
    have h2 : (0 : ℝ) ≤ Reading.turns ω.1 := Nat.cast_nonneg _
    linarith⟩

/-! ## The two projectors with complex entries -/

/-- The projector on the sum of the two sheets, with complex entries. -/
def Pp : Matrix (Fin 2) (Fin 2) ℂ := Reading.parityPlus.map (fun x : ℝ => (x : ℂ))

/-- The projector on the difference of the two sheets, with complex entries. -/
def Pm : Matrix (Fin 2) (Fin 2) ℂ := Reading.parityMinus.map (fun x : ℝ => (x : ℂ))

theorem Pp_eq : Pp = !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Pp, Reading.parityPlus]

theorem Pm_eq : Pm = !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Pm, Reading.parityMinus]

theorem parity_entry (A B : ℂ) (a b : Fin 2) :
    (A • Pp + B • Pm) a b = A / 2 + (-1) ^ (a.val + b.val) * B / 2 := by
  rw [Pp_eq, Pm_eq]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem parity_ext (A B : ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hK : ∀ a b : Fin 2, K a b = A / 2 + (-1) ^ (a.val + b.val) * B / 2) : K = A • Pp + B • Pm := by
  ext a b
  rw [hK, parity_entry]

theorem parity_ext_real (A B : ℝ) (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hK : ∀ a b : Fin 2, K a b = ((A / 2 + (-1) ^ (a.val + b.val) * B / 2 : ℝ) : ℂ)) :
    K = (A : ℂ) • Pp + (B : ℂ) • Pm := by
  refine parity_ext _ _ _ fun a b => ?_
  rw [hK]
  push_cast
  ring

/-- The two projectors multiply as two numbers each. -/
theorem parity_mul' (x y x' y' : ℂ) :
    (x • Pp + y • Pm) * (x' • Pp + y' • Pm) = (x * x') • Pp + (y * y') • Pm := by
  refine parity_ext _ _ _ fun a b => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two, parity_entry, parity_entry, parity_entry, parity_entry]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem one_sub_parity' (x y : ℂ) :
    1 - (x • Pp + y • Pm) = (1 - x) • Pp + (1 - y) • Pm := by
  refine parity_ext _ _ _ fun a b => ?_
  rw [Matrix.sub_apply, parity_entry]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The adjugate exchanges the two projectors. -/
theorem adjugate_parity (x y : ℂ) : (x • Pp + y • Pm).adjugate = y • Pp + x • Pm := by
  refine parity_ext _ _ _ fun a b => ?_
  rw [Matrix.adjugate_fin_two, parity_entry, parity_entry, parity_entry, parity_entry]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem det_parity (x y : ℂ) : (x • Pp + y • Pm).det = x * y := by
  rw [Matrix.det_fin_two, parity_entry, parity_entry, parity_entry, parity_entry]
  simp
  ring

/-! ## The kernel at zero momentum -/

/-- The parity of a natural number as a sum of two halves. -/
theorem ite_parity (m : ℕ) (x : ℝ) : (if m % 2 = 0 then x else 0) = x / 2 + (-1) ^ m * x / 2 := by
  rcases Nat.even_or_odd m with hm | hm
  · have h0 : m % 2 = 0 := Nat.even_iff.1 hm
    simp only [h0, ↓reduceIte, hm.neg_one_pow]
    ring
  · have h1 : m % 2 = 1 := Nat.odd_iff.1 hm
    simp only [h1, one_ne_zero, ↓reduceIte, hm.neg_one_pow]
    ring

theorem ite_parity_ofReal (m n : ℕ) (x : ℝ) :
    (if (m + n) % 2 = 0 then (x : ℂ) else 0) =
      ((x / 2 + (-1) ^ m * ((-1) ^ n * x) / 2 : ℝ) : ℂ) := by
  have h1 := ite_parity (m + n) x
  have h2 : x / 2 + (-1 : ℝ) ^ (m + n) * x / 2 = x / 2 + (-1) ^ m * ((-1) ^ n * x) / 2 := by
    rw [pow_add]
    ring
  rw [← h2, ← h1]
  split_ifs <;> simp

theorem integrable_neg_one_pow_mul {h k : Fin 5} (hk : h ≠ k) (g : Reading.Word h k → ℝ)
    (hg : Integrable g (Reading.returnPMF h k hk).toMeasure) :
    Integrable (fun ω => (-1 : ℝ) ^ Reading.turns ω.1 * g ω) (Reading.returnPMF h k hk).toMeasure := by
  refine hg.norm.mono' (Reading.aesm_word h k hk _) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- An integral over the first returns restricted to one parity of `a + b + T`. -/
theorem integral_parity {h k : Fin 5} (hk : h ≠ k) (g : Reading.Word h k → ℝ)
    (hg : Integrable g (Reading.returnPMF h k hk).toMeasure) (a b : Fin 2) :
    ∫ ω, (if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then (g ω : ℂ) else 0)
        ∂(Reading.returnPMF h k hk).toMeasure =
      (((∫ ω, g ω ∂(Reading.returnPMF h k hk).toMeasure) / 2 +
        (-1) ^ (a.val + b.val) *
          (∫ ω, (-1) ^ Reading.turns ω.1 * g ω ∂(Reading.returnPMF h k hk).toMeasure) / 2 : ℝ) : ℂ) := by
  have e : (fun ω : Reading.Word h k =>
      (if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then (g ω : ℂ) else 0)) =
      fun ω => ((g ω / 2 + (-1) ^ (a.val + b.val) * ((-1) ^ Reading.turns ω.1 * g ω) / 2 : ℝ) : ℂ) := by
    funext ω
    exact ite_parity_ofReal _ _ _
  rw [e, integral_complex_ofReal]
  congr 1
  have i1 : Integrable (fun ω => g ω / 2) (Reading.returnPMF h k hk).toMeasure := hg.div_const 2
  have i2 : Integrable (fun ω => (-1 : ℝ) ^ (a.val + b.val) * ((-1) ^ Reading.turns ω.1 * g ω) / 2)
      (Reading.returnPMF h k hk).toMeasure :=
    ((integrable_neg_one_pow_mul hk g hg).const_mul _).div_const 2
  rw [integral_add i1 i2, integral_div, integral_div, integral_const_mul]

theorem term_zero (a : Fin 2) (l : List Reading.Exc) (z : ℂ) :
    term v ε a l 0 z = z ^ Reading.turns l := by
  simp [term]

/-- **The kernel at zero momentum**: for real `z`, `|z| ≤ 1`, and an integrable weight,
`F_W(0, z) = (E W z^T) P₊ + (E W (-z)^T) P₋`. -/
theorem kernel_zero {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Integrable W (Reading.returnPMF h k hk).toMeasure) (z : ℝ) (hz : |z| ≤ 1) :
    kernel v ε hk W 0 z =
      ((∫ ω, W ω * z ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) •
          Reading.parityPlus.map (fun x : ℝ => (x : ℂ)) +
        ((∫ ω, W ω * (-z) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) •
          Reading.parityMinus.map (fun x : ℝ => (x : ℂ)) := by
  have hg : Integrable (fun ω => W ω * z ^ Reading.turns ω.1) (Reading.returnPMF h k hk).toMeasure := by
    refine hW.norm.mono' (Reading.aesm_word h k hk _) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs z]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg z) hz)
  refine parity_ext_real _ _ _ fun a b => ?_
  rw [kernel_apply]
  have e : (fun ω : Reading.Word h k => if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then
      (W ω : ℂ) * term v ε a ω.1 0 (z : ℂ) else 0) =
      fun ω => if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then
        ((W ω * z ^ Reading.turns ω.1 : ℝ) : ℂ) else 0 := by
    funext ω
    simp only [term_zero, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [e, integral_parity hk _ hg a b]
  have e2 : (fun ω : Reading.Word h k => (-1 : ℝ) ^ Reading.turns ω.1 * (W ω * z ^ Reading.turns ω.1)) =
      fun ω => W ω * (-z) ^ Reading.turns ω.1 := by
    funext ω
    rw [neg_pow]
    ring
  rw [e2]

/-! ## The entries are continuously differentiable -/

/-- The phase map `p ↦ i s ⟨p, x⟩`, real-linear in the momentum. -/
def phaseMap (s : ℝ) (x : E) : E →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (s • innerSL ℝ x))

theorem phaseMap_apply (s : ℝ) (x p : E) :
    phaseMap s x p = Complex.I * ((s * inner ℝ p x : ℝ) : ℂ) := by
  simp only [phaseMap, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm]

theorem norm_phaseMap_le (s : ℝ) (x : E) : ‖phaseMap s x‖ ≤ |s| * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [phaseMap_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul]
  calc |s| * |inner ℝ p x| ≤ |s| * (‖p‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p x) (abs_nonneg s)
    _ = |s| * ‖x‖ * ‖p‖ := by ring

theorem norm_exp_phase (s : ℝ) (x p : E) : ‖Complex.exp (phaseMap s x p)‖ = 1 := by
  rw [phaseMap_apply, Complex.norm_exp]
  simp

theorem hasFDerivAt_exp_phase (c : ℂ) (s : ℝ) (x p : E) :
    HasFDerivAt (fun p => c * Complex.exp (phaseMap s x p))
      ((c * Complex.exp (phaseMap s x p)) • phaseMap s x) p := by
  have h := ((phaseMap s x).hasFDerivAt (x := p)).cexp.const_mul c
  convert h using 1
  rw [smul_smul]

theorem term_eq (a : Fin 2) (l : List Reading.Exc) (p : E) (z : ℂ) :
    term v ε a l p z = z ^ Reading.turns l *
      Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines l)) p) := by
  rw [term, phaseMap_apply]

theorem norm_term (a : Fin 2) (l : List Reading.Exc) (p : E) (z : ℂ) :
    ‖term v ε a l p z‖ = ‖z‖ ^ Reading.turns l := by
  rw [term_eq, norm_mul, norm_pow, norm_exp_phase, mul_one]

/-- The derivative in `z` of the integrand of an entry. -/
def entryDz {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2) (p : E) (z : ℂ)
    (ω : Reading.Word h k) : ℂ :=
  if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then
    (W ω : ℂ) * ((Reading.turns ω.1 : ℂ) * z ^ (Reading.turns ω.1 - 1) *
      Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) p))
  else 0

/-- The derivative in `p` of the integrand of an entry. -/
def entryDp {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2) (p : E) (z : ℂ)
    (ω : Reading.Word h k) : E →L[ℝ] ℂ :=
  if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then
    ((W ω : ℂ) * term v ε a ω.1 p z) • phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1))
  else 0

/-- The derivative in `z` of the kernel, entry by entry. -/
def kernelDz {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ) (p : E) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => ∫ ω, entryDz v ε W a b p z ω ∂(Reading.returnPMF h k hk).toMeasure

/-- The derivative in `p` of the entry `a b` of the kernel. -/
def kernelDp {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ) (p : E) (z : ℂ) (a b : Fin 2) :
    E →L[ℝ] ℂ :=
  ∫ ω, entryDp v ε W a b p z ω ∂(Reading.returnPMF h k hk).toMeasure

theorem hasDerivAt_entryF {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2) (p : E)
    (ω : Reading.Word h k) (z : ℂ) :
    HasDerivAt (fun z => entryF v ε W a b p z ω) (entryDz v ε W a b p z ω) z := by
  by_cases hc : (a.val + b.val + Reading.turns ω.1) % 2 = 0
  · have e : (fun z => entryF v ε W a b p z ω) = fun z => (W ω : ℂ) * (z ^ Reading.turns ω.1 *
        Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) p)) := by
      funext z
      rw [entryF, ite_eq_left hc, term_eq]
    rw [e, entryDz, ite_eq_left hc]
    exact ((hasDerivAt_pow _ z).mul_const _).const_mul _
  · have e : (fun z => entryF v ε W a b p z ω) = fun _ => 0 := by
      funext z
      rw [entryF, ite_eq_right hc]
    rw [e, entryDz, ite_eq_right hc]
    exact hasDerivAt_const _ _

theorem hasFDerivAt_entryF {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2) (z : ℂ)
    (ω : Reading.Word h k) (p : E) :
    HasFDerivAt (fun p => entryF v ε W a b p z ω) (entryDp v ε W a b p z ω) p := by
  by_cases hc : (a.val + b.val + Reading.turns ω.1) % 2 = 0
  · have e : (fun p => entryF v ε W a b p z ω) = fun p => ((W ω : ℂ) * z ^ Reading.turns ω.1) *
        Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) p) := by
      funext p
      rw [entryF, ite_eq_left hc, term_eq, mul_assoc]
    rw [e, entryDp, ite_eq_left hc, term_eq, ← mul_assoc]
    exact hasFDerivAt_exp_phase _ _ _ _
  · have e : (fun p => entryF v ε W a b p z ω) = fun _ => 0 := by
      funext p
      rw [entryF, ite_eq_right hc]
    rw [e, entryDp, ite_eq_right hc]
    exact hasFDerivAt_const _ _

theorem continuous_entryF {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2)
    (ω : Reading.Word h k) : Continuous (fun q : E × ℂ => entryF v ε W a b q.1 q.2 ω) := by
  by_cases hc : (a.val + b.val + Reading.turns ω.1) % 2 = 0
  · have e : (fun q : E × ℂ => entryF v ε W a b q.1 q.2 ω) = fun q => (W ω : ℂ) *
        (q.2 ^ Reading.turns ω.1 *
          Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) q.1)) := by
      funext q
      rw [entryF, ite_eq_left hc, term_eq]
    rw [e]
    exact continuous_const.mul ((continuous_snd.pow _).mul
      (Complex.continuous_exp.comp ((phaseMap _ _).continuous.comp continuous_fst)))
  · have e : (fun q : E × ℂ => entryF v ε W a b q.1 q.2 ω) = fun _ => 0 := by
      funext q
      rw [entryF, ite_eq_right hc]
    rw [e]
    exact continuous_const

theorem continuous_entryDz {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2)
    (ω : Reading.Word h k) : Continuous (fun q : E × ℂ => entryDz v ε W a b q.1 q.2 ω) := by
  by_cases hc : (a.val + b.val + Reading.turns ω.1) % 2 = 0
  · have e : (fun q : E × ℂ => entryDz v ε W a b q.1 q.2 ω) = fun q => (W ω : ℂ) *
        ((Reading.turns ω.1 : ℂ) * q.2 ^ (Reading.turns ω.1 - 1) *
          Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) q.1)) := by
      funext q
      rw [entryDz, ite_eq_left hc]
    rw [e]
    exact continuous_const.mul ((continuous_const.mul (continuous_snd.pow _)).mul
      (Complex.continuous_exp.comp ((phaseMap _ _).continuous.comp continuous_fst)))
  · have e : (fun q : E × ℂ => entryDz v ε W a b q.1 q.2 ω) = fun _ => 0 := by
      funext q
      rw [entryDz, ite_eq_right hc]
    rw [e]
    exact continuous_const

theorem continuous_entryDp {h k : Fin 5} (W : Reading.Word h k → ℝ) (a b : Fin 2)
    (ω : Reading.Word h k) : Continuous (fun q : E × ℂ => entryDp v ε W a b q.1 q.2 ω) := by
  by_cases hc : (a.val + b.val + Reading.turns ω.1) % 2 = 0
  · have e : (fun q : E × ℂ => entryDp v ε W a b q.1 q.2 ω) = fun q => ((W ω : ℂ) *
        (q.2 ^ Reading.turns ω.1 *
          Complex.exp (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) q.1))) •
          phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)) := by
      funext q
      rw [entryDp, ite_eq_left hc, term_eq]
    rw [e]
    exact (continuous_const.mul ((continuous_snd.pow _).mul
      (Complex.continuous_exp.comp ((phaseMap _ _).continuous.comp continuous_fst)))).smul
        continuous_const
  · have e : (fun q : E × ℂ => entryDp v ε W a b q.1 q.2 ω) = fun _ => 0 := by
      funext q
      rw [entryDp, ite_eq_right hc]
    rw [e]
    exact continuous_const

/-! ### The domination by a multiple of `ρ^T` -/

/-- The constant of the domination. -/
def domC : ℝ := (1 + 10 ^ 8) ^ 2

theorem domC_pos : 0 < domC := by
  unfold domC
  positivity

theorem rIn_pos : 0 < Reading.rIn := lt_trans one_pos Reading.one_lt_rIn

/-- `(1 + n)^2 rIn^n ≤ (1 + 10^8)^2 ρ^n`. -/
theorem one_add_sq_mul_rIn_pow_le (n : ℕ) :
    ((1 : ℝ) + n) ^ 2 * Reading.rIn ^ n ≤ domC * Reading.rho ^ n := by
  unfold Reading.rIn Reading.rho domC
  have hq : (1 : ℝ) < 1 + 1 / 10 ^ 8 := by norm_num
  have h1 : (n : ℝ) ≤ (1 + 1 / 10 ^ 8) ^ n / ((1 + 1 / 10 ^ 8) - 1) :=
    CommonPhase.natCast_le_pow_div hq n
  have e : ((1 : ℝ) + 1 / 10 ^ 8) - 1 = 1 / 10 ^ 8 := by norm_num
  rw [e, div_div_eq_mul_div, div_one] at h1
  have hqn : (1 : ℝ) ≤ (1 + 1 / 10 ^ 8) ^ n := one_le_pow₀ hq.le
  have h4 : (1 : ℝ) + n ≤ (1 + 10 ^ 8) * (1 + 1 / 10 ^ 8) ^ n := by linarith
  have h5 : ((1 : ℝ) + 1 / 10 ^ 8) ^ 2 * (1 + 1 / (2 * 10 ^ 7)) ≤ 1 + 1 / 10 ^ 7 := by norm_num
  have hn0 : (0 : ℝ) ≤ 1 + n := by positivity
  have key : ∀ q r : ℝ, ((1 + 10 ^ 8) * q ^ n) ^ 2 * r ^ n = (1 + 10 ^ 8) ^ 2 * (q ^ 2 * r) ^ n := by
    intro q r
    ring
  calc ((1 : ℝ) + n) ^ 2 * (1 + 1 / (2 * 10 ^ 7)) ^ n
      ≤ ((1 + 10 ^ 8) * (1 + 1 / 10 ^ 8) ^ n) ^ 2 * (1 + 1 / (2 * 10 ^ 7)) ^ n := by gcongr
    _ = (1 + 10 ^ 8) ^ 2 * (((1 : ℝ) + 1 / 10 ^ 8) ^ 2 * (1 + 1 / (2 * 10 ^ 7))) ^ n := key _ _
    _ ≤ (1 + 10 ^ 8) ^ 2 * (1 + 1 / 10 ^ 7) ^ n := by gcongr

theorem rIn_bound1 (n : ℕ) : ((1 : ℝ) + n) * Reading.rIn ^ n ≤ domC * Reading.rho ^ n := by
  refine le_trans ?_ (one_add_sq_mul_rIn_pow_le n)
  have h0 : (0 : ℝ) ≤ Reading.rIn ^ n := pow_nonneg rIn_pos.le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 : ℝ) + n ≤ (1 + n) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 h0

theorem rIn_bound2 (n : ℕ) : ((1 : ℝ) + n) * n * Reading.rIn ^ n ≤ domC * Reading.rho ^ n := by
  refine le_trans ?_ (one_add_sq_mul_rIn_pow_le n)
  have h0 : (0 : ℝ) ≤ Reading.rIn ^ n := pow_nonneg rIn_pos.le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((1 : ℝ) + n) * n ≤ (1 + n) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 h0

theorem abs_weight_le {h k : Fin 5} {W : Reading.Word h k → ℝ} {c : ℝ}
    (hc : ∀ ω, |W ω| ≤ c * (1 + Reading.turns ω.1)) (ω : Reading.Word h k) :
    |W ω| ≤ |c| * (1 + Reading.turns ω.1) :=
  (hc ω).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity))

theorem norm_entryF_le {h k : Fin 5} (W : Reading.Word h k → ℝ) {c : ℝ}
    (hc : ∀ ω, |W ω| ≤ c * (1 + Reading.turns ω.1)) (a b : Fin 2) (p : E) (z : ℂ)
    (hz : ‖z‖ ≤ Reading.rIn) (ω : Reading.Word h k) :
    ‖entryF v ε W a b p z ω‖ ≤ |c| * domC * Reading.rho ^ Reading.turns ω.1 := by
  have hW := abs_weight_le hc ω
  have h2 : ‖z‖ ^ Reading.turns ω.1 ≤ Reading.rIn ^ Reading.turns ω.1 :=
    pow_le_pow_left₀ (norm_nonneg _) hz _
  have h3 := rIn_bound1 (Reading.turns ω.1)
  have h4 : 0 ≤ |c| * domC * Reading.rho ^ Reading.turns ω.1 :=
    mul_nonneg (mul_nonneg (abs_nonneg c) domC_pos.le) (pow_nonneg Reading.rho_pos.le _)
  unfold entryF
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_term]
    calc |W ω| * ‖z‖ ^ Reading.turns ω.1
        ≤ (|c| * (1 + Reading.turns ω.1)) * Reading.rIn ^ Reading.turns ω.1 :=
          mul_le_mul hW h2 (by positivity) (by positivity)
      _ = |c| * ((1 + Reading.turns ω.1) * Reading.rIn ^ Reading.turns ω.1) := by ring
      _ ≤ |c| * (domC * Reading.rho ^ Reading.turns ω.1) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
      _ = |c| * domC * Reading.rho ^ Reading.turns ω.1 := by ring
  · rw [norm_zero]
    exact h4

theorem norm_entryDz_le {h k : Fin 5} (W : Reading.Word h k → ℝ) {c : ℝ}
    (hc : ∀ ω, |W ω| ≤ c * (1 + Reading.turns ω.1)) (a b : Fin 2) (p : E) (z : ℂ)
    (hz : ‖z‖ ≤ Reading.rIn) (ω : Reading.Word h k) :
    ‖entryDz v ε W a b p z ω‖ ≤ |c| * domC * Reading.rho ^ Reading.turns ω.1 := by
  have hW := abs_weight_le hc ω
  have hT : (0 : ℝ) ≤ Reading.turns ω.1 := Nat.cast_nonneg _
  have h2 : ‖z‖ ^ (Reading.turns ω.1 - 1) ≤ Reading.rIn ^ Reading.turns ω.1 :=
    (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ Reading.one_lt_rIn.le (Nat.sub_le _ _))
  have h3 := rIn_bound2 (Reading.turns ω.1)
  have h4 : 0 ≤ |c| * domC * Reading.rho ^ Reading.turns ω.1 :=
    mul_nonneg (mul_nonneg (abs_nonneg c) domC_pos.le) (pow_nonneg Reading.rho_pos.le _)
  unfold entryDz
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_natCast,
      norm_pow, norm_exp_phase, mul_one]
    calc |W ω| * ((Reading.turns ω.1 : ℝ) * ‖z‖ ^ (Reading.turns ω.1 - 1))
        ≤ (|c| * (1 + Reading.turns ω.1)) * ((Reading.turns ω.1 : ℝ) *
            Reading.rIn ^ Reading.turns ω.1) :=
          mul_le_mul hW (mul_le_mul_of_nonneg_left h2 hT) (by positivity) (by positivity)
      _ = |c| * ((1 + Reading.turns ω.1) * Reading.turns ω.1 * Reading.rIn ^ Reading.turns ω.1) := by
          ring
      _ ≤ |c| * (domC * Reading.rho ^ Reading.turns ω.1) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
      _ = |c| * domC * Reading.rho ^ Reading.turns ω.1 := by ring
  · rw [norm_zero]
    exact h4

theorem norm_entryDp_le {h k : Fin 5} (W : Reading.Word h k → ℝ) {c : ℝ}
    (hc : ∀ ω, |W ω| ≤ c * (1 + Reading.turns ω.1)) (a b : Fin 2) (p : E) (z : ℂ)
    (hz : ‖z‖ ≤ Reading.rIn) (ω : Reading.Word h k) :
    ‖entryDp v ε W a b p z ω‖ ≤ |c| * (|ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1 := by
  have hW := abs_weight_le hc ω
  have hT : (0 : ℝ) ≤ Reading.turns ω.1 := Nat.cast_nonneg _
  have h2 : ‖z‖ ^ Reading.turns ω.1 ≤ Reading.rIn ^ Reading.turns ω.1 :=
    pow_le_pow_left₀ (norm_nonneg _) hz _
  have h3 := rIn_bound2 (Reading.turns ω.1)
  have hev : 0 ≤ |ε| * vnorm v := mul_nonneg (abs_nonneg ε) (vnorm_nonneg v)
  have hr : 0 ≤ Reading.rIn ^ Reading.turns ω.1 := pow_nonneg rIn_pos.le _
  have h4 : 0 ≤ |c| * (|ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1 :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) hev) domC_pos.le)
      (pow_nonneg Reading.rho_pos.le _)
  have hL : ‖phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1))‖ ≤
      |ε| * vnorm v * Reading.turns ω.1 := by
    refine (norm_phaseMap_le _ _).trans ?_
    rw [abs_sheetSign, one_mul]
    exact norm_lines_displacement_le v ε ω.1
  unfold entryDp
  split_ifs
  · refine (norm_smul_le ((W ω : ℂ) * term v ε a ω.1 p z)
      (phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1)))).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_term]
    calc |W ω| * ‖z‖ ^ Reading.turns ω.1 *
          ‖phaseMap (sheetSign a) (Reading.displacement v ε (lines ω.1))‖
        ≤ (|c| * (1 + Reading.turns ω.1)) * Reading.rIn ^ Reading.turns ω.1 *
            (|ε| * vnorm v * Reading.turns ω.1) :=
          mul_le_mul (mul_le_mul hW h2 (by positivity) (by positivity)) hL (norm_nonneg _)
            (mul_nonneg (by positivity) hr)
      _ = |c| * (|ε| * vnorm v) *
            ((1 + Reading.turns ω.1) * Reading.turns ω.1 * Reading.rIn ^ Reading.turns ω.1) := by
          ring
      _ ≤ |c| * (|ε| * vnorm v) * (domC * Reading.rho ^ Reading.turns ω.1) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg c) hev)
      _ = |c| * (|ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1 := by ring
  · rw [norm_zero]
    exact h4

theorem integrable_bound {h k : Fin 5} (hk : h ≠ k) (K : ℝ) :
    Integrable (fun ω : Reading.Word h k => K * Reading.rho ^ Reading.turns ω.1)
      (Reading.returnPMF h k hk).toMeasure :=
  (Reading.integrable_rho_pow h k hk).const_mul K

theorem integrable_entryF {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) (p : E) (z : ℂ) (hz : ‖z‖ ≤ Reading.rIn) :
    Integrable (fun ω => entryF v ε W a b p z ω) (Reading.returnPMF h k hk).toMeasure := by
  obtain ⟨c, hc⟩ := hW
  exact (integrable_bound hk _).mono' (Reading.aesm_word h k hk _)
    (Eventually.of_forall fun ω => norm_entryF_le v ε W hc a b p z hz ω)

/-- The derivative in `z` of an entry of the kernel, as an integral. -/
theorem hasDerivAt_kernel {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) (p : E) (z₀ : ℂ) (hz₀ : ‖z₀‖ < Reading.rIn) :
    HasDerivAt (fun z => kernel v ε hk W p z a b) (kernelDz v ε hk W p z₀ a b) z₀ := by
  have hW' := hW
  obtain ⟨c, hc⟩ := hW'
  have hball : Metric.ball (0 : ℂ) Reading.rIn ∈ 𝓝 z₀ :=
    Metric.isOpen_ball.mem_nhds (by simpa using hz₀)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (Reading.returnPMF h k hk).toMeasure)
    (F := fun z ω => entryF v ε W a b p z ω) (F' := fun z ω => entryDz v ε W a b p z ω)
    (bound := fun ω => |c| * domC * Reading.rho ^ Reading.turns ω.1) hball
    (Eventually.of_forall fun z => Reading.aesm_word h k hk _)
    (integrable_entryF v ε hk W hW a b p z₀ hz₀.le) (Reading.aesm_word h k hk _)
    (Eventually.of_forall fun ω z hz =>
      norm_entryDz_le v ε W hc a b p z (le_of_lt (by simpa using hz)) ω)
    (integrable_bound hk _)
    (Eventually.of_forall fun ω z _ => hasDerivAt_entryF v ε W a b p ω z)).2

/-- The derivative in `p` of an entry of the kernel, as an integral. -/
theorem hasFDerivAt_kernel {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) (p₀ : E) (z : ℂ) (hz : ‖z‖ ≤ Reading.rIn) :
    HasFDerivAt (fun p => kernel v ε hk W p z a b) (kernelDp v ε hk W p₀ z a b) p₀ := by
  have hW' := hW
  obtain ⟨c, hc⟩ := hW'
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (Reading.returnPMF h k hk).toMeasure)
    (F := fun p ω => entryF v ε W a b p z ω) (F' := fun p ω => entryDp v ε W a b p z ω)
    (bound := fun ω => |c| * (|ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun p => Reading.aesm_word h k hk _)
    (integrable_entryF v ε hk W hW a b p₀ z hz) (Reading.aesm_word h k hk _)
    (Eventually.of_forall fun ω p _ => norm_entryDp_le v ε W hc a b p z hz ω)
    (integrable_bound hk _)
    (Eventually.of_forall fun ω p _ => hasFDerivAt_entryF v ε W a b z ω p)

omit [InnerProductSpace ℝ E] in
theorem nhds_norm_lt_rIn (q₀ : E × ℂ) (hq : ‖q₀.2‖ < Reading.rIn) :
    {q : E × ℂ | ‖q.2‖ < Reading.rIn} ∈ 𝓝 q₀ :=
  (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hq

/-- An entry of the kernel is continuous in `(p, z)`. -/
theorem continuousAt_kernel {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) (q₀ : E × ℂ) (hq : ‖q₀.2‖ < Reading.rIn) :
    ContinuousAt (fun q : E × ℂ => kernel v ε hk W q.1 q.2 a b) q₀ := by
  obtain ⟨c, hc⟩ := hW
  refine continuousAt_of_dominated (bound := fun ω => |c| * domC * Reading.rho ^ Reading.turns ω.1)
    (Eventually.of_forall fun q => Reading.aesm_word h k hk _) ?_ (integrable_bound hk _)
    (Eventually.of_forall fun ω => (continuous_entryF v ε W a b ω).continuousAt)
  filter_upwards [nhds_norm_lt_rIn q₀ hq] with q hq'
  exact Eventually.of_forall fun ω => norm_entryF_le v ε W hc a b q.1 q.2 (le_of_lt hq') ω

/-- The derivative in `z` of an entry is continuous in `(p, z)`. -/
theorem continuousAt_kernelDz {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) (q₀ : E × ℂ) (hq : ‖q₀.2‖ < Reading.rIn) :
    ContinuousAt (fun q : E × ℂ => kernelDz v ε hk W q.1 q.2 a b) q₀ := by
  obtain ⟨c, hc⟩ := hW
  refine continuousAt_of_dominated (bound := fun ω => |c| * domC * Reading.rho ^ Reading.turns ω.1)
    (Eventually.of_forall fun q => Reading.aesm_word h k hk _) ?_ (integrable_bound hk _)
    (Eventually.of_forall fun ω => (continuous_entryDz v ε W a b ω).continuousAt)
  filter_upwards [nhds_norm_lt_rIn q₀ hq] with q hq'
  exact Eventually.of_forall fun ω => norm_entryDz_le v ε W hc a b q.1 q.2 (le_of_lt hq') ω

/-- The derivative in `p` of an entry is continuous in `(p, z)`. -/
theorem continuousAt_kernelDp {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) (q₀ : E × ℂ) (hq : ‖q₀.2‖ < Reading.rIn) :
    ContinuousAt (fun q : E × ℂ => kernelDp v ε hk W q.1 q.2 a b) q₀ := by
  obtain ⟨c, hc⟩ := hW
  refine continuousAt_of_dominated
    (bound := fun ω => |c| * (|ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1)
    (Eventually.of_forall fun q => Reading.aesm_word h k hk _) ?_ (integrable_bound hk _)
    (Eventually.of_forall fun ω => (continuous_entryDp v ε W a b ω).continuousAt)
  filter_upwards [nhds_norm_lt_rIn q₀ hq] with q hq'
  exact Eventually.of_forall fun ω => norm_entryDp_le v ε W hc a b q.1 q.2 (le_of_lt hq') ω

/-- **The entries of the kernel are continuously differentiable near `(0, 1)`**: for an admissible
weight, every entry has a complex derivative in `z` and a derivative in `p` for `|z| < rIn`, the
integrands of the entry and of both derivatives are dominated by one multiple of `ρ^T`, and the entry and
its two derivatives are continuous at `(0, 1)` as functions of `(p, z)`. -/
theorem kernel_entries_smooth {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (a b : Fin 2) :
    (∀ (p : E) (z : ℂ), ‖z‖ < Reading.rIn →
      HasDerivAt (fun z => kernel v ε hk W p z a b) (kernelDz v ε hk W p z a b) z ∧
      HasFDerivAt (fun p => kernel v ε hk W p z a b) (kernelDp v ε hk W p z a b) p) ∧
    (∃ C : ℝ, ∀ (p : E) (z : ℂ), ‖z‖ ≤ Reading.rIn → ∀ ω,
      ‖entryF v ε W a b p z ω‖ ≤ C * Reading.rho ^ Reading.turns ω.1 ∧
      ‖entryDz v ε W a b p z ω‖ ≤ C * Reading.rho ^ Reading.turns ω.1 ∧
      ‖entryDp v ε W a b p z ω‖ ≤ C * Reading.rho ^ Reading.turns ω.1) ∧
    ContinuousAt (fun q : E × ℂ => kernel v ε hk W q.1 q.2 a b) ((0 : E), (1 : ℂ)) ∧
    ContinuousAt (fun q : E × ℂ => kernelDz v ε hk W q.1 q.2 a b) ((0 : E), (1 : ℂ)) ∧
    ContinuousAt (fun q : E × ℂ => kernelDp v ε hk W q.1 q.2 a b) ((0 : E), (1 : ℂ)) := by
  have h1 : ‖((0 : E), (1 : ℂ)).2‖ < Reading.rIn := by
    show ‖(1 : ℂ)‖ < Reading.rIn
    rw [norm_one]
    exact Reading.one_lt_rIn
  refine ⟨fun p z hz => ⟨hasDerivAt_kernel v ε hk W hW a b p z hz,
    hasFDerivAt_kernel v ε hk W hW a b p z hz.le⟩, ?_,
    continuousAt_kernel v ε hk W hW a b _ h1, continuousAt_kernelDz v ε hk W hW a b _ h1,
    continuousAt_kernelDp v ε hk W hW a b _ h1⟩
  obtain ⟨c, hc⟩ := hW
  have hev : 0 ≤ |ε| * vnorm v := mul_nonneg (abs_nonneg ε) (vnorm_nonneg v)
  refine ⟨|c| * (1 + |ε| * vnorm v) * domC, fun p z hz ω => ?_⟩
  have hR : 0 ≤ Reading.rho ^ Reading.turns ω.1 := pow_nonneg Reading.rho_pos.le _
  have hcd : 0 ≤ |c| * domC := mul_nonneg (abs_nonneg c) domC_pos.le
  have k1 : |c| * domC * Reading.rho ^ Reading.turns ω.1 ≤
      |c| * (1 + |ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1 := by
    have : |c| * domC ≤ |c| * (1 + |ε| * vnorm v) * domC := by nlinarith
    exact mul_le_mul_of_nonneg_right this hR
  have k2 : |c| * (|ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1 ≤
      |c| * (1 + |ε| * vnorm v) * domC * Reading.rho ^ Reading.turns ω.1 := by
    have : |c| * (|ε| * vnorm v) * domC ≤ |c| * (1 + |ε| * vnorm v) * domC := by nlinarith
    exact mul_le_mul_of_nonneg_right this hR
  exact ⟨(norm_entryF_le v ε W hc a b p z hz ω).trans k1,
    (norm_entryDz_le v ε W hc a b p z hz ω).trans k1,
    (norm_entryDp_le v ε W hc a b p z hz ω).trans k2⟩

/-- The kernel is continuous in `z` where `|z| < rIn`. -/
theorem continuousAt_kernel_z {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (p : E) (z₀ : ℂ) (hz₀ : ‖z₀‖ < Reading.rIn) :
    ContinuousAt (fun z => kernel v ε hk W p z) z₀ :=
  continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
    (hasDerivAt_kernel v ε hk W hW a b p z₀ hz₀).continuousAt

/-- The kernel is continuous in `(p, z)` where `|z| < rIn`. -/
theorem continuousAt_kernel_pz {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Admissible W) (q₀ : E × ℂ) (hq : ‖q₀.2‖ < Reading.rIn) :
    ContinuousAt (fun q : E × ℂ => kernel v ε hk W q.1 q.2) q₀ :=
  continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
    continuousAt_kernel v ε hk W hW a b q₀ hq

/-! ## The determinant -/

theorem det_one_sub (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 - M).det = (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- The determinant `D(p, z) = det(1 - F₁(p, z))`. -/
def detK {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) : ℂ := (1 - kernel v ε hk 1 p z).det

/-- The derivative of `D` in `z`. -/
def detDz {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) : ℂ :=
  -(kernelDz v ε hk 1 p z 0 0 * (1 - kernel v ε hk 1 p z 1 1)) -
    (1 - kernel v ε hk 1 p z 0 0) * kernelDz v ε hk 1 p z 1 1 -
    (kernelDz v ε hk 1 p z 0 1 * kernel v ε hk 1 p z 1 0 +
      kernel v ε hk 1 p z 0 1 * kernelDz v ε hk 1 p z 1 0)

/-- The derivative of `D` in `p`. -/
def detDp {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) : E →L[ℝ] ℂ :=
  (1 - kernel v ε hk 1 p z 0 0) • (-kernelDp v ε hk 1 p z 1 1) +
      (1 - kernel v ε hk 1 p z 1 1) • (-kernelDp v ε hk 1 p z 0 0) -
    (kernel v ε hk 1 p z 0 1 • kernelDp v ε hk 1 p z 1 0 +
      kernel v ε hk 1 p z 1 0 • kernelDp v ε hk 1 p z 0 1)

/-- The derivative of `D` in `z`, as a real-linear map of `ℂ`. -/
def detDzL {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  detDz v ε hk p z • ContinuousLinearMap.id ℝ ℂ

theorem hasDerivAt_detK {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) (hz : ‖z‖ < Reading.rIn) :
    HasDerivAt (fun z => detK v ε hk p z) (detDz v ε hk p z) z := by
  have hK : ∀ a b, HasDerivAt (fun y => kernel v ε hk 1 p y a b) (kernelDz v ε hk 1 p z a b) z :=
    fun a b => hasDerivAt_kernel v ε hk 1 admissible_one a b p z hz
  have e : (fun y => detK v ε hk p y) = fun y =>
      (1 - kernel v ε hk 1 p y 0 0) * (1 - kernel v ε hk 1 p y 1 1) -
        kernel v ε hk 1 p y 0 1 * kernel v ε hk 1 p y 1 0 := by
    funext y
    exact det_one_sub _
  rw [e]
  have H := (((hK 0 0).const_sub 1).mul ((hK 1 1).const_sub 1)).sub ((hK 0 1).mul (hK 1 0))
  convert H using 1
  rw [detDz]
  ring

theorem hasFDerivAt_detK {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) (hz : ‖z‖ ≤ Reading.rIn) :
    HasFDerivAt (fun p => detK v ε hk p z) (detDp v ε hk p z) p := by
  have hK : ∀ a b, HasFDerivAt (fun y => kernel v ε hk 1 y z a b) (kernelDp v ε hk 1 p z a b) p :=
    fun a b => hasFDerivAt_kernel v ε hk 1 admissible_one a b p z hz
  have e : (fun y => detK v ε hk y z) = fun y =>
      (1 - kernel v ε hk 1 y z 0 0) * (1 - kernel v ε hk 1 y z 1 1) -
        kernel v ε hk 1 y z 0 1 * kernel v ε hk 1 y z 1 0 := by
    funext y
    exact det_one_sub _
  rw [e]
  exact (((hK 0 0).const_sub 1).mul ((hK 1 1).const_sub 1)).sub ((hK 0 1).mul (hK 1 0))

theorem hasFDerivAt_detK_z {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℂ) (hz : ‖z‖ < Reading.rIn) :
    HasFDerivAt (fun z => detK v ε hk p z) (detDzL v ε hk p z) z := by
  refine ((hasDerivAt_detK v ε hk p z hz).hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp [detDzL, mul_comm]

theorem continuousAt_detDz {h k : Fin 5} (hk : h ≠ k) :
    ContinuousAt (fun q : E × ℂ => detDz v ε hk q.1 q.2) ((0 : E), (1 : ℂ)) := by
  obtain ⟨-, -, c00, d00, -⟩ := kernel_entries_smooth v ε hk 1 admissible_one 0 0
  obtain ⟨-, -, c01, d01, -⟩ := kernel_entries_smooth v ε hk 1 admissible_one 0 1
  obtain ⟨-, -, c10, d10, -⟩ := kernel_entries_smooth v ε hk 1 admissible_one 1 0
  obtain ⟨-, -, c11, d11, -⟩ := kernel_entries_smooth v ε hk 1 admissible_one 1 1
  unfold detDz
  exact (((d00.mul (continuousAt_const.sub c11)).neg.sub
    ((continuousAt_const.sub c00).mul d11)).sub ((d01.mul c10).add (c01.mul d10)))

theorem continuousAt_detDp {h k : Fin 5} (hk : h ≠ k) :
    ContinuousAt (fun q : E × ℂ => detDp v ε hk q.1 q.2) ((0 : E), (1 : ℂ)) := by
  obtain ⟨-, -, c00, -, e00⟩ := kernel_entries_smooth v ε hk 1 admissible_one 0 0
  obtain ⟨-, -, c01, -, e01⟩ := kernel_entries_smooth v ε hk 1 admissible_one 0 1
  obtain ⟨-, -, c10, -, e10⟩ := kernel_entries_smooth v ε hk 1 admissible_one 1 0
  obtain ⟨-, -, c11, -, e11⟩ := kernel_entries_smooth v ε hk 1 admissible_one 1 1
  unfold detDp
  exact ((((continuousAt_const.sub c00).smul e11.neg).add
    ((continuousAt_const.sub c11).smul e00.neg)).sub ((c01.smul e10).add (c10.smul e01)))

theorem conj_term_zero (l : List Reading.Exc) (p : E) (z : ℝ) :
    starRingEnd ℂ (term v ε 0 l p z) = term v ε 1 l p z := by
  simp only [term, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    sheetSign_zero, sheetSign_one]
  congr 2
  push_cast
  ring

theorem kernel_one_zero {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ) (p : E) (z : ℝ) :
    kernel v ε hk W p z 1 0 = starRingEnd ℂ (kernel v ε hk W p z 0 1) := by
  rw [kernel_apply, kernel_apply, ← integral_conj]
  congr 1
  funext ω
  have e : ((1 : Fin 2).val + (0 : Fin 2).val + Reading.turns ω.1) % 2 = 0 ↔
      ((0 : Fin 2).val + (1 : Fin 2).val + Reading.turns ω.1) % 2 = 0 := by
    show (1 + 0 + Reading.turns ω.1) % 2 = 0 ↔ (0 + 1 + Reading.turns ω.1) % 2 = 0
    omega
  by_cases hc : ((0 : Fin 2).val + (1 : Fin 2).val + Reading.turns ω.1) % 2 = 0
  · rw [ite_eq_left (e.2 hc), ite_eq_left hc, map_mul, Complex.conj_ofReal, conj_term_zero]
  · rw [ite_eq_right (fun h' => hc (e.1 h')), ite_eq_right hc, map_zero]

theorem kernel_one_one {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ) (p : E) (z : ℝ) :
    kernel v ε hk W p z 1 1 = starRingEnd ℂ (kernel v ε hk W p z 0 0) := by
  rw [kernel_apply, kernel_apply, ← integral_conj]
  congr 1
  funext ω
  have e : ((1 : Fin 2).val + (1 : Fin 2).val + Reading.turns ω.1) % 2 = 0 ↔
      ((0 : Fin 2).val + (0 : Fin 2).val + Reading.turns ω.1) % 2 = 0 := by
    show (1 + 1 + Reading.turns ω.1) % 2 = 0 ↔ (0 + 0 + Reading.turns ω.1) % 2 = 0
    omega
  by_cases hc : ((0 : Fin 2).val + (0 : Fin 2).val + Reading.turns ω.1) % 2 = 0
  · rw [ite_eq_left (e.2 hc), ite_eq_left hc, map_mul, Complex.conj_ofReal, conj_term_zero]
  · rw [ite_eq_right (fun h' => hc (e.1 h')), ite_eq_right hc, map_zero]

/-- **The determinant is real on real `z`**: the second row of the kernel of the weight one is the
conjugate of the first with its two entries exchanged. -/
theorem det_real {h k : Fin 5} (hk : h ≠ k) (p : E) (z : ℝ) (_hz : |z| < Reading.rIn) :
    ((1 - kernel v ε hk 1 p z).det).im = 0 := by
  rw [det_one_sub, kernel_one_zero, kernel_one_one]
  simp only [Complex.sub_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem integral_one' {h k : Fin 5} (hk : h ≠ k) :
    ∫ ω, (1 : Reading.Word h k → ℝ) ω ∂(Reading.returnPMF h k hk).toMeasure = 1 := by
  simp

/-- The kernel of the weight one at `(0, 1)`: `P₊ + κ P₋`, `κ = E(-1)^T`. -/
theorem kernel_zero_one {h k : Fin 5} (hk : h ≠ k) :
    kernel v ε hk 1 0 1 = (1 : ℂ) • Pp +
      ((∫ ω, (-1 : ℝ) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) • Pm := by
  have h1 := kernel_zero v ε hk 1 (integrable_const 1) 1 (by norm_num)
  have e1 : ∫ ω, (1 : Reading.Word h k → ℝ) ω * (1 : ℝ) ^ Reading.turns ω.1
      ∂(Reading.returnPMF h k hk).toMeasure = 1 := by simp
  have e2 : ∫ ω, (1 : Reading.Word h k → ℝ) ω * (-(1 : ℝ)) ^ Reading.turns ω.1
      ∂(Reading.returnPMF h k hk).toMeasure =
      ∫ ω, (-1 : ℝ) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure := by simp
  rw [e1, e2, Complex.ofReal_one] at h1
  exact h1

theorem integrable_turns {h k : Fin 5} (hk : h ≠ k) :
    Integrable (fun ω : Reading.Word h k => (Reading.turns ω.1 : ℝ))
      (Reading.returnPMF h k hk).toMeasure := by
  refine (integrable_bound hk domC).mono' (Reading.aesm_word h k hk _)
    (Eventually.of_forall fun ω => ?_)
  have h1 := rIn_bound1 (Reading.turns ω.1)
  have h2 : (1 : ℝ) ≤ Reading.rIn ^ Reading.turns ω.1 := one_le_pow₀ Reading.one_lt_rIn.le
  have hT : (0 : ℝ) ≤ Reading.turns ω.1 := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hT]
  nlinarith

/-- The derivative in `z` of the kernel of the weight one at `(0, 1)`: `E T P₊ + E[(-1)^T T] P₋`. -/
theorem kernelDz_zero_one {h k : Fin 5} (hk : h ≠ k) :
    kernelDz v ε hk 1 0 1 =
      ((∫ ω, (Reading.turns ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) • Pp +
      ((∫ ω, (-1 : ℝ) ^ Reading.turns ω.1 * (Reading.turns ω.1 : ℝ)
        ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) • Pm := by
  refine parity_ext_real _ _ _ fun a b => ?_
  show ∫ ω, entryDz v ε 1 a b 0 1 ω ∂(Reading.returnPMF h k hk).toMeasure = _
  have e : (fun ω => entryDz v ε (1 : Reading.Word h k → ℝ) a b 0 1 ω) = fun ω =>
      if (a.val + b.val + Reading.turns ω.1) % 2 = 0 then ((Reading.turns ω.1 : ℝ) : ℂ) else 0 := by
    funext ω
    simp [entryDz, phaseMap_apply]
  rw [e, integral_parity hk _ (integrable_turns hk) a b]

theorem detK_zero_one {h k : Fin 5} (hk : h ≠ k) : detK v ε hk 0 1 = 0 := by
  rw [detK, kernel_zero_one, one_sub_parity', det_parity]
  simp

/-- `∂_z D(0, 1) = -E T (1 - κ) = -320 (1 - κ)`. -/
theorem detDz_zero_one {h k : Fin 5} (hk : h ≠ k) :
    detDz v ε hk 0 1 = -(320 * (1 - ((∫ ω, (-1 : ℝ) ^ Reading.turns ω.1
      ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ))) := by
  rw [detDz, kernel_zero_one, kernelDz_zero_one, Reading.mean_turns h k hk]
  simp only [parity_entry, Fin.val_zero, Fin.val_one]
  push_cast
  ring

theorem one_sub_kappa_pos {h k : Fin 5} (hk : h ≠ k) :
    0 < 1 - ∫ ω, (-1 : ℝ) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure := by
  have := Reading.abs_mean_parity_lt_one h k hk
  linarith [(abs_lt.1 this).2]

theorem detDz_zero_one_ne {h k : Fin 5} (hk : h ≠ k) : detDz v ε hk 0 1 ≠ 0 := by
  rw [detDz_zero_one]
  have h3 : ((1 - ∫ ω, (-1 : ℝ) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ)
      ≠ 0 := Complex.ofReal_ne_zero.2 (one_sub_kappa_pos hk).ne'
  push_cast at h3
  exact neg_ne_zero.2 (mul_ne_zero (by norm_num) h3)

/-- **The determinant at zero momentum**: `D(0, z) = (1 - E z^T)(1 - E (-z)^T)` for real `z`, `|z| ≤ 1`;
its derivative in `z` at `z = 1` is `-(320 (1 - κ))`, `κ = E(-1)^T`, and it is not zero. -/
theorem det_zero {h k : Fin 5} (hk : h ≠ k) :
    (∀ z : ℝ, |z| ≤ 1 → (1 - kernel v ε hk 1 0 z).det =
      ((1 - ∫ ω, z ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) *
        ((1 - ∫ ω, (-z) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ)) ∧
    HasDerivAt (fun z : ℂ => (1 - kernel v ε hk 1 0 z).det)
      (-(320 * (1 - ((∫ ω, (-1 : ℝ) ^ Reading.turns ω.1
        ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ)))) 1 ∧
    -(320 * (1 - ((∫ ω, (-1 : ℝ) ^ Reading.turns ω.1
        ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ))) ≠ 0 := by
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · rw [kernel_zero v ε hk 1 (integrable_const 1) z hz]
    rw [show Reading.parityPlus.map (fun x : ℝ => (x : ℂ)) = Pp from rfl,
      show Reading.parityMinus.map (fun x : ℝ => (x : ℂ)) = Pm from rfl, one_sub_parity', det_parity]
    simp
  · have h1 : ‖(1 : ℂ)‖ < Reading.rIn := by
      rw [norm_one]
      exact Reading.one_lt_rIn
    have := hasDerivAt_detK v ε hk 0 1 h1
    rw [detDz_zero_one] at this
    exact this
  · rw [← detDz_zero_one v ε hk]
    exact detDz_zero_one_ne v ε hk

/-! ## The root -/

theorem isInvertible_smul_id (d : ℂ) (hd : d ≠ 0) :
    (d • ContinuousLinearMap.id ℝ ℂ).IsInvertible :=
  ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd)).restrictScalars ℝ,
    ContinuousLinearMap.ext fun w => by
      simp [mul_comm]⟩

/-- **The root of the determinant at a momentum**: there is `z_*` with `z_*(0) = 1`, continuous and
differentiable at `0`, with `D(p, z_*(p)) = 0` for `p` near `0`; near `(0, 1)` it is the only root. -/
theorem exists_root [CompleteSpace E] {h k : Fin 5} (hk : h ≠ k) :
    ∃ zs : E → ℂ, zs 0 = 1 ∧ ContinuousAt zs 0 ∧ DifferentiableAt ℝ zs 0 ∧
      (∀ᶠ p in 𝓝 (0 : E), (1 - kernel v ε hk 1 p (zs p)).det = 0) ∧
      (∀ᶠ q in 𝓝 ((0 : E), (1 : ℂ)), (1 - kernel v ε hk 1 q.1 q.2).det = 0 ↔ q.2 = zs q.1) := by
  have hu : {q : E × ℂ | ‖q.2‖ < Reading.rIn} ∈ 𝓝 ((0 : E), (1 : ℂ)) := by
    refine nhds_norm_lt_rIn _ ?_
    show ‖(1 : ℂ)‖ < Reading.rIn
    rw [norm_one]
    exact Reading.one_lt_rIn
  have df₁ : ∀ᶠ q in 𝓝 ((0 : E), (1 : ℂ)),
      HasFDerivAt (detK v ε hk · q.2) (detDp v ε hk q.1 q.2) q.1 := by
    filter_upwards [hu] with q hq
    exact hasFDerivAt_detK v ε hk q.1 q.2 (le_of_lt hq)
  have df₂ : ∀ᶠ q in 𝓝 ((0 : E), (1 : ℂ)),
      HasFDerivAt (detK v ε hk q.1 ·) (detDzL v ε hk q.1 q.2) q.2 := by
    filter_upwards [hu] with q hq
    exact hasFDerivAt_detK_z v ε hk q.1 q.2 hq
  have cf₁ : ContinuousAt (fun q : E × ℂ => detDp v ε hk q.1 q.2) ((0 : E), (1 : ℂ)) :=
    continuousAt_detDp v ε hk
  have cf₂ : ContinuousAt (fun q : E × ℂ => detDzL v ε hk q.1 q.2) ((0 : E), (1 : ℂ)) :=
    (continuousAt_detDz v ε hk).smul continuousAt_const
  have if₂u : (detDzL v ε hk ((0 : E), (1 : ℂ)).1 ((0 : E), (1 : ℂ)).2).IsInvertible :=
    isInvertible_smul_id _ (detDz_zero_one_ne v ε hk)
  have hroot := eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hiff := eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hderiv := (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).hasFDerivAt
  have h0 : detK v ε hk ((0 : E), (1 : ℂ)).1 ((0 : E), (1 : ℂ)).2 = 0 := detK_zero_one v ε hk
  refine ⟨implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u, hiff.self_of_nhds.1 rfl,
    hderiv.continuousAt, hderiv.differentiableAt, ?_, ?_⟩
  · filter_upwards [hroot] with p hp
    exact hp.trans h0
  · filter_upwards [hiff] with q hq
    exact ⟨fun H => (hq.1 (H.trans h0.symm)).symm, fun H => (hq.2 H.symm).trans h0⟩

/-! ## The residue -/

/-- **The response between two ends on different first returns**: `G = F_A (1 - F_1)^{-1} F_B`. -/
def response {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (p : E) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  kernel v ε hk A p z * (1 - kernel v ε hk 1 p z)⁻¹ * kernel v ε hk B p z

/-- **The residue of the response at the root `zs p`**:
`-(zs p · ∂_z D(p, zs p))^{-1} F_A adj(1 - F_1) F_B` at `z = zs p`. -/
def res {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (zs : E → ℂ) (p : E) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(zs p * deriv (fun z => (1 - kernel v ε hk 1 p z).det) (zs p))⁻¹ •
    (kernel v ε hk A p (zs p) * (1 - kernel v ε hk 1 p (zs p)).adjugate * kernel v ε hk B p (zs p))

/-- The residue of a matrix response at a simple zero of the determinant. -/
theorem tendsto_residue {f : ℂ → ℂ} {d z₀ : ℂ} (hf : HasDerivAt f d z₀) (hf0 : f z₀ = 0)
    (hd : d ≠ 0) (hz₀ : z₀ ≠ 0) {KA M KB : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hKA : ContinuousAt KA z₀) (hM : ContinuousAt M z₀) (hKB : ContinuousAt KB z₀)
    (hdet : ∀ z, (M z).det = f z) :
    Tendsto (fun z => (1 - z / z₀) • (KA z * (M z)⁻¹ * KB z)) (𝓝[≠] z₀)
      (𝓝 (-(z₀ * d)⁻¹ • (KA z₀ * (M z₀).adjugate * KB z₀))) := by
  have hslope : Tendsto (slope f z₀) (𝓝[≠] z₀) (𝓝 d) := hf.tendsto_slope
  have hc : Tendsto (fun z => -(z₀⁻¹ * (slope f z₀ z)⁻¹)) (𝓝[≠] z₀) (𝓝 (-(z₀ * d)⁻¹)) := by
    rw [mul_inv]
    exact ((hslope.inv₀ hd).const_mul z₀⁻¹).neg
  have hadj : ContinuousAt (fun z => (M z).adjugate) z₀ :=
    (continuous_id.matrix_adjugate).continuousAt.comp hM
  have hN : Tendsto (fun z => KA z * (M z).adjugate * KB z) (𝓝[≠] z₀)
      (𝓝 (KA z₀ * (M z₀).adjugate * KB z₀)) :=
    (((hKA.mul hadj).mul hKB).tendsto).mono_left nhdsWithin_le_nhds
  refine (hc.smul hN).congr' ?_
  have hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := hf.eventually_ne hd
  filter_upwards [hne, self_mem_nhdsWithin] with z hfz hz
  have hzz : z - z₀ ≠ 0 := sub_ne_zero.2 hz
  rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    slope_def_field, hf0, sub_zero]
  congr 1
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
theorem tendsto_root {zs : E → ℂ} (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0) :
    Tendsto zs (𝓝 0) (𝓝 1) := by
  have h := hzc.tendsto
  rwa [hz0] at h

omit [InnerProductSpace ℝ E] in
theorem eventually_norm_root_lt {zs : E → ℂ} (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0) :
    ∀ᶠ p in 𝓝 (0 : E), ‖zs p‖ < Reading.rIn :=
  (tendsto_root hz0 hzc).norm.eventually
    (gt_mem_nhds (by rw [norm_one]; exact Reading.one_lt_rIn))

omit [InnerProductSpace ℝ E] in
theorem eventually_root_ne_zero {zs : E → ℂ} (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0) :
    ∀ᶠ p in 𝓝 (0 : E), zs p ≠ 0 :=
  (tendsto_root hz0 hzc).eventually_ne one_ne_zero

theorem continuousAt_detDz_root {h k : Fin 5} (hk : h ≠ k) {zs : E → ℂ} (hz0 : zs 0 = 1)
    (hzc : ContinuousAt zs 0) : ContinuousAt (fun p => detDz v ε hk p (zs p)) 0 := by
  have h1 := continuousAt_detDz v ε hk
  have h2 : ContinuousAt (fun p : E => (p, zs p)) 0 := continuousAt_id.prodMk hzc
  have h3 : (fun p : E => (p, zs p)) 0 = ((0 : E), (1 : ℂ)) := by
    show ((0 : E), zs 0) = ((0 : E), (1 : ℂ))
    rw [hz0]
  have h4 := ContinuousAt.comp_of_eq (g := fun q : E × ℂ => detDz v ε hk q.1 q.2)
    (f := fun p : E => (p, zs p)) h1 h2 h3
  exact h4

theorem eventually_detDz_root_ne {h k : Fin 5} (hk : h ≠ k) {zs : E → ℂ} (hz0 : zs 0 = 1)
    (hzc : ContinuousAt zs 0) : ∀ᶠ p in 𝓝 (0 : E), detDz v ε hk p (zs p) ≠ 0 := by
  have h0 : detDz v ε hk 0 (zs 0) ≠ 0 := by
    rw [hz0]
    exact detDz_zero_one_ne v ε hk
  exact (continuousAt_detDz_root v ε hk hz0 hzc).eventually_ne h0

/-- The residue of the response at a simple root `z₀` of the determinant, for one momentum. -/
theorem residue_at {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (hA : Admissible A)
    (hB : Admissible B) (zs : E → ℂ) (p : E) (hp1 : ‖zs p‖ < Reading.rIn) (hp2 : zs p ≠ 0)
    (hp3 : detDz v ε hk p (zs p) ≠ 0) (hp4 : (1 - kernel v ε hk 1 p (zs p)).det = 0) :
    Tendsto (fun z => (1 - z / zs p) • response v ε hk A B p z) (𝓝[≠] (zs p))
      (𝓝 (res v ε hk A B zs p)) := by
  have hderiv : HasDerivAt (fun z => (1 - kernel v ε hk 1 p z).det) (detDz v ε hk p (zs p)) (zs p) :=
    hasDerivAt_detK v ε hk p (zs p) hp1
  have hKA : ContinuousAt (fun z => kernel v ε hk A p z) (zs p) :=
    continuousAt_kernel_z v ε hk A hA p (zs p) hp1
  have hM : ContinuousAt (fun z => 1 - kernel v ε hk 1 p z) (zs p) :=
    continuousAt_const.sub (continuousAt_kernel_z v ε hk 1 admissible_one p (zs p) hp1)
  have hKB : ContinuousAt (fun z => kernel v ε hk B p z) (zs p) :=
    continuousAt_kernel_z v ε hk B hB p (zs p) hp1
  have H := tendsto_residue (f := fun z => (1 - kernel v ε hk 1 p z).det)
    (d := detDz v ε hk p (zs p)) (z₀ := zs p) (KA := fun z => kernel v ε hk A p z)
    (M := fun z => 1 - kernel v ε hk 1 p z) (KB := fun z => kernel v ε hk B p z)
    hderiv hp4 hp3 hp2 hKA hM hKB (fun z => rfl)
  have e : res v ε hk A B zs p = -(zs p * detDz v ε hk p (zs p))⁻¹ •
      (kernel v ε hk A p (zs p) * (1 - kernel v ε hk 1 p (zs p)).adjugate *
        kernel v ε hk B p (zs p)) := by
    unfold res
    rw [hderiv.deriv]
  rw [e]
  unfold response
  exact H

/-- **The residue at a momentum**: for every root function `zs` with `zs 0 = 1`, continuous at `0`,
and `D(p, zs p) = 0` near `0`, for all `p` near `0`, `(1 - z/zs p) G(p, z) → res p` as `z → zs p`,
`z ≠ zs p`. -/
theorem residue {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (hA : Admissible A)
    (hB : Admissible B) (zs : E → ℂ) (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0)
    (hroot : ∀ᶠ p in 𝓝 (0 : E), (1 - kernel v ε hk 1 p (zs p)).det = 0) :
    ∀ᶠ p in 𝓝 (0 : E), Tendsto (fun z => (1 - z / zs p) • response v ε hk A B p z)
      (𝓝[≠] (zs p)) (𝓝 (res v ε hk A B zs p)) := by
  filter_upwards [eventually_norm_root_lt hz0 hzc, eventually_root_ne_zero hz0 hzc,
    eventually_detDz_root_ne v ε hk hz0 hzc, hroot] with p hp1 hp2 hp3 hp4
  exact residue_at v ε hk A B hA hB zs p hp1 hp2 hp3 hp4

/-- The residue as a function of `(p, z)`. -/
def resAt {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (p : E) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(z * detDz v ε hk p z)⁻¹ •
    (kernel v ε hk A p z * (1 - kernel v ε hk 1 p z).adjugate * kernel v ε hk B p z)

theorem continuousAt_resAt {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ)
    (hA : Admissible A) (hB : Admissible B) :
    ContinuousAt (fun q : E × ℂ => resAt v ε hk A B q.1 q.2) ((0 : E), (1 : ℂ)) := by
  have h1 : ‖((0 : E), (1 : ℂ)).2‖ < Reading.rIn := by
    show ‖(1 : ℂ)‖ < Reading.rIn
    rw [norm_one]
    exact Reading.one_lt_rIn
  have hD : ContinuousAt (fun q : E × ℂ => q.2 * detDz v ε hk q.1 q.2) ((0 : E), (1 : ℂ)) :=
    continuousAt_snd.mul (continuousAt_detDz v ε hk)
  have hD0 : ((0 : E), (1 : ℂ)).2 * detDz v ε hk ((0 : E), (1 : ℂ)).1 ((0 : E), (1 : ℂ)).2 ≠ 0 :=
    mul_ne_zero one_ne_zero (detDz_zero_one_ne v ε hk)
  have hKA := continuousAt_kernel_pz v ε hk A hA _ h1
  have hK1 := continuousAt_kernel_pz v ε hk 1 admissible_one _ h1
  have hKB := continuousAt_kernel_pz v ε hk B hB _ h1
  have hadj : ContinuousAt (fun q : E × ℂ => (1 - kernel v ε hk 1 q.1 q.2).adjugate)
      ((0 : E), (1 : ℂ)) :=
    (continuous_id.matrix_adjugate).continuousAt.comp (continuousAt_const.sub hK1)
  exact (hD.inv₀ hD0).neg.smul ((hKA.mul hadj).mul hKB)

theorem integrable_of_admissible {h k : Fin 5} (hk : h ≠ k) {W : Reading.Word h k → ℝ}
    (hW : Admissible W) : Integrable W (Reading.returnPMF h k hk).toMeasure := by
  obtain ⟨c, hc⟩ := hW
  refine (integrable_bound hk (|c| * domC)).mono' (Reading.aesm_word h k hk _)
    (Eventually.of_forall fun ω => ?_)
  have h1 := abs_weight_le hc ω
  have h2 := rIn_bound1 (Reading.turns ω.1)
  have h3 : (1 : ℝ) ≤ Reading.rIn ^ Reading.turns ω.1 := one_le_pow₀ Reading.one_lt_rIn.le
  have hT : (0 : ℝ) ≤ Reading.turns ω.1 := Nat.cast_nonneg _
  rw [Real.norm_eq_abs]
  calc |W ω| ≤ |c| * (1 + Reading.turns ω.1) := h1
    _ ≤ |c| * ((1 + Reading.turns ω.1) * Reading.rIn ^ Reading.turns ω.1) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)
    _ ≤ |c| * (domC * Reading.rho ^ Reading.turns ω.1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    _ = |c| * domC * Reading.rho ^ Reading.turns ω.1 := by ring

/-- The kernel of an integrable weight at `(0, 1)`: `(E W) P₊ + (E W (-1)^T) P₋`. -/
theorem kernel_zero_one' {h k : Fin 5} (hk : h ≠ k) (W : Reading.Word h k → ℝ)
    (hW : Integrable W (Reading.returnPMF h k hk).toMeasure) :
    kernel v ε hk W 0 1 = ((∫ ω, W ω ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) • Pp +
      ((∫ ω, W ω * (-1) ^ Reading.turns ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) • Pm := by
  have h1 := kernel_zero v ε hk W hW 1 (by norm_num)
  simp only [one_pow, mul_one, Complex.ofReal_one] at h1
  exact h1

/-- **At zero momentum the residue at the root `1` is `(E A · E B/320) P₊`.** -/
theorem resAt_zero_one {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ)
    (hA : Integrable A (Reading.returnPMF h k hk).toMeasure)
    (hB : Integrable B (Reading.returnPMF h k hk).toMeasure) :
    resAt v ε hk A B 0 1 = (((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
      (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) • Pp := by
  have hκ := (one_sub_kappa_pos hk).ne'
  rw [resAt, kernel_zero_one' v ε hk A hA, kernel_zero_one' v ε hk B hB, kernel_zero_one,
    one_sub_parity', adjugate_parity, parity_mul', parity_mul', detDz_zero_one, smul_add,
    smul_smul, smul_smul]
  have e : ((((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
      (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) • Pp) =
      ((((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
      (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) • Pp) + (0 : ℂ) • Pm := by
    rw [zero_smul, add_zero]
  rw [e]
  have hκc : (1 : ℂ) - ((∫ ω, (-1 : ℝ) ^ Reading.turns ω.1
      ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) ≠ 0 := by
    have := Complex.ofReal_ne_zero.2 hκ
    push_cast at this
    exact this
  congr 2
  · field_simp
    push_cast
    ring
  · simp

/-- Where `|zs p| < rIn`, the residue is the value of `resAt` at `(p, zs p)`. -/
theorem res_eq_resAt {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (zs : E → ℂ) (p : E)
    (hp : ‖zs p‖ < Reading.rIn) : res v ε hk A B zs p = resAt v ε hk A B p (zs p) := by
  have hderiv : HasDerivAt (fun z => (1 - kernel v ε hk 1 p z).det) (detDz v ε hk p (zs p)) (zs p) :=
    hasDerivAt_detK v ε hk p (zs p) hp
  unfold res resAt
  rw [hderiv.deriv]

theorem tendsto_resAt {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (hA : Admissible A)
    (hB : Admissible B) (zs : E → ℂ) (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0) :
    Tendsto (fun p => resAt v ε hk A B p (zs p)) (𝓝 0) (𝓝 (resAt v ε hk A B 0 1)) := by
  have h1 : Tendsto (fun q : E × ℂ => resAt v ε hk A B q.1 q.2) (𝓝 ((0 : E), (1 : ℂ)))
      (𝓝 (resAt v ε hk A B 0 1)) := (continuousAt_resAt v ε hk A B hA hB).tendsto
  have h2 : Tendsto (fun p : E => (p, zs p)) (𝓝 0) (𝓝 ((0 : E), (1 : ℂ))) :=
    tendsto_id.prodMk_nhds (tendsto_root hz0 hzc)
  have h3 := Filter.Tendsto.comp (g := fun q : E × ℂ => resAt v ε hk A B q.1 q.2)
    (f := fun p : E => (p, zs p)) h1 h2
  exact h3

/-- **The limit of the residue as the momentum tends to zero**: `res p → (E A · E B / 320) P₊`. -/
theorem residue_limit {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (hA : Admissible A)
    (hB : Admissible B) (zs : E → ℂ) (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0) :
    Tendsto (res v ε hk A B zs) (𝓝 0)
      (𝓝 ((((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
        (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) •
          Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) := by
  have hlim := tendsto_resAt v ε hk A B hA hB zs hz0 hzc
  rw [resAt_zero_one v ε hk A B (integrable_of_admissible hk hA)
    (integrable_of_admissible hk hB)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_norm_root_lt hz0 hzc] with p hp
  exact (res_eq_resAt v ε hk A B zs p hp).symm

/-- **The three limits of the readings**: with the weights `1` and `Y`, the residue tends to `P₊/320`,
`(R/320) P₊` and `(R²/320) P₊`. -/
theorem residue_limit_readings {h k : Fin 5} (hk : h ≠ k) (e : ZMod 2) (zs : E → ℂ) (hz0 : zs 0 = 1)
    (hzc : ContinuousAt zs 0) :
    Tendsto (res v ε hk 1 1 zs) (𝓝 0)
      (𝓝 (((1 / 320 : ℝ) : ℂ) • Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) ∧
    Tendsto (res v ε hk 1 (fun ω => Reading.readY e h k ω.1) zs) (𝓝 0)
      (𝓝 (((RestEnergy.restEnergyRatio / 320 : ℝ) : ℂ) •
        Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) ∧
    Tendsto (res v ε hk (fun ω => Reading.readY e h k ω.1) 1 zs) (𝓝 0)
      (𝓝 (((RestEnergy.restEnergyRatio / 320 : ℝ) : ℂ) •
        Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) ∧
    Tendsto (res v ε hk (fun ω => Reading.readY e h k ω.1) (fun ω => Reading.readY e h k ω.1) zs)
      (𝓝 0) (𝓝 (((RestEnergy.restEnergyRatio ^ 2 / 320 : ℝ) : ℂ) •
        Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) := by
  have e1 := integral_one' (h := h) (k := k) hk
  have eY := (Reading.mean_readY e h k hk).2
  have hY := admissible_readY hk e
  have l11 := residue_limit v ε hk 1 1 admissible_one admissible_one zs hz0 hzc
  have l1Y := residue_limit v ε hk 1 _ admissible_one hY zs hz0 hzc
  have lY1 := residue_limit v ε hk _ 1 hY admissible_one zs hz0 hzc
  have lYY := residue_limit v ε hk _ _ hY hY zs hz0 hzc
  rw [e1] at l11 l1Y lY1
  rw [eY] at l1Y lY1 lYY
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using l11
  · simpa using l1Y
  · simpa using lY1
  · simpa [sq] using lYY

/-- **Control at zero momentum**: the residue at the root `zs 0 = 1` is `(E A · E B/320) P₊`, and along
real `z < 1`, `(1 - z) G(0, z)` tends to it: the residue `E A · E B / E T` times `P₊` of the pole between
two ends at rest. -/
theorem residue_at_rest {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ) (hA : Admissible A)
    (hB : Admissible B) (zs : E → ℂ) (hz0 : zs 0 = 1) (hzc : ContinuousAt zs 0)
    (hroot : ∀ᶠ p in 𝓝 (0 : E), (1 - kernel v ε hk 1 p (zs p)).det = 0) :
    res v ε hk A B zs 0 = (((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
        (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) •
          Reading.parityPlus.map (fun x : ℝ => (x : ℂ)) ∧
    Tendsto (fun z : ℝ => (1 - (z : ℂ)) • response v ε hk A B 0 z) (𝓝[<] 1)
      (𝓝 ((((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
        (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) •
          Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) := by
  have h1 : ‖zs 0‖ < Reading.rIn := by
    rw [hz0, norm_one]
    exact Reading.one_lt_rIn
  have hres0 : res v ε hk A B zs 0 = (((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
      (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) • Pp := by
    rw [res_eq_resAt v ε hk A B zs 0 h1, hz0]
    exact resAt_zero_one v ε hk A B (integrable_of_admissible hk hA) (integrable_of_admissible hk hB)
  refine ⟨hres0, ?_⟩
  have h8 := (residue v ε hk A B hA hB zs hz0 hzc hroot).self_of_nhds
  rw [hres0, hz0] at h8
  have hemb : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝[<] 1) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast (ne_of_lt hz)
  refine (h8.comp hemb).congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, div_one]

/-- **The pole between two ends at a momentum**: the root `zs` of statement `exists_root`, the residue
of the response at it for all momenta near `0`, and the limit of that residue at `p → 0`. -/
theorem pole_at_momentum [CompleteSpace E] {h k : Fin 5} (hk : h ≠ k) (A B : Reading.Word h k → ℝ)
    (hA : Admissible A) (hB : Admissible B) :
    ∃ zs : E → ℂ, zs 0 = 1 ∧ ContinuousAt zs 0 ∧ DifferentiableAt ℝ zs 0 ∧
      (∀ᶠ p in 𝓝 (0 : E), (1 - kernel v ε hk 1 p (zs p)).det = 0) ∧
      (∀ᶠ q in 𝓝 ((0 : E), (1 : ℂ)), (1 - kernel v ε hk 1 q.1 q.2).det = 0 ↔ q.2 = zs q.1) ∧
      (∀ᶠ p in 𝓝 (0 : E), Tendsto (fun z => (1 - z / zs p) • response v ε hk A B p z)
        (𝓝[≠] (zs p)) (𝓝 (res v ε hk A B zs p))) ∧
      Tendsto (res v ε hk A B zs) (𝓝 0)
        (𝓝 ((((∫ ω, A ω ∂(Reading.returnPMF h k hk).toMeasure) *
          (∫ ω, B ω ∂(Reading.returnPMF h k hk).toMeasure) / 320 : ℝ) : ℂ) •
            Reading.parityPlus.map (fun x : ℝ => (x : ℂ)))) := by
  obtain ⟨zs, hz0, hzc, hzd, hroot, huniq⟩ := exists_root v ε hk
  exact ⟨zs, hz0, hzc, hzd, hroot, huniq, residue v ε hk A B hA hB zs hz0 hzc hroot,
    residue_limit v ε hk A B hA hB zs hz0 hzc⟩

end

end ClosedDescription.PoleAtMomentum
