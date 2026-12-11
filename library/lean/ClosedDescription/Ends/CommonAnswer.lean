import Mathlib

/-!
# The phase of a completed common answer

Two ends give the same binary answer, both `0` or both `1`. The record of the answers is a matrix
`W` with `Wᴴ W = 1`: every branch is kept. `E` is the projector on the common answer `1`
(`E E = E`, `Eᴴ = E`). Each end applies its own binary phase, `c_A` and `c_B`, to its answer `1`;
since the two ends answer alike, the two phases act as `1` on `1 - E` and as `c_A c_B` on `E`, and
what is read back is `Wᴴ (1 - E + c E) W` with `c = c_A c_B`.

This file shows:

* at zero phase nothing is changed, and what is read back is the part of the record off the common
  answer weighted by `1` plus the part on it weighted by `c_A c_B` (`readBack_one`,
  `readBack_two_ends`);
* between two records `W_A` and `W_B`, with no condition on them, the change of the reading from
  zero phase to the phase `c` is `(c - 1) W_Bᴴ E W_A`, and along `c = e^{-iv}` its derivative at
  `v = 0` is `-i W_Bᴴ E W_A`: `i` times the slope of the phase is the matrix `W_Bᴴ E W_A`
  (`increment`);
* at the half turn `c = -1` the reading is `1 - 2 Wᴴ E W` (`half_turn`);
* an update `A + ζ B` that is affine in the carried phase `ζ` is fixed by its readings at zero phase
  and at the half turn: it is the reading itself (`affine_unique`);
* conditions put together one after another, `V (i + 1) = B_{i+1} V i` with commuting projectors
  `B_i`, leave one pair of answers, `V k` and `1 - V k` (`accumulation`, `accumulation_pair`);
* the labels, the sets of two of the five lines, each line read with the sign `-1` on the labels
  that contain it: the signs on all five lines tell the labels apart, and the signs on any four
  already do; of the hundred ordered pairs of labels ten agree on all lines and fifty-two on one
  given line (`labels_agree_iff`, `card_agree`);
* a control: for projectors `F ≤ E` the update `1 + (ζ - 1) E` on the whole common answer and the
  update `1 + (ζ - 1)(E - F)` without the part `F` are both unitary on the unit circle, both `1` at
  zero phase and both commute with `E` and with `F`; on a state `a + b` with `E a = 0`, `F b = b`,
  `|a|² = 1 - p`, `|b|² = p` the first reads `(1 - p) + p ζ` and the second `1`, so that at the half
  turn their squared moduli `(1 - 2p)²` and `1` differ by `4 p (1 - p)` (`updates_unitary`,
  `updates_differ`); the two products of shares `27/3700` and `63/9250` (`shares`).

Thing: a record `W` (`Wᴴ W = 1`) of a common answer of two ends, the projector `E` on that answer,
  and the binary phases that the two ends apply to it.
Unknown: what the two ends read back as a function of the carried phase; what fixes an update of it.
Uses: Mathlib only (matrices and their conjugate transpose, the unitary group, the complex
  exponential and its derivative, finite sets).
Gives: `readBack_two_ends`, `increment`, `half_turn`, `affine_unique`, `accumulation_pair`,
  `labels_agree_iff`, `card_agree`, `updates_unitary`, `updates_differ`.
-/

namespace ClosedDescription.CommonAnswer

open scoped Matrix

/-! ## What is read back -/

section ReadBack

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- What the two ends read back of the record `W` when the phase `c` acts on the common answer `E`
and `1` acts on the rest: `Wᴴ (1 - E + c E) W`. -/
def readBack (W : Matrix m n ℂ) (E : Matrix m m ℂ) (c : ℂ) : Matrix n n ℂ :=
  Wᴴ * (1 - E + c • E) * W

/-- The same between two records `W_A` and `W_B`: `W_Bᴴ (1 - E + c E) W_A`. -/
def between (WB WA : Matrix m n ℂ) (E : Matrix m m ℂ) (c : ℂ) : Matrix n n ℂ :=
  WBᴴ * (1 - E + c • E) * WA

theorem readBack_eq_between (W : Matrix m n ℂ) (E : Matrix m m ℂ) (c : ℂ) :
    readBack W E c = between W W E c :=
  rfl

/-- The phase enters affinely: `W_Bᴴ (1 - E + c E) W_A = W_Bᴴ W_A - W_Bᴴ E W_A + c W_Bᴴ E W_A`. -/
theorem between_eq (WB WA : Matrix m n ℂ) (E : Matrix m m ℂ) (c : ℂ) :
    between WB WA E c = WBᴴ * WA - WBᴴ * E * WA + c • (WBᴴ * E * WA) := by
  simp only [between, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]

/-- **(1) Zero phase.** Every branch of the record is kept (`Wᴴ W = 1`): at `c = 1` nothing is
changed. -/
theorem readBack_one [DecidableEq n] (W : Matrix m n ℂ) (E : Matrix m m ℂ) (hW : Wᴴ * W = 1) :
    readBack W E 1 = 1 := by
  rw [readBack, one_smul, sub_add_cancel, Matrix.mul_one, hW]

/-- **(1) What the two ends read back.** The part of the record off the common answer is read with
`1`, the part on it with the product `c_A c_B` of the two binary phases. -/
theorem readBack_two_ends (W : Matrix m n ℂ) (E : Matrix m m ℂ) (hE : E * E = E) (hEh : Eᴴ = E)
    (cA cB : ℂ) :
    ((1 - E) * W)ᴴ * ((1 - E) * W) + (cA * cB) • ((E * W)ᴴ * (E * W)) =
      readBack W E (cA * cB) := by
  have hc : (1 - E) * (1 - E) = 1 - E := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hE, sub_self, sub_zero]
  have h1 : ((1 - E) * W)ᴴ * ((1 - E) * W) = Wᴴ * (1 - E) * W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEh]
    calc Wᴴ * (1 - E) * ((1 - E) * W) = Wᴴ * ((1 - E) * (1 - E)) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (1 - E) * W := by rw [hc]
  have h2 : (E * W)ᴴ * (E * W) = Wᴴ * E * W := by
    rw [Matrix.conjTranspose_mul, hEh]
    calc Wᴴ * E * (E * W) = Wᴴ * (E * E) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * E * W := by rw [hE]
  rw [h1, h2, readBack, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **(2) The increment.** Between two records, with no condition on them, the change of the reading
from zero phase to the phase `c` is `(c - 1) W_Bᴴ E W_A`. -/
theorem increment_sub (WB WA : Matrix m n ℂ) (E : Matrix m m ℂ) (c : ℂ) :
    between WB WA E c - between WB WA E 1 = (c - 1) • (WBᴴ * E * WA) := by
  simp only [between_eq, sub_smul, one_smul]
  abel

open scoped Matrix.Norms.Elementwise in
/-- **(2) The slope of the phase.** Along `c = e^{-iv}` the reading between two records has at
`v = 0` the derivative `-i W_Bᴴ E W_A`. (The matrices carry the entrywise norm; every norm on a
finite-dimensional space gives the same derivative.) -/
theorem hasDerivAt_between [Fintype n] (WB WA : Matrix m n ℂ) (E : Matrix m m ℂ) :
    HasDerivAt (fun v : ℝ => between WB WA E (Complex.exp (-Complex.I * v)))
      ((-Complex.I) • (WBᴴ * E * WA)) 0 := by
  have hexp : HasDerivAt (fun v : ℝ => Complex.exp (-Complex.I * v)) (-Complex.I) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I)).cexp
    simpa using h
  have hfun : (fun v : ℝ => between WB WA E (Complex.exp (-Complex.I * v))) =
      fun v : ℝ => (WBᴴ * WA - WBᴴ * E * WA) + Complex.exp (-Complex.I * v) • (WBᴴ * E * WA) := by
    funext v
    rw [between_eq]
  rw [hfun]
  exact (hexp.smul_const (WBᴴ * E * WA)).const_add _

open scoped Matrix.Norms.Elementwise in
/-- **(2) The increment and the slope of the phase**, together: `i` times the slope is the matrix
`W_Bᴴ E W_A`, whatever the partner record. -/
theorem increment [Fintype n] (WB WA : Matrix m n ℂ) (E : Matrix m m ℂ) (c : ℂ) :
    between WB WA E c - between WB WA E 1 = (c - 1) • (WBᴴ * E * WA) ∧
      HasDerivAt (fun v : ℝ => between WB WA E (Complex.exp (-Complex.I * v)))
        ((-Complex.I) • (WBᴴ * E * WA)) 0 :=
  ⟨increment_sub WB WA E c, hasDerivAt_between WB WA E⟩

/-- **(3) The half turn.** At `c = -1` the reading is `1 - 2 Wᴴ E W`. -/
theorem half_turn [DecidableEq n] (W : Matrix m n ℂ) (E : Matrix m m ℂ) (hW : Wᴴ * W = 1) :
    readBack W E (-1) = 1 - (2 : ℂ) • (Wᴴ * E * W) := by
  rw [readBack_eq_between, between_eq, hW, neg_one_smul, two_smul]
  abel

/-! ## What fixes the update -/

/-- **(4) An update affine in the carried phase is fixed by two readings.** If `A + B` is the
reading at zero phase and `A - B` the reading at the half turn, then `A + ζ B` is the reading at
every phase `ζ`. -/
theorem affine_unique [DecidableEq n] (W : Matrix m n ℂ) (E : Matrix m m ℂ) (hW : Wᴴ * W = 1)
    (A B : Matrix n n ℂ) (h1 : A + B = 1) (hhalf : A - B = 1 - (2 : ℂ) • (Wᴴ * E * W)) (ζ : ℂ) :
    A + ζ • B = readBack W E ζ := by
  have h2B : (2 : ℂ) • B = (2 : ℂ) • (Wᴴ * E * W) := by
    have hsub : (A + B) - (A - B) = (2 : ℂ) • B := by
      rw [two_smul]
      abel
    rw [← hsub, h1, hhalf]
    abel
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hB : B = Wᴴ * E * W := by
    calc B = (2 : ℂ)⁻¹ • (2 : ℂ) • B := (inv_smul_smul₀ h2 B).symm
      _ = (2 : ℂ)⁻¹ • (2 : ℂ) • (Wᴴ * E * W) := by rw [h2B]
      _ = Wᴴ * E * W := inv_smul_smul₀ h2 _
  have hA : A = 1 - Wᴴ * E * W := by
    rw [← hB]
    exact eq_sub_of_add_eq h1
  rw [hA, hB, readBack_eq_between, between_eq, hW]

end ReadBack

section Accumulation

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **(5) Conditions put together one after another.** With `V 0 = 1` and
`V (i + 1) = B_{i+1} V i`, the answers `V i - V (i + 1)` that the successive conditions remove add
up to `1 - V k`. (The identity needs only `V 0 = 1`; the projectors and their commuting are what
make `V k` and `1 - V k` a pair of answers, `accumulation_pair`.) -/
theorem accumulation (Bs : List (Matrix m m ℂ))
    (_hproj : ∀ B ∈ Bs, B * B = B ∧ Bᴴ = B)
    (_hcomm : ∀ B ∈ Bs, ∀ B' ∈ Bs, B * B' = B' * B)
    (V : ℕ → Matrix m m ℂ) (hV0 : V 0 = 1)
    (_hV : ∀ (i : ℕ) (hi : i < Bs.length), V (i + 1) = Bs[i]'hi * V i) :
    ∑ i ∈ Finset.range Bs.length, (V i - V (i + 1)) = 1 - V Bs.length := by
  rw [Finset.sum_range_sub', hV0]

/-- **(5) One pair of answers.** For commuting projectors `B_1, …, B_k` the accumulated condition
`V k` is a projector, so is `1 - V k`, and the two are orthogonal. -/
theorem accumulation_pair (Bs : List (Matrix m m ℂ))
    (hproj : ∀ B ∈ Bs, B * B = B ∧ Bᴴ = B)
    (hcomm : ∀ B ∈ Bs, ∀ B' ∈ Bs, B * B' = B' * B)
    (V : ℕ → Matrix m m ℂ) (hV0 : V 0 = 1)
    (hV : ∀ (i : ℕ) (hi : i < Bs.length), V (i + 1) = Bs[i]'hi * V i) :
    (V Bs.length * V Bs.length = V Bs.length ∧ (V Bs.length)ᴴ = V Bs.length) ∧
      ((1 - V Bs.length) * (1 - V Bs.length) = 1 - V Bs.length ∧
        (1 - V Bs.length)ᴴ = 1 - V Bs.length) ∧
      V Bs.length * (1 - V Bs.length) = 0 := by
  have key : ∀ i, i ≤ Bs.length →
      V i * V i = V i ∧ (V i)ᴴ = V i ∧ ∀ B ∈ Bs, B * V i = V i * B := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hV0]
      exact ⟨Matrix.one_mul 1, Matrix.conjTranspose_one,
        fun B _ => by rw [Matrix.mul_one, Matrix.one_mul]⟩
    | succ i ih =>
      intro hi
      have hlt : i < Bs.length := hi
      obtain ⟨hVV, hVh, hVc⟩ := ih hlt.le
      have hmem : Bs[i]'hlt ∈ Bs := List.getElem_mem hlt
      obtain ⟨hBB, hBh⟩ := hproj _ hmem
      have hBV := hVc _ hmem
      rw [hV i hlt]
      refine ⟨?_, ?_, ?_⟩
      · calc Bs[i] * V i * (Bs[i] * V i) = Bs[i] * (V i * Bs[i]) * V i := by
              simp only [mul_assoc]
          _ = Bs[i] * (Bs[i] * V i) * V i := by rw [hBV]
          _ = Bs[i] * Bs[i] * (V i * V i) := by simp only [mul_assoc]
          _ = Bs[i] * V i := by rw [hBB, hVV]
      · rw [Matrix.conjTranspose_mul, hVh, hBh, hBV]
      · intro B hB
        calc B * (Bs[i] * V i) = B * Bs[i] * V i := by rw [mul_assoc]
          _ = Bs[i] * B * V i := by rw [hcomm B hB _ hmem]
          _ = Bs[i] * (B * V i) := by rw [mul_assoc]
          _ = Bs[i] * (V i * B) := by rw [hVc B hB]
          _ = Bs[i] * V i * B := by rw [mul_assoc]
  obtain ⟨hVV, hVh, -⟩ := key Bs.length le_rfl
  refine ⟨⟨hVV, hVh⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [sub_mul, mul_sub, one_mul, mul_one, hVV, sub_self, sub_zero]
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hVh]
  · rw [mul_sub, mul_one, hVV, sub_self]

end Accumulation

/-! ## The labels: two lines out of five -/

/-- The labels: the sets of two of the five lines. -/
def labels : Finset (Finset (Fin 5)) :=
  Finset.powersetCard 2 Finset.univ

/-- The sign of the line `t` on the label `y`: `-1` when `t ∈ y`, else `1`. -/
def lineSign (t : Fin 5) (y : Finset (Fin 5)) : ℤ :=
  if t ∈ y then -1 else 1

/-- There are ten labels. -/
theorem card_labels : labels.card = 10 := by
  decide +kernel

/-- The same statement as `labels_agree_iff`, for all labels at once (decided by the kernel). -/
theorem labels_agree_all :
    ∀ y ∈ labels, ∀ y' ∈ labels,
      ((∀ t, lineSign t y = lineSign t y') ↔ y = y') ∧
        ∀ d : Fin 5, (∀ t, t ≠ d → lineSign t y = lineSign t y') → y = y' := by
  decide +kernel

/-- **(6) The signs tell the labels apart.** Two labels have the same sign on all five lines exactly
when they are the same label; the same sign on the four lines other than any one line `d` already
makes them the same. -/
theorem labels_agree_iff (y y' : Finset (Fin 5)) (hy : y ∈ labels) (hy' : y' ∈ labels) :
    ((∀ t, lineSign t y = lineSign t y') ↔ y = y') ∧
      ∀ d : Fin 5, (∀ t, t ≠ d → lineSign t y = lineSign t y') → y = y' :=
  labels_agree_all y hy y' hy'

/-- **(6) The counts.** Of the `100` ordered pairs of labels, `10` agree on all lines, and for every
line `h`, `52` agree on `h` alone (`4² + 6²`: four labels contain `h`, six do not). -/
theorem card_agree :
    (labels ×ˢ labels).card = 100 ∧
      ((labels ×ˢ labels).filter (fun p => ∀ t, lineSign t p.1 = lineSign t p.2)).card = 10 ∧
      ∀ h : Fin 5,
        ((labels ×ˢ labels).filter (fun p => lineSign h p.1 = lineSign h p.2)).card = 52 := by
  decide +kernel

/-! ## A control: two updates that agree at zero phase -/

section Control

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The update on the whole common answer: `1 + (ζ - 1) E`. -/
def updateE (E : Matrix m m ℂ) (ζ : ℂ) : Matrix m m ℂ :=
  1 + (ζ - 1) • E

/-- The update without the part `F` of the common answer: `1 + (ζ - 1) (E - F)`. -/
def updateEF (E F : Matrix m m ℂ) (ζ : ℂ) : Matrix m m ℂ :=
  1 + (ζ - 1) • (E - F)

/-- For a projector `P`: `(1 + a P)(1 + b P) = 1 + (a + b + a b) P`. -/
theorem projector_update_mul (P : Matrix m m ℂ) (hP : P * P = P) (a b : ℂ) :
    (1 + a • P) * (1 + b • P) = 1 + (a + b + a * b) • P := by
  have h : (a • P) * (b • P) = (a * b) • P := by
    rw [smul_mul_smul_comm, hP]
  simp only [add_mul, mul_add, one_mul, mul_one, h, add_smul]
  abel

/-- For a projector `P` and `‖ζ‖ = 1`, the update `1 + (ζ - 1) P` is unitary. -/
theorem projector_update_mem_unitaryGroup (P : Matrix m m ℂ) (hP : P * P = P) (hPh : Pᴴ = P)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    1 + (ζ - 1) • P ∈ Matrix.unitaryGroup m ℂ := by
  have hz : ζ * star ζ = 1 := by
    have h := Complex.mul_conj ζ
    rw [Complex.normSq_eq_norm_sq, hζ] at h
    simpa using h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hPh, projector_update_mul P hP]
  have hc : (ζ - 1) + star (ζ - 1) + (ζ - 1) * star (ζ - 1) = 0 := by
    rw [star_sub, star_one]
    linear_combination hz
  rw [hc, zero_smul, add_zero]

/-- **(7) The two updates.** For projectors `F ≤ E` (`E F = F = F E`): on the unit circle both
updates are unitary; at zero phase both are `1`; both commute with `E` and with `F`. -/
theorem updates_unitary (E F : Matrix m m ℂ) (hE : E * E = E) (hEh : Eᴴ = E) (hF : F * F = F)
    (hFh : Fᴴ = F) (hEF : E * F = F) (hFE : F * E = F) :
    (∀ ζ : ℂ, ‖ζ‖ = 1 →
        updateE E ζ ∈ Matrix.unitaryGroup m ℂ ∧ updateEF E F ζ ∈ Matrix.unitaryGroup m ℂ) ∧
      (updateE E 1 = 1 ∧ updateEF E F 1 = 1) ∧
      ∀ ζ : ℂ, (Commute (updateE E ζ) E ∧ Commute (updateE E ζ) F) ∧
        (Commute (updateEF E F ζ) E ∧ Commute (updateEF E F ζ) F) := by
  have hD : (E - F) * (E - F) = E - F := by
    simp only [sub_mul, mul_sub, hE, hEF, hFE, hF, sub_self, sub_zero]
  have hDh : (E - F)ᴴ = E - F := by
    rw [Matrix.conjTranspose_sub, hEh, hFh]
  have cEF : Commute E F := by
    change E * F = F * E
    rw [hEF, hFE]
  refine ⟨fun ζ hζ => ⟨projector_update_mem_unitaryGroup E hE hEh ζ hζ,
    projector_update_mem_unitaryGroup (E - F) hD hDh ζ hζ⟩, ⟨?_, ?_⟩,
    fun ζ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simp [updateE]
  · simp [updateEF]
  · exact (Commute.one_left E).add_left ((Commute.refl E).smul_left (ζ - 1))
  · exact (Commute.one_left F).add_left (cEF.smul_left (ζ - 1))
  · exact (Commute.one_left E).add_left (((Commute.refl E).sub_left cEF.symm).smul_left (ζ - 1))
  · exact (Commute.one_left F).add_left ((cEF.sub_left (Commute.refl F)).smul_left (ζ - 1))

/-- **(7) A reading at the half turn tells the two updates apart.** For `ψ = a + b` with
`E a = 0`, `F b = b`, `|a|² = 1 - p`, `|b|² = p`: the update on the whole common answer reads
`(1 - p) + p ζ`, the update without `F` reads `1`; at `ζ = -1` the squared moduli are `(1 - 2p)²`
and `1`, which differ by `4 p (1 - p)`. (Neither the idempotence of `E` and `F`, nor `Fᴴ = F`, nor
the bounds on `p` are needed for these identities.) -/
theorem updates_differ (E F : Matrix m m ℂ) (_hE : E * E = E) (hEh : Eᴴ = E) (_hF : F * F = F)
    (_hFh : Fᴴ = F) (hEF : E * F = F) (hFE : F * E = F) (a b ψ : m → ℂ) (hψ : ψ = a + b)
    (ha : E *ᵥ a = 0) (hb : F *ᵥ b = b) (p : ℝ) (haa : star a ⬝ᵥ a = 1 - p)
    (hbb : star b ⬝ᵥ b = p) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    (∀ ζ : ℂ, star ψ ⬝ᵥ (updateE E ζ *ᵥ ψ) = (1 - p) + p * ζ ∧
        star ψ ⬝ᵥ (updateEF E F ζ *ᵥ ψ) = 1) ∧
      ‖star ψ ⬝ᵥ (updateE E (-1) *ᵥ ψ)‖ ^ 2 = (1 - 2 * p) ^ 2 ∧
      ‖star ψ ⬝ᵥ (updateEF E F (-1) *ᵥ ψ)‖ ^ 2 = 1 ∧
      1 - (1 - 2 * p) ^ 2 = 4 * p * (1 - p) := by
  have hEb : E *ᵥ b = b := by
    rw [← hb, Matrix.mulVec_mulVec, hEF]
  have hFa : F *ᵥ a = 0 := by
    rw [← hFE, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
  have hab : star a ⬝ᵥ b = 0 := by
    rw [← hEb, Matrix.dotProduct_mulVec, ← hEh, ← Matrix.star_mulVec, ha, star_zero,
      zero_dotProduct]
  have hba : star b ⬝ᵥ a = 0 := by
    rw [← hEb, Matrix.star_mulVec, hEh, ← Matrix.dotProduct_mulVec, ha, dotProduct_zero]
  have hEψ : E *ᵥ ψ = b := by
    rw [hψ, Matrix.mulVec_add, ha, hEb, zero_add]
  have hDψ : (E - F) *ᵥ ψ = 0 := by
    rw [Matrix.sub_mulVec, hEψ, hψ, Matrix.mulVec_add, hFa, hb, zero_add, sub_self]
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    rw [hψ, star_add, add_dotProduct, dotProduct_add, dotProduct_add, haa, hbb, hab, hba]
    ring
  have hψb : star ψ ⬝ᵥ b = p := by
    rw [hψ, star_add, add_dotProduct, hab, hbb, zero_add]
  have r1 : ∀ ζ : ℂ, star ψ ⬝ᵥ (updateE E ζ *ᵥ ψ) = (1 - p) + p * ζ := by
    intro ζ
    rw [updateE, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hEψ,
      dotProduct_add, dotProduct_smul, hψψ, hψb, smul_eq_mul]
    ring
  have r2 : ∀ ζ : ℂ, star ψ ⬝ᵥ (updateEF E F ζ *ᵥ ψ) = 1 := by
    intro ζ
    rw [updateEF, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hDψ, smul_zero,
      add_zero, hψψ]
  refine ⟨fun ζ => ⟨r1 ζ, r2 ζ⟩, ?_, ?_, ?_⟩
  · rw [r1]
    have h : (1 - (p : ℂ)) + p * (-1) = ((1 - 2 * p : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [r2, norm_one, one_pow]
  · ring

end Control

/-- **(7) The two products of shares**: `(60/296)(9/250) = 27/3700` and
`(56/296)(9/250) = 63/9250`. -/
theorem shares :
    (60 : ℚ) / 296 * (9 / 250) = 27 / 3700 ∧ (56 : ℚ) / 296 * (9 / 250) = 63 / 9250 := by
  constructor <;> norm_num

end ClosedDescription.CommonAnswer
