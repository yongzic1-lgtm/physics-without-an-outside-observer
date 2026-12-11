import Mathlib
import ClosedDescription.Return.RestEnergy

/-!
# Endpoint and first-return weights, IV: the stationary shares

The full chain of the `320` turns is `RestEnergy.turnWalk` (`B/4`). The source records the six arrivals
`O` (the five arrivals at the origin and the arrival at the other end of the departure edge); the
`296` turns that start elsewhere are retained.

* `O` is the union of the five arrivals at `o` and the two orientations of the recorded edge, which meet
  at `(o, h)` (`sourceArrivals_eq_union`, `arrivals_inter_edge`).
* Two successive turns that both start in `O` lead out of `O`: `B_OO² = 0`
  (`excluded_successive`, `next_after_excluded`, `BOO_sq`), so `(1 - B_OO)⁻¹ = 1 + B_OO`
  (`one_sub_BOO_mul`).
* The traced chain `P = B_MM + B_MO (1 + B_OO) B_OM` on the retained turns (`traced`) is bistochastic
  (`traced_col_sum`, `traced_row_sum`) and its fixed vectors are constant (`traced_fixed_const`).
* For such a chain the resolvent splits as `(1 - zP)⁻¹ = (1 - z)⁻¹ Q + R(z)`, `Q = 𝟙𝟙ᵀ/M`,
  `R(z) = N(z)⁻¹(1 - Q)` with `N(1)` invertible (`resolvent_split`, `det_N_one_ne_zero`); the pole of
  a sum over `M'` retained turns is `|M'|/M` and of a product `1/M²` (`pole_sum`, `pole_product`).
* The marked turns: `1ᵀ B_T 1 = |T|` and `Tr(B_T Q) = |T|/320` (`sum_marked_turns`,
  `trace_marked_uniform`), so the residue of `Tr(B_T (1 - zB)⁻¹)` is `|T|/320` (`trace_marked_resolvent`);
  on the traced chain `1ᵀ P Δ_T 1 = |T|` (`traced_sum_marked`).
-/

namespace ClosedDescription.EndpointWeights

open Matrix Finset Problem.Graph ClosedDescription.RestEnergy

/-! ## The recorded arrivals -/

/-- The recorded arrivals, as a predicate. -/
def IsRecorded (h : Fin 5) (x : Flag) : Prop := x.1.1 = ∅ ∨ (x.1.1 = g h ∧ x.2 = h)

instance (h : Fin 5) : DecidablePred (IsRecorded h) := fun x =>
  inferInstanceAs (Decidable (x.1.1 = ∅ ∨ (x.1.1 = g h ∧ x.2 = h)))

theorem mem_sourceArrivals (h : Fin 5) (x : Flag) : x ∈ sourceArrivals h ↔ IsRecorded h x := by
  simp [sourceArrivals, IsRecorded]

/-- The five arrivals at the origin. -/
def arrivalsAtOrigin : Finset Flag := univ.filter fun x => x.1 = vEmpty

/-- The two orientations of the recorded edge `{o, h̄}`: arriving at `o` along `h`, and at `h̄`
along `h`. -/
def edgeArrivals (h : Fin 5) : Finset Flag :=
  univ.filter fun x => x.2 = h ∧ (x.1 = vEmpty ∨ x.1.1 = g h)

/-- **The recorded arrivals are the five arrivals at `o` together with the two orientations of the
recorded edge.** -/
theorem sourceArrivals_eq_union : ∀ h : Fin 5,
    sourceArrivals h = arrivalsAtOrigin ∪ edgeArrivals h := by
  decide +kernel

/-- **The two orientations and the five arrivals meet at `(o, h)`.** -/
theorem arrivals_inter_edge : ∀ h : Fin 5, arrivalsAtOrigin ∩ edgeArrivals h = {(vEmpty, h)} := by
  decide +kernel

/-! ## Successive excluded arcs -/

theorem excluded_successive' : ∀ (h : Fin 5) (x : Flag) (s : Fin 5), IsRecorded h x →
    s ≠ x.2 → IsRecorded h (step x.1 s, s) → x.1 = vEmpty ∧ x.2 ≠ h ∧ s = h := by
  decide +kernel

/-- **The only successive excluded arcs are `(o, t), (h̄, h)` with `t ≠ h`.** -/
theorem excluded_successive (h : Fin 5) (x : Flag) (s : Fin 5) (hx : x ∈ sourceArrivals h)
    (hs : s ≠ x.2) (hy : (step x.1 s, s) ∈ sourceArrivals h) :
    x.1 = vEmpty ∧ x.2 ≠ h ∧ s = h := by
  rw [mem_sourceArrivals] at hx hy
  exact excluded_successive' h x s hx hs hy

theorem next_after_excluded' : ∀ (h : Fin 5) (x : Flag) (s : Fin 5), x.1.1 = g h → x.2 = h →
    s ≠ h → (step x.1 s).1 = {h, s} ∧ ¬ IsRecorded h (step x.1 s, s) := by
  decide +kernel

/-- **The next step `s ≠ h` from `h̄` reaches `({h, s}, s)`**, outside the recorded arrivals. -/
theorem next_after_excluded (h : Fin 5) (x : Flag) (s : Fin 5) (hx1 : x.1.1 = g h) (hx2 : x.2 = h)
    (hs : s ≠ h) : (step x.1 s).1 = {h, s} ∧ (step x.1 s, s) ∉ sourceArrivals h := by
  rw [mem_sourceArrivals]
  exact next_after_excluded' h x s hx1 hx2 hs

theorem leaves_excluded' : ∀ (h : Fin 5) (x : Flag) (s s' : Fin 5), IsRecorded h x →
    s ≠ x.2 → IsRecorded h (step x.1 s, s) → s' ≠ s →
      ¬ IsRecorded h (step (step x.1 s) s', s') := by
  decide +kernel

/-! ## The traced chain -/

variable (h : Fin 5)

/-- `1` on the turns that start in a recorded arrival, `0` on the retained ones. -/
def inO (τ : Turn) : ℚ := if τ.1.1 ∈ sourceArrivals h then 1 else 0

/-- The projection on the turns that start in `O`. -/
def DO : Matrix Turn Turn ℚ := Matrix.diagonal (inO h)

/-- The projection on the retained turns. -/
def DM : Matrix Turn Turn ℚ := 1 - DO h

theorem DO_mul_DO : DO h * DO h = DO h := by
  rw [DO, Matrix.diagonal_mul_diagonal]
  congr 1
  funext τ
  unfold inO
  split_ifs <;> simp

theorem DM_mul_DO : DM h * DO h = 0 := by
  rw [DM, Matrix.sub_mul, Matrix.one_mul, DO_mul_DO, sub_self]

theorem DO_mul_DM : DO h * DM h = 0 := by
  rw [DM, Matrix.mul_sub, Matrix.mul_one, DO_mul_DO, sub_self]

theorem BOO_point (β γ α : Turn) :
    inO h β * turnWalk β γ * inO h γ * turnWalk γ α * inO h α = 0 := by
  unfold inO
  simp only [turnWalk, Matrix.of_apply]
  by_cases hα : α.1.1 ∈ sourceArrivals h
  · by_cases hγα : γ.1.1 = α.target
    · by_cases hγ : γ.1.1 ∈ sourceArrivals h
      · by_cases hβγ : β.1.1 = γ.target
        · have hβ : β.1.1 ∉ sourceArrivals h := by
            have hx : IsRecorded h (step α.1.1.1 α.1.2, α.1.2) := by
              rw [← mem_sourceArrivals]
              have e1 : α.target = (step α.1.1.1 α.1.2, α.1.2) := rfl
              rw [← e1, ← hγα]
              exact hγ
            have hs' : γ.1.2 ≠ α.1.2 := by
              have h2 := γ.2
              rw [hγα] at h2
              exact h2
            have hnot := leaves_excluded' h α.1.1 α.1.2 γ.1.2 ((mem_sourceArrivals h _).1 hα) α.2
              hx hs'
            rw [hβγ, mem_sourceArrivals]
            show ¬ IsRecorded h (step γ.1.1.1 γ.1.2, γ.1.2)
            rw [hγα]
            exact hnot
          simp [hβ]
        · simp [hβγ]
      · simp [hγ]
    · simp [hγα]
  · simp [hα]

/-- **`B_OO² = 0`**: two successive turns that both start in `O` lead out of `O`. -/
theorem BOO_sq : DO h * turnWalk * DO h * turnWalk * DO h = 0 := by
  ext β α
  rw [DO, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact BOO_point h β γ α

/-- **`(1 - B_OO)(1 + B_OO) = 1`**: the sum over repeated excluded turns stops after one. -/
theorem one_sub_BOO_mul :
    (1 - DO h * turnWalk * DO h) * (1 + DO h * turnWalk * DO h) = 1 := by
  have h2 : DO h * turnWalk * DO h * (DO h * turnWalk * DO h) = 0 := by
    calc DO h * turnWalk * DO h * (DO h * turnWalk * DO h)
        = DO h * turnWalk * (DO h * DO h) * turnWalk * DO h := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [DO_mul_DO, BOO_sq]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, h2, add_zero]
  abel

/-- The walk through the excluded turns: `B + B D_O B + B D_O B D_O B`. -/
def Xmat : Matrix Turn Turn ℚ :=
  turnWalk + turnWalk * DO h * turnWalk + turnWalk * DO h * turnWalk * DO h * turnWalk

/-- **The traced chain** `P = B_MM + B_MO (1 + B_OO) B_OM`, on the `320` turns, zero outside the
retained ones. -/
def tracedFull : Matrix Turn Turn ℚ := DM h * Xmat h * DM h

/-- The all-ones matrix. -/
def onesT : Matrix Turn Turn ℚ := Matrix.of fun _ _ => 1

theorem onesT_mul_B : onesT * turnWalk = onesT := by
  ext β α
  simp only [onesT, Matrix.mul_apply, Matrix.of_apply, one_mul]
  exact turnWalk_col_sum α

theorem B_mul_onesT : turnWalk * onesT = onesT := by
  ext β α
  simp only [onesT, Matrix.mul_apply, Matrix.of_apply, mul_one]
  exact turnWalk_row_sum β

theorem tail_zero_left : onesT * DO h * (turnWalk * DO h * turnWalk * DO h * turnWalk) = 0 := by
  calc onesT * DO h * (turnWalk * DO h * turnWalk * DO h * turnWalk)
      = onesT * (DO h * turnWalk * DO h * turnWalk * DO h) * turnWalk := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [BOO_sq, Matrix.mul_zero, Matrix.zero_mul]

theorem tail_zero_right : turnWalk * DO h * turnWalk * DO h * turnWalk * DO h * onesT = 0 := by
  calc turnWalk * DO h * turnWalk * DO h * turnWalk * DO h * onesT
      = turnWalk * (DO h * turnWalk * DO h * turnWalk * DO h) * onesT := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [BOO_sq, Matrix.mul_zero, Matrix.zero_mul]

theorem onesT_DM_X : onesT * DM h * Xmat h = onesT := by
  have e1 : onesT * Xmat h = onesT + onesT * DO h * turnWalk +
      onesT * DO h * turnWalk * DO h * turnWalk := by
    simp only [Xmat, Matrix.mul_add, ← Matrix.mul_assoc, onesT_mul_B]
  have e2 : onesT * DO h * Xmat h = onesT * DO h * turnWalk +
      onesT * DO h * turnWalk * DO h * turnWalk := by
    simp only [Xmat, Matrix.mul_add]
    rw [tail_zero_left, add_zero]
    simp only [← Matrix.mul_assoc]
  rw [DM, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, e1, e2]
  abel

theorem X_DM_onesT : Xmat h * DM h * onesT = onesT := by
  have e1 : Xmat h * onesT = onesT + turnWalk * DO h * onesT +
      turnWalk * DO h * turnWalk * DO h * onesT := by
    simp only [Xmat, Matrix.add_mul, Matrix.mul_assoc, B_mul_onesT]
  have e2 : Xmat h * DO h * onesT = turnWalk * DO h * onesT +
      turnWalk * DO h * turnWalk * DO h * onesT := by
    simp only [Xmat, Matrix.add_mul]
    rw [tail_zero_right, add_zero]
  rw [DM, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, e1, e2]
  abel

/-- **`1ᵀ P = 1ᵀ` on the retained turns**, in the form `𝟙 P = 𝟙 D_M`. -/
theorem onesT_mul_traced : onesT * tracedFull h = onesT * DM h := by
  rw [tracedFull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, onesT_DM_X]

/-- **`P 1 = 1` on the retained turns**, in the form `P 𝟙 = D_M 𝟙`. -/
theorem traced_mul_onesT : tracedFull h * onesT = DM h * onesT := by
  rw [tracedFull, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Xmat h), X_DM_onesT]

theorem DM_apply (β α : Turn) : DM h β α = if β = α then (if β.1.1 ∈ sourceArrivals h then 0 else 1)
    else 0 := by
  simp only [DM, DO, inO, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem tracedFull_row_zero (β α : Turn) (hβ : β.1.1 ∈ sourceArrivals h) : tracedFull h β α = 0 := by
  rw [tracedFull, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [DM_apply]
  by_cases e : β = γ
  · subst e; simp [hβ]
  · simp [e]

theorem tracedFull_col_zero (β α : Turn) (hα : α.1.1 ∈ sourceArrivals h) :
    tracedFull h β α = 0 := by
  rw [tracedFull, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [DM_apply]
  by_cases e : γ = α
  · subst e; simp [hα]
  · simp [e]

/-- The retained turns. -/
abbrev Retained : Type := {τ : Turn // τ.1.1 ∉ sourceArrivals h}

/-- There are `M = 296` retained turns. -/
theorem card_retained : Fintype.card (Retained h) = 296 := by
  revert h
  decide +kernel

/-- **The traced chain on the retained turns.** -/
def traced : Matrix (Retained h) (Retained h) ℚ := fun β α => tracedFull h β.1 α.1

theorem sum_retained (f : Turn → ℚ) (hf : ∀ τ, τ.1.1 ∈ sourceArrivals h → f τ = 0) :
    ∑ β : Retained h, f β.1 = ∑ τ, f τ := by
  rw [← Finset.sum_subtype (univ.filter fun τ : Turn => τ.1.1 ∉ sourceArrivals h)
      (fun τ => by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : τ.1.1 ∈ sourceArrivals h
  · simp [hτ, hf τ hτ]
  · simp [hτ]

/-- **`1ᵀ P = 1ᵀ`**: every column of the traced chain adds up to one. -/
theorem traced_col_sum (α : Retained h) : ∑ β, traced h β α = 1 := by
  have h1 : ∑ β : Retained h, traced h β α = ∑ β, tracedFull h β α.1 :=
    sum_retained h (fun β => tracedFull h β α.1) fun β hβ => tracedFull_row_zero h β α.1 hβ
  rw [h1]
  have h2 := congrFun (congrFun (onesT_mul_traced h) α.1) α.1
  simp only [onesT, Matrix.mul_apply, Matrix.of_apply, one_mul] at h2
  rw [h2]
  rw [Finset.sum_eq_single α.1]
  · simp [DM_apply, α.2]
  · intro b _ hb
    simp [DM_apply, hb]
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- **`P 1 = 1`**: every row of the traced chain adds up to one. -/
theorem traced_row_sum (β : Retained h) : ∑ α, traced h β α = 1 := by
  have h1 : ∑ α : Retained h, traced h β α = ∑ α, tracedFull h β.1 α :=
    sum_retained h (fun α => tracedFull h β.1 α) fun α hα => tracedFull_col_zero h β.1 α hα
  rw [h1]
  have h2 := congrFun (congrFun (traced_mul_onesT h) β.1) β.1
  simp only [onesT, Matrix.mul_apply, Matrix.of_apply, mul_one] at h2
  rw [h2]
  rw [Finset.sum_eq_single β.1]
  · simp [DM_apply, β.2]
  · intro b _ hb
    simp [DM_apply, Ne.symm hb]
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- The extension by zero of a vector on the retained turns. -/
def extend (v : Retained h → ℚ) (τ : Turn) : ℚ :=
  if hτ : τ.1.1 ∈ sourceArrivals h then 0 else v ⟨τ, hτ⟩

theorem DM_mulVec_extend (v : Retained h → ℚ) : DM h *ᵥ extend h v = extend h v := by
  funext β
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single β]
  · rw [DM_apply]
    by_cases hβ : β.1.1 ∈ sourceArrivals h
    · simp [extend, hβ]
    · simp [hβ]
  · intro b _ hb
    simp [DM_apply, Ne.symm hb]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem DO_mul_mulVec_zero (M : Matrix Turn Turn ℚ) (w : Turn → ℚ) (τ : Turn)
    (hτ : τ.1.1 ∉ sourceArrivals h) : ((DO h * M) *ᵥ w) τ = 0 := by
  simp [DO, inO, Matrix.diagonal_mul, mulVec, dotProduct, hτ]

/-- **The fixed vectors of the traced chain are constant** (its unit eigenvalue is simple, with the
uniform eigenvector): extended through the excluded turns, a fixed vector of `P` is a fixed vector of the
full chain, which is constant (`RestEnergy.turnWalk_fixed_const`). -/
theorem traced_fixed_const (v : Retained h → ℚ) (hv : traced h *ᵥ v = v) :
    ∃ c : ℚ, ∀ α, v α = c := by
  set vt := extend h v with hvt
  -- the traced chain fixes the extension
  have hfull : tracedFull h *ᵥ vt = vt := by
    funext β
    by_cases hβ : β.1.1 ∈ sourceArrivals h
    · have hz : ∀ α, tracedFull h β α = 0 := fun α => tracedFull_row_zero h β α hβ
      simp [mulVec, dotProduct, hz, hvt, extend, hβ]
    · have h1 := congrFun hv ⟨β, hβ⟩
      simp only [mulVec, dotProduct] at h1 ⊢
      have h2 : ∑ α, tracedFull h β α * vt α = ∑ α : Retained h, traced h ⟨β, hβ⟩ α * v α := by
        rw [← sum_retained h (fun α => tracedFull h β α * vt α)
          fun α hα => by simp [hvt, extend, hα]]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [hvt, extend, α.2, traced]
      rw [h2, h1]
      simp [hvt, extend, hβ]
  have hDMv := DM_mulVec_extend h v
  -- the vector through the excluded turns
  set Y : Matrix Turn Turn ℚ := 1 + DO h * turnWalk + DO h * (turnWalk * DO h * turnWalk) with hY
  have hBY : turnWalk * Y = Xmat h := by
    simp only [hY, Xmat, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
  have hsplit : Xmat h = DM h * Xmat h + DO h * Xmat h := by
    rw [DM, Matrix.sub_mul, Matrix.one_mul]
    abel
  have hDOX : DO h * Xmat h = DO h * turnWalk + DO h * (turnWalk * DO h * turnWalk) := by
    have h0 : DO h * (turnWalk * DO h * turnWalk * DO h * turnWalk) = 0 := by
      calc DO h * (turnWalk * DO h * turnWalk * DO h * turnWalk)
          = (DO h * turnWalk * DO h * turnWalk * DO h) * turnWalk := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [BOO_sq, Matrix.zero_mul]
    rw [Xmat, Matrix.mul_add, Matrix.mul_add, h0, add_zero]
  have hDMX : (DM h * Xmat h) *ᵥ vt = vt := by
    calc (DM h * Xmat h) *ᵥ vt = (DM h * Xmat h) *ᵥ (DM h *ᵥ vt) := by rw [hDMv]
      _ = tracedFull h *ᵥ vt := by rw [Matrix.mulVec_mulVec]; rfl
      _ = vt := hfull
  have hXv : Xmat h *ᵥ vt = Y *ᵥ vt := by
    rw [hsplit, Matrix.add_mulVec, hDMX, hDOX, hY, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec]
    abel
  have hw : turnWalk *ᵥ (Y *ᵥ vt) = Y *ᵥ vt := by
    rw [Matrix.mulVec_mulVec, hBY, hXv]
  obtain ⟨c, hc⟩ := turnWalk_fixed_const (Y *ᵥ vt) hw
  refine ⟨c, fun α => ?_⟩
  have h1 := hc α.1
  have hY1 : (Y *ᵥ vt) α.1 = vt α.1 := by
    rw [hY, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.add_apply,
      DO_mul_mulVec_zero h _ _ _ α.2, DO_mul_mulVec_zero h _ _ _ α.2]
    ring
  rw [hY1] at h1
  simpa [hvt, extend, α.2] using h1

/-! ## The resolvent of a bistochastic chain with a simple unit eigenvalue -/

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [CharZero K]

/-- The all-ones matrix. -/
def onesM : Matrix ι ι K := Matrix.of fun _ _ => 1

/-- `Q = 𝟙𝟙ᵀ/M`. -/
def Qproj : Matrix ι ι K := ((Fintype.card ι : K)⁻¹) • onesM

/-- `N(z) = 1 - z(P - Q)`. -/
def Nmat (P : Matrix ι ι K) (z : K) : Matrix ι ι K := 1 - z • (P - Qproj)

theorem onesM_mul_onesM : (onesM : Matrix ι ι K) * onesM = (Fintype.card ι : K) • onesM := by
  ext i j
  simp [onesM, Matrix.mul_apply]

variable [Nonempty ι]

theorem card_ne_zero' : (Fintype.card ι : K) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem Q_mul_Q : (Qproj : Matrix ι ι K) * Qproj = Qproj := by
  rw [Qproj, Matrix.smul_mul, Matrix.mul_smul, onesM_mul_onesM, smul_smul, smul_smul]
  congr 1
  field_simp [card_ne_zero' (ι := ι) (K := K)]

variable (P : Matrix ι ι K)

theorem P_mul_Q (hrow : P * onesM = onesM) : P * Qproj = Qproj := by
  rw [Qproj, Matrix.mul_smul, hrow]

theorem Q_mul_P (hcol : onesM * P = onesM) : Qproj * P = Qproj := by
  rw [Qproj, Matrix.smul_mul, hcol]

/-- **`N(1) = 1 - P + Q` is invertible** when the fixed vectors of `P` are constant. -/
theorem det_N_one_ne_zero (hcol : onesM * P = onesM)
    (hfix : ∀ v : ι → K, P *ᵥ v = v → ∃ c, ∀ i, v i = c) : (Nmat P 1).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  set one : ι → K := fun _ => 1 with hone
  have hoP : one ᵥ* P = one := by
    funext j
    have := congrFun (congrFun hcol (Classical.arbitrary ι)) j
    simpa [onesM, Matrix.mul_apply, vecMul, dotProduct, hone] using this
  have hQv : Qproj *ᵥ v = fun _ => (Fintype.card ι : K)⁻¹ * (one ⬝ᵥ v) := by
    funext i
    simp [Qproj, onesM, mulVec, dotProduct, Finset.mul_sum, hone]
  have hconst : ∀ c : K, one ⬝ᵥ (fun _ => c) = (Fintype.card ι : K) * c := fun c => by
    simp [dotProduct, hone, Finset.sum_const, Finset.card_univ]
  -- the sum of `N(1) v`
  have hsum : one ⬝ᵥ (Nmat P 1 *ᵥ v) = one ⬝ᵥ v := by
    have hN1 : Nmat P 1 *ᵥ v = v - P *ᵥ v + Qproj *ᵥ v := by
      rw [Nmat, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec]
      abel
    have hPv' : one ⬝ᵥ (P *ᵥ v) = one ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, hoP]
    have hQv' : one ⬝ᵥ (Qproj *ᵥ v) = one ⬝ᵥ v := by
      rw [hQv, hconst, ← mul_assoc, mul_inv_cancel₀ (card_ne_zero' (ι := ι) (K := K)), one_mul]
    rw [hN1, dotProduct_add, dotProduct_sub, hPv', hQv']
    ring
  rw [hv, dotProduct_zero] at hsum
  have hQ0 : Qproj *ᵥ v = 0 := by
    rw [hQv, ← hsum]
    funext i
    simp
  have hPv : P *ᵥ v = v := by
    have h1 : Nmat P 1 *ᵥ v = v - P *ᵥ v + Qproj *ᵥ v := by
      rw [Nmat, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec]
      abel
    rw [hv, hQ0, add_zero] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  obtain ⟨c, hc⟩ := hfix v hPv
  have hc0 : (Fintype.card ι : K) * c = 0 := by
    rw [← hconst c, hsum]
    congr 1
    funext i
    exact (hc i).symm
  have hc' : c = 0 := (mul_eq_zero.1 hc0).resolve_left (card_ne_zero' (ι := ι) (K := K))
  exact hv0 (funext fun i => by rw [hc i, hc']; rfl)

/-- **The split of the resolvent**: `(1 - zP)⁻¹ = (1 - z)⁻¹ Q + N(z)⁻¹ (1 - Q)`. -/
theorem resolvent_split (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K)
    (hz : z ≠ 1) (hN : IsUnit (Nmat P z).det) :
    (1 - z • P)⁻¹ = (1 - z)⁻¹ • Qproj + (Nmat P z)⁻¹ * (1 - Qproj) := by
  apply Matrix.inv_eq_right_inv
  have hPQ := P_mul_Q P hrow
  have hQP := Q_mul_P P hcol
  have hQQ : (Qproj : Matrix ι ι K) * Qproj = Qproj := Q_mul_Q
  have h1z : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hA : (1 - z • P) * ((1 - z)⁻¹ • Qproj) = Qproj := by
    have e : (Qproj : Matrix ι ι K) - z • Qproj = (1 - z) • (Qproj : Matrix ι ι K) := by
      rw [sub_smul, one_smul]
    rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hPQ, e, smul_smul,
      inv_mul_cancel₀ h1z, one_smul]
  have hcomm : Nmat P z * (1 - Qproj) = (1 - Qproj) * Nmat P z := by
    simp only [Nmat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hPQ, hQP, hQQ, sub_self, smul_zero, sub_zero]
    try abel
  have hcomm' : (Nmat P z)⁻¹ * (1 - Qproj) = (1 - Qproj) * (Nmat P z)⁻¹ := by
    calc (Nmat P z)⁻¹ * (1 - Qproj)
        = (Nmat P z)⁻¹ * ((1 - Qproj) * Nmat P z) * (Nmat P z)⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hN, Matrix.mul_one]
      _ = (Nmat P z)⁻¹ * (Nmat P z * (1 - Qproj)) * (Nmat P z)⁻¹ := by rw [hcomm]
      _ = (1 - Qproj) * (Nmat P z)⁻¹ := by
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hN, Matrix.one_mul]
  have hB : (1 - z • P) * (1 - Qproj) = Nmat P z * (1 - Qproj) := by
    simp only [Nmat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, hPQ, hQQ, sub_self, smul_zero, sub_zero, smul_sub]
    try abel
  rw [Matrix.mul_add, hA, hcomm', ← Matrix.mul_assoc, hB, hcomm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hN, Matrix.mul_one]
  abel

/-- The regular part `R(z) = N(z)⁻¹(1 - Q)`. -/
noncomputable def Rreg (z : K) : Matrix ι ι K := (Nmat P z)⁻¹ * (1 - Qproj)

theorem Qproj_apply (i j : ι) : (Qproj : Matrix ι ι K) i j = (Fintype.card ι : K)⁻¹ := by
  simp [Qproj, onesM]

/-- **The pole of a sum over `M'` retained turns**: `Σ_{α∈M'} (G - 1)_αα = (|M'|/M)/(1 - z) + O(1)`,
with the remainder `Σ_{α∈M'} (R(z) - 1)_αα` regular at `z = 1`. -/
theorem pole_sum (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K) (hz : z ≠ 1)
    (hN : IsUnit (Nmat P z).det) (S : Finset ι) :
    ∑ α ∈ S, ((1 - z • P)⁻¹ - 1) α α =
      (S.card / (Fintype.card ι : K)) * (1 - z)⁻¹ + ∑ α ∈ S, (Rreg P z - 1) α α := by
  have e : ∀ α, (((1 - z)⁻¹ • Qproj + (Nmat P z)⁻¹ * (1 - Qproj)) - 1 : Matrix ι ι K) α α =
      (1 - z)⁻¹ * (Fintype.card ι : K)⁻¹ + ((Nmat P z)⁻¹ * (1 - Qproj) - 1 : Matrix ι ι K) α α := by
    intro α
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Qproj_apply, smul_eq_mul]
    ring
  simp only [Rreg]
  rw [resolvent_split P hrow hcol z hz hN, Finset.sum_congr rfl fun α _ => e α,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The pole of a product**: `G_αβ G_βα = (1/M²)/(1 - z)² + O(1/(1 - z))`, the remainder given by
the regular part. -/
theorem pole_product (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K) (hz : z ≠ 1)
    (hN : IsUnit (Nmat P z).det) (α β : ι) :
    (1 - z • P)⁻¹ α β * (1 - z • P)⁻¹ β α =
      (1 / (Fintype.card ι : K) ^ 2) * ((1 - z)⁻¹) ^ 2 +
        ((Rreg P z α β + Rreg P z β α) / (Fintype.card ι : K)) * (1 - z)⁻¹ +
          Rreg P z α β * Rreg P z β α := by
  rw [resolvent_split P hrow hcol z hz hN]
  simp only [Matrix.add_apply, Matrix.smul_apply, Qproj_apply, smul_eq_mul, Rreg]
  have := card_ne_zero' (ι := ι) (K := K)
  field_simp
  ring

end Resolvent

end ClosedDescription.EndpointWeights
