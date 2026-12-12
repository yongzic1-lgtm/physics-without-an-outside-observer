import Mathlib
import ClosedDescription.Laws.Transport.Table
import ClosedDescription.Return.RestEnergy

/-!
# The field of a source with the transport, its currents, and the two variations of the turn sum

The neighbouring matrix `φ_{S'}` is transported into the frame at `S` before the source equation is
applied: `(L_U φ)_S = 5 φ_S - Σ_t Ad_{U_{SS'}} φ_{S'}`, `S' = S △ t̄` (`laplacianU`; at the identity transport
of dimension one it is the library's `RestEnergy.laplacian`, `laplacianU_one`). Both sides of `(L_U - s) φ = b`
change by conjugation at `S` under a change of frame (`laplacianU_change`).

The step current `J_{SS'} = [Ad_{U_{SS'}} φ_{S'}, φ_S]` (`current`) is reversed by the transport
(`current_reverse`: `J_{SS'} = -Ad_{U_{SS'}} J_{S'S}`), its five steps add up to `[φ_S, b_S]` for every
solution (`sum_current`), so it is conserved where there is no source (`sum_current_of_source_zero`), and it
vanishes for a scalar transport (`current_scalar`). With `⟨X, Y⟩ = -Re Tr(XY)`:
`⟨φ_S, [X, T φ_{S'}]⟩ = ⟨X, J_{SS'}⟩` (`pairing_current`), and the first-order change of `L_U` when one line
is turned by `e^{λX}` (`variation`), paired with the solution, is the current: `-½⟨φ, δL φ⟩ = ⟨X, J_{SS'}⟩`
(`variation_current`).

For the turn sum: with `G = (ζ - A)⁻¹`, the variation of the propagator and the variation of the recorded ends
are `Tr[(ζ² - A²) G δA G] = 2ζ Tr(G δA) - Tr δA` and `-Tr[(A δA + δA A) G] = -2ζ Tr(G δA) + 2 Tr δA`
(`cut_prop`, `cut_end`); a change of the transport changes the table by a matrix of trace zero
(`trace_table`), so the two variations cancel (`cut_sum`).
-/

namespace ClosedDescription.Transport

open Problem.Graph Matrix Finset

variable {n : ℕ}

/-- `Ad_V φ = V φ V⁻¹`. -/
noncomputable def Ad (V φ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := V * φ * V⁻¹

/-- `⟨X, Y⟩ = -Re Tr(X Y)`. -/
noncomputable def pairing (X Y : Matrix (Fin n) (Fin n) ℂ) : ℝ := -((X * Y).trace).re

namespace Transport

/-- The neighbouring matrix transported into the frame at `S`: `Ad_{U_{SS'}} φ_{S'}`, `S' = S △ t̄`, with
`U_{SS'} = U (S △ t̄) t` the transport from `S'` back to `S`. -/
noncomputable def transported (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx)
    (t : Fin 5) : Matrix (Fin n) (Fin n) ℂ :=
  Ad (T.U (step S t) t) (φ (step S t))

theorem transported_eq (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx) (t : Fin 5) :
    T.transported φ S t = T.U (step S t) t * φ (step S t) * T.U S t := by
  unfold transported Ad
  rw [T.inv_eq, step_step]

/-- **The transported source operator**: `(L_U φ)_S = 5 φ_S - Σ_t Ad_{U_{SS'}} φ_{S'}`. -/
noncomputable def laplacianU (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx) :
    Matrix (Fin n) (Fin n) ℂ :=
  (5 : ℂ) • φ S - ∑ t, T.transported φ S t

/-- **The step current** `J_{SS'} = [Ad_{U_{SS'}} φ_{S'}, φ_S]`. -/
noncomputable def current (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx)
    (t : Fin 5) : Matrix (Fin n) (Fin n) ℂ :=
  T.transported φ S t * φ S - φ S * T.transported φ S t

/-- **Reversal conjugates the commutator and exchanges its arguments**: `J_{SS'} = -Ad_{U_{SS'}} J_{S'S}`. -/
theorem current_reverse (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx)
    (t : Fin 5) : T.current φ S t = -Ad (T.U (step S t) t) (T.current φ (step S t) t) := by
  have hVW : T.U (step S t) t * T.U S t = 1 := T.back S t
  have h1 : ∀ Y : Matrix (Fin n) (Fin n) ℂ, T.U (step S t) t * (T.U S t * Y) = Y := by
    intro Y
    rw [← mul_assoc, hVW, one_mul]
  unfold current Ad
  rw [transported_eq, transported_eq, T.inv_eq, step_step]
  simp only [mul_sub, sub_mul, mul_assoc, h1, hVW, mul_one, neg_sub]

/-- **The divergence of the current**: for every solution of `(L_U - s) φ = b`,
`Σ_t J_{S, S △ t̄} = [φ_S, b_S]`. -/
theorem sum_current (T : Transport n) (φ b : Vtx → Matrix (Fin n) (Fin n) ℂ) (s : ℂ)
    (h : ∀ S, T.laplacianU φ S - s • φ S = b S) (S : Vtx) :
    ∑ t, T.current φ S t = φ S * b S - b S * φ S := by
  have hs : ∑ t, T.transported φ S t = (5 - s) • φ S - b S := by
    rw [← h S, laplacianU, sub_smul]
    abel
  simp only [current, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  abel

/-- **The current is conserved where there is no source.** -/
theorem sum_current_of_source_zero (T : Transport n) (φ b : Vtx → Matrix (Fin n) (Fin n) ℂ)
    (s : ℂ) (h : ∀ S, T.laplacianU φ S - s • φ S = b S) (S : Vtx) (hb : b S = 0) :
    ∑ t, T.current φ S t = 0 := by
  rw [sum_current T φ b s h S, hb, mul_zero, zero_mul, sub_zero]

/-- For a scalar transport (dimension one) the current vanishes. -/
theorem current_scalar (T : Transport 1) (φ : Vtx → Matrix (Fin 1) (Fin 1) ℂ) (S : Vtx)
    (t : Fin 5) : T.current φ S t = 0 := by
  unfold current
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem transported_change (T : Transport n) (F : FrameChange n)
    (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx) (t : Fin 5) :
    (T.change F).transported (fun S => F.g S * φ S * F.ginv S) S t =
      F.g S * T.transported φ S t * F.ginv S := by
  have h1 : ∀ Y : Matrix (Fin n) (Fin n) ℂ, F.ginv (step S t) * (F.g (step S t) * Y) = Y := by
    intro Y
    rw [← mul_assoc, F.ginv_mul, one_mul]
  rw [transported_eq, transported_eq]
  simp only [change, step_step, mul_assoc, h1]

/-- **Both sides of the transported source equation change by conjugation at `S`** under a change of frame. -/
theorem laplacianU_change (T : Transport n) (F : FrameChange n)
    (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx) :
    (T.change F).laplacianU (fun S => F.g S * φ S * F.ginv S) S =
      F.g S * T.laplacianU φ S * F.ginv S := by
  simp only [laplacianU, transported_change, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The five neighbours of `S` are the `S △ t̄`, one for each line. -/
theorem image_step : ∀ S : Vtx, (univ : Finset (Fin 5)).image (step S) = univ.filter (G.Adj S) := by
  decide +kernel

theorem sum_adj (S : Vtx) (f : Vtx → ℚ) :
    ∑ S', G.adjMatrix ℚ S S' * f S' = ∑ t, f (step S t) := by
  have hinj : Set.InjOn (step S) (univ : Finset (Fin 5)) := fun a _ b _ h => step_inj h
  rw [← Finset.sum_image (f := f) hinj, image_step, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- **At the identity transport of dimension one, `L_U` is the library's `L = 5 - A`.** -/
theorem laplacianU_one (φ : Vtx → ℚ) (S : Vtx) :
    (Transport.one 1).laplacianU (fun S => ((φ S : ℚ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) S =
      (((RestEnergy.laplacian.mulVec φ) S : ℚ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h : (RestEnergy.laplacian.mulVec φ) S = 5 * φ S - ∑ t, φ (step S t) := by
    rw [← sum_adj S φ]
    simp only [RestEnergy.laplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [h]
  simp only [laplacianU, transported_eq, Transport.one, one_mul, mul_one]
  push_cast
  rw [sub_smul, smul_smul, Finset.sum_smul]

/-! ## The variation of one line -/

/-- `⟨φ_S, [X, T φ_{S'}]⟩ = ⟨X, J_{SS'}⟩`, with `J_{SS'} = [T φ_{S'}, φ_S]`. -/
theorem pairing_current (φS Y X : Matrix (Fin n) (Fin n) ℂ) :
    pairing φS (X * Y - Y * X) = pairing X (Y * φS - φS * Y) := by
  unfold pairing
  have e1 : (φS * (X * Y)).trace = (X * (Y * φS)).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  have e2 : (φS * (Y * X)).trace = (X * (φS * Y)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
  rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, e1, e2]

/-- The first-order change of `L_U φ` when the transport along the line `t` back into `S` is turned by
`e^{λX}` and its reverse by `e^{-λX}`: `-[X, Ad_{U_{SS'}} φ_{S'}]` at `S`, `Ad_{U_{S'S}} [X, φ_S]` at `S'`. -/
noncomputable def variation (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx)
    (t : Fin 5) (X : Matrix (Fin n) (Fin n) ℂ) (V : Vtx) : Matrix (Fin n) (Fin n) ℂ :=
  if V = S then -(X * T.transported φ S t - T.transported φ S t * X)
  else if V = step S t then T.U S t * (X * φ S - φ S * X) * T.U (step S t) t
  else 0

theorem step_ne_self (S : Vtx) (t : Fin 5) : step S t ≠ S :=
  (G.ne_of_adj (adj_step S t)).symm

theorem pairing_neg (A B : Matrix (Fin n) (Fin n) ℂ) : pairing A (-B) = -pairing A B := by
  unfold pairing
  rw [mul_neg, Matrix.trace_neg, Complex.neg_re]

/-- Moving a conjugation from one side of the pairing to the other. -/
theorem pairing_conj (A B W V : Matrix (Fin n) (Fin n) ℂ) :
    pairing A (W * B * V) = pairing (V * A * W) B := by
  unfold pairing
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]

/-- **The first-order change of the response is the current**: `-½ ⟨φ, δL φ⟩ = ⟨X, J_{SS'}⟩`. -/
theorem variation_current (T : Transport n) (φ : Vtx → Matrix (Fin n) (Fin n) ℂ) (S : Vtx)
    (t : Fin 5) (X : Matrix (Fin n) (Fin n) ℂ) :
    -(1 / 2 : ℝ) * ∑ V, pairing (φ V) (T.variation φ S t X V) = pairing X (T.current φ S t) := by
  have hne : S ≠ step S t := (step_ne_self S t).symm
  rw [Fintype.sum_eq_add S (step S t) hne]
  · have e1 : T.variation φ S t X S = -(X * T.transported φ S t - T.transported φ S t * X) := by
      simp only [variation, eq_self_iff_true, if_true]
    have e2 : T.variation φ S t X (step S t) =
        T.U S t * (X * φ S - φ S * X) * T.U (step S t) t := by
      simp only [variation, if_neg (step_ne_self S t), eq_self_iff_true, if_true]
    have hJ : φ S * T.transported φ S t - T.transported φ S t * φ S =
        -(T.transported φ S t * φ S - φ S * T.transported φ S t) := by
      rw [neg_sub]
    rw [e1, e2, pairing_neg, pairing_current (φ S) (T.transported φ S t) X, pairing_conj,
      ← transported_eq, pairing_current (T.transported φ S t) (φ S) X, hJ, pairing_neg]
    unfold current
    ring
  · intro V hV
    simp only [variation, if_neg hV.1, if_neg hV.2]
    unfold pairing
    simp

/-! ## The two variations of the turn sum -/

/-- The table of every transport has no diagonal block: its trace is zero. -/
theorem trace_table (T : Transport n) : T.table.trace = 0 := by
  rw [table, trace_flat]
  apply Finset.sum_eq_zero
  intro S _
  simp only [blocks, Matrix.of_apply]
  rw [Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [if_neg (fun h => step_ne_self S t h.symm), Matrix.trace_zero]

/-- **The variation of the propagator**: with `G (ζ - A) = (ζ - A) G = 1`,
`Tr[(ζ² - A²) G δA G] = 2ζ Tr(G δA) - Tr δA`. -/
theorem cut_prop {m : Type*} [Fintype m] [DecidableEq m] (A G δA : Matrix m m ℂ) (ζ : ℂ)
    (hG : G * (ζ • 1 - A) = 1) (hG' : (ζ • 1 - A) * G = 1) :
    ((ζ ^ 2 • (1 : Matrix m m ℂ) - A * A) * G * δA * G).trace =
      2 * ζ * (G * δA).trace - δA.trace := by
  have h1 : (ζ ^ 2 • (1 : Matrix m m ℂ) - A * A) * G = ζ • 1 + A := by
    have e : ζ ^ 2 • (1 : Matrix m m ℂ) - A * A = (ζ • 1 + A) * (ζ • 1 - A) := by
      simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
      module
    rw [e, mul_assoc, hG', mul_one]
  have h2 : G * A = ζ • G - 1 := by
    rw [mul_sub, Matrix.mul_smul, mul_one] at hG
    rw [← hG]
    abel
  rw [h1, mul_assoc, Matrix.trace_mul_comm, mul_add, Matrix.mul_smul, mul_one, Matrix.trace_add,
    Matrix.trace_smul, mul_assoc, h2, mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_mul_comm δA G, smul_eq_mul]
  ring

/-- **The variation of the recorded ends**: `-Tr[(A δA + δA A) G] = -2ζ Tr(G δA) + 2 Tr δA`. -/
theorem cut_end {m : Type*} [Fintype m] [DecidableEq m] (A G δA : Matrix m m ℂ) (ζ : ℂ)
    (hG : G * (ζ • 1 - A) = 1) (hG' : (ζ • 1 - A) * G = 1) :
    -((A * δA + δA * A) * G).trace = -2 * ζ * (G * δA).trace + 2 * δA.trace := by
  have h2 : G * A = ζ • G - 1 := by
    rw [mul_sub, Matrix.mul_smul, mul_one] at hG
    rw [← hG]
    abel
  have h3 : A * G = ζ • G - 1 := by
    rw [sub_mul, Matrix.smul_mul, one_mul] at hG'
    rw [← hG']
    abel
  have e : (A * δA * G).trace = (δA * (G * A)).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  rw [add_mul, Matrix.trace_add, e, mul_assoc, h2, h3, mul_sub, Matrix.mul_smul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_mul_comm δA G, smul_eq_mul]
  ring

/-- **The two variations cancel** under a change of the transport, which changes the table by a matrix of
trace zero. -/
theorem cut_sum (T T' : Transport n) (G : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) (ζ : ℂ)
    (hG : G * (ζ • 1 - T.table) = 1) (hG' : (ζ • 1 - T.table) * G = 1) :
    ((ζ ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - T.table * T.table) * G *
        (T'.table - T.table) * G).trace -
      ((T.table * (T'.table - T.table) + (T'.table - T.table) * T.table) * G).trace = 0 := by
  have hp := cut_prop T.table G (T'.table - T.table) ζ hG hG'
  have he := cut_end T.table G (T'.table - T.table) ζ hG hG'
  have h0 : (T'.table - T.table).trace = 0 := by
    rw [Matrix.trace_sub, trace_table, trace_table, sub_zero]
  rw [h0] at hp he
  linear_combination hp + he

end Transport

end ClosedDescription.Transport
