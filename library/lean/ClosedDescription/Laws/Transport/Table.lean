import Mathlib
import ClosedDescription.Laws.Transport.Squares

/-!
# The transport along the lines, the table of the lines, and the one formula on the squares

Two systems compare their frames along every line: along the line `t` from the joint outcome `S` they carry a
matrix `U S t` of dimension `n`, and back along the same line its inverse (`Transport`); the transport
preserves probability when every `U S t` is unitary (`UnitaryTransport`).

The table of the lines with the transport is the matrix `A_U` of order `16 n` whose block in row `S △ t̄` and
column `S` is `σ(S, t) U S t` (`table`; `blocks` without the signs, `signed` puts them in). Its square is
`5 + E`: on the diagonal the five lines go and come back (`blocks_sq_self`), between joined points nothing
(`Eb_step`), and `E` joins only the opposite corners of the forty squares (`Eb_eq_zero_of_not_opposite`),
where it is the difference of the two paths, the transport of one path times `W - 1` with `W` what is
carried around the square (`E_opposite`). Hence:

* `Tr E = 0` (`trace_E`), `Tr(A E) = 0` (`trace_table_mul_E`), and
  `det(c - A) det(c + A) = det(c² - 5 - E)` (`det_paired`);
* **the one formula on the squares**: `Tr(E E) = 8 Σ_□ Tr[1 - (W + W⁻¹)/2]` (`trace_E_mul_E_squares`), for every
  transport; for a unitary transport `W⁻¹ = W†` and the term of a square is `Re Tr(1 - W) = ‖W - 1‖²/2 ≥ 0`
  (`UnitaryTransport.trace_E_mul_E`, `UnitaryTransport.trace_E_mul_E_nonneg`); **for a transport by a real
  factor the same formula has the opposite sign**, `Tr(E E) = -8 Σ_□ [(w + 1/w)/2 - 1] ≤ 0`
  (`RealTransport.trace_E_mul_E`, `RealTransport.trace_E_mul_E_nonpos`);
* a change of frame at every point (`Transport.change`) conjugates every block and what is carried around
  every square (`blocks_change`, `around_change`) and changes no determinant (`det_table_change`): only what
  is carried around closed histories responds; the amplitude `v'† U v` between transformed endpoint vectors
  is unchanged (`inner_change`).
-/

namespace ClosedDescription.Transport

open Problem.Graph Matrix Finset

variable {n : ℕ}

/-- What two systems carry along every line when they compare their frames: along the line `t` from the
joint outcome `S` to `step S t`, the matrix `U S t` of dimension `n`; back along the same line, from
`step S t` to `S`, its inverse. -/
structure Transport (n : ℕ) where
  /-- what is carried along the line `t` from `S` -/
  U : Vtx → Fin 5 → Matrix (Fin n) (Fin n) ℂ
  /-- back along the same line: the inverse -/
  back : ∀ S t, U (step S t) t * U S t = 1

/-- A transport that preserves probability: unitary on every line. -/
structure UnitaryTransport (n : ℕ) extends Transport n where
  unitary : ∀ S t, U S t ∈ Matrix.unitaryGroup (Fin n) ℂ

/-- A transport by a real factor on every line (`n = 1`): `r S t > 0`, back along the line `1 / r S t`. -/
structure RealTransport where
  r : Vtx → Fin 5 → ℝ
  pos : ∀ S t, 0 < r S t
  back : ∀ S t, r (step S t) t * r S t = 1

/-- A change of the basis of the records at every joint outcome: an invertible matrix `g S`, with its
inverse `ginv S`, at every `S`. -/
structure FrameChange (n : ℕ) where
  g : Vtx → Matrix (Fin n) (Fin n) ℂ
  ginv : Vtx → Matrix (Fin n) (Fin n) ℂ
  ginv_mul : ∀ S, ginv S * g S = 1
  mul_ginv : ∀ S, g S * ginv S = 1

namespace Transport

theorem fwd (T : Transport n) (S : Vtx) (t : Fin 5) : T.U S t * T.U (step S t) t = 1 := by
  have h := T.back (step S t) t
  rwa [step_step] at h

/-- Oppositely oriented steps carry inverse transports: `U_{S S'} = U_{S' S}⁻¹`. -/
theorem inv_eq (T : Transport n) (S : Vtx) (t : Fin 5) : (T.U S t)⁻¹ = T.U (step S t) t :=
  Matrix.inv_eq_left_inv (T.back S t)

/-- The identity transport: `U = I_n` on every line. -/
def one (n : ℕ) : Transport n := ⟨fun _ _ => 1, fun _ _ => mul_one 1⟩

/-- The transport with the real sign of each step: `σ(S, t) U S t`. -/
def signed (T : Transport n) : Transport n where
  U S t := ((sign S t : ℤ) : ℂ) • T.U S t
  back S t := by
    have h : ((sign (step S t) t : ℤ) : ℂ) * ((sign S t : ℤ) : ℂ) = 1 := by
      rw [sign_back, ← Int.cast_mul, sign_mul_self, Int.cast_one]
    rw [smul_mul_smul_comm, T.back, h, one_smul]

/-! ## The table of the lines, block by block -/

/-- The table of the lines with the transport, block by block: the block in row `S'` and column `S` is
`U S t` when `S' = step S t`, and zero when `S'` and `S` are not joined. -/
def blocks (T : Transport n) : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.of fun S' S => ∑ t, if S' = step S t then T.U S t else 0

theorem blocks_apply_in (T : Transport n) (S' S : Vtx) :
    T.blocks S' S = ∑ t, if S = step S' t then T.U S t else 0 := by
  simp only [blocks, Matrix.of_apply]
  exact Finset.sum_congr rfl fun t _ => if_congr eq_step_comm rfl rfl

/-- The table applied on the left: the five lines arriving at `S'`. -/
theorem blocks_mul_apply (T : Transport n) (N : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ))
    (S' S : Vtx) : (T.blocks * N) S' S = ∑ t, T.U (step S' t) t * N (step S' t) S := by
  rw [Matrix.mul_apply]
  simp only [blocks_apply_in, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The table applied on the right: the five lines leaving `S`. -/
theorem mul_blocks_apply (T : Transport n) (N : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ))
    (S'' S : Vtx) : (N * T.blocks) S'' S = ∑ t, N S'' (step S t) * T.U S t := by
  rw [Matrix.mul_apply]
  simp only [blocks, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- What is carried along two steps from `S`: along `c`, then along `d`. -/
def path (T : Transport n) (S : Vtx) (c d : Fin 5) : Matrix (Fin n) (Fin n) ℂ :=
  T.U (step S c) d * T.U S c

/-- What is carried around the square that leaves `S` along `c` and closes along `d`:
`S → S △ c̄ → S △ c̄ △ d̄ → S △ d̄ → S` (`U_□ = U_{S₀S₃} U_{S₃S₂} U_{S₂S₁} U_{S₁S₀}`). -/
def around (T : Transport n) (S : Vtx) (c d : Fin 5) : Matrix (Fin n) (Fin n) ℂ :=
  T.U (step S d) d * T.U (step (step S c) d) c * T.U (step S c) d * T.U S c

theorem blocks_sq_apply (T : Transport n) (S'' S : Vtx) :
    (T.blocks * T.blocks) S'' S =
      ∑ c, ∑ d, if S'' = step (step S c) d then T.path S c d else 0 := by
  rw [mul_blocks_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [blocks, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul, path]

/-- On the diagonal the square of the table counts the five lines there and back: `(A²)_{SS} = 5`. -/
theorem blocks_sq_self (T : Transport n) (S : Vtx) :
    (T.blocks * T.blocks) S S = (5 : ℂ) • 1 := by
  rw [blocks_sq_apply]
  have h : ∀ c : Fin 5, (∑ d, if S = step (step S c) d then T.path S c d else 0) = 1 := by
    intro c
    rw [Finset.sum_eq_single c]
    · rw [if_pos (step_step S c).symm]
      exact T.back S c
    · intro d _ hdc
      rw [if_neg]
      intro h
      exact hdc ((step_step_eq_self_iff S c d).1 h.symm).symm
    · intro h
      exact absurd (Finset.mem_univ c) h
  rw [Finset.sum_congr rfl fun c _ => h c, Fin.sum_univ_five]
  module

/-- The blocks of `E = A² - 5`. -/
def Eb (T : Transport n) : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ) :=
  T.blocks * T.blocks - (5 : ℂ) • 1

/-- `E` is the sum over the paths of two steps along two different lines. -/
theorem Eb_apply (T : Transport n) (S'' S : Vtx) :
    T.Eb S'' S = ∑ c, ∑ d, if d ≠ c ∧ S'' = step (step S c) d then T.path S c d else 0 := by
  unfold Eb
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : S'' = S
  · rw [if_pos h, h, blocks_sq_self, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro d _
    rw [if_neg]
    rintro ⟨hdc, h'⟩
    exact hdc ((step_step_eq_self_iff S c d).1 h'.symm).symm
  · rw [if_neg h, smul_zero, sub_zero, blocks_sq_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    refine if_congr ⟨fun h1 => ⟨fun hdc => ?_, h1⟩, fun h1 => h1.2⟩ rfl rfl
    rw [hdc] at h1
    exact h (h1.trans ((step_step_eq_self_iff S c c).2 rfl))

/-- `E` vanishes on the diagonal. -/
theorem Eb_self (T : Transport n) (S : Vtx) : T.Eb S S = 0 := by
  unfold Eb
  rw [Matrix.sub_apply, blocks_sq_self, Matrix.smul_apply, Matrix.one_apply_eq, sub_self]

/-- `E` vanishes between joined points: a pair joined by one step has no common neighbour. -/
theorem Eb_step (T : Transport n) (S : Vtx) (t : Fin 5) : T.Eb (step S t) S = 0 := by
  rw [Eb_apply]
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  rw [if_neg]
  rintro ⟨hdc, h⟩
  exact step_ne_step_step S t c d (Ne.symm hdc) h

/-- **`E` joins only the opposite corners of the squares.** -/
theorem Eb_eq_zero_of_not_opposite (T : Transport n) (S'' S : Vtx)
    (h : ¬ ∃ c d, c ≠ d ∧ S'' = step (step S c) d) : T.Eb S'' S = 0 := by
  rw [Eb_apply]
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  rw [if_neg]
  rintro ⟨hdc, h'⟩
  exact h ⟨c, d, Ne.symm hdc, h'⟩

theorem sum_pair {M : Type*} [AddCommMonoid M] (c d : Fin 5) (hcd : c ≠ d)
    (f : Fin 5 → Fin 5 → M) :
    (∑ a, ∑ b, if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then f a b else 0) = f c d + f d c := by
  have hp : ((c, d) : Fin 5 × Fin 5) ≠ (d, c) := fun h => hcd (Prod.mk.inj h).1
  have e := Fintype.sum_prod_type'
    (fun a b => if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then f a b else 0)
  beta_reduce at e
  rw [← e, Fintype.sum_eq_add (c, d) (d, c) hp]
  · simp
  · intro x hx
    rw [if_neg]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hx.1 (Prod.ext h1 h2)
    · exact hx.2 (Prod.ext h1 h2)

/-- At the opposite corner `S △ c̄ △ d̄` of a square, `E` is the sum of the two paths of two steps. -/
theorem Eb_opposite (T : Transport n) (S : Vtx) (c d : Fin 5) (hcd : c ≠ d) :
    T.Eb (step (step S c) d) S = T.path S c d + T.path S d c := by
  rw [Eb_apply, ← sum_pair c d hcd (fun a b => T.path S a b)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact if_congr (step2_eq_iff S c d a b hcd) rfl rfl

/-- The same block seen from the opposite corner. -/
theorem Eb_opposite_back (T : Transport n) (S : Vtx) (c d : Fin 5) (hcd : c ≠ d) :
    T.Eb S (step (step S c) d) =
      T.path (step (step S c) d) c d + T.path (step (step S c) d) d c := by
  have h := T.Eb_opposite (step (step S c) d) c d hcd
  rwa [step4_self] at h

/-- Going two steps and coming back along them carries nothing. -/
theorem path_retrace (T : Transport n) (S : Vtx) (c d : Fin 5) :
    T.path (step (step S c) d) d c * T.path S c d = 1 := by
  unfold path
  rw [step_step]
  rw [mul_assoc, ← mul_assoc (T.U (step (step S c) d) d), T.back (step S c) d, one_mul, T.back S c]

/-- Going two steps and returning by the other two sides of the square carries what is carried around it. -/
theorem path_around (T : Transport n) (S : Vtx) (c d : Fin 5) :
    T.path (step (step S c) d) c d * T.path S c d = T.around S c d := by
  unfold path around
  rw [step_step_step]
  simp only [mul_assoc]

/-- The two paths of two steps across a square differ by what is carried around it. -/
theorem path_mul_around (T : Transport n) (S : Vtx) (c d : Fin 5) :
    T.path S d c * T.around S c d = T.path S c d := by
  unfold path around
  have h1 : T.U S d * T.U (step S d) d = 1 := T.fwd S d
  have h2 : T.U (step S d) c * T.U (step (step S c) d) c = 1 := by
    have h := T.fwd (step S d) c
    rwa [← step_comm S c d] at h
  simp only [mul_assoc]
  rw [← mul_assoc (T.U S d), h1, one_mul, ← mul_assoc (T.U (step S d) c), h2, one_mul]

theorem signed_path (T : Transport n) (S : Vtx) (a b : Fin 5) :
    T.signed.path S a b = (((sign (step S a) b : ℤ) : ℂ) * ((sign S a : ℤ) : ℂ)) • T.path S a b := by
  simp only [path, signed, smul_mul_smul_comm]

/-- **The two paths of a square** (`E_{S''S}`, first form): at the opposite corner
`S'' = S △ c̄ △ d̄`, the block of `E` is `σ(S, c) σ(S △ c̄, d) (U_{S''S₁} U_{S₁S} - U_{S''S₃} U_{S₃S})`. -/
theorem E_opposite_paths (T : Transport n) (S : Vtx) (c d : Fin 5) (hcd : c ≠ d) :
    T.signed.Eb (step (step S c) d) S =
      (((sign S c : ℤ) : ℂ) * ((sign (step S c) d : ℤ) : ℂ)) • (T.path S c d - T.path S d c) := by
  have hs := sign_two_paths S c d hcd
  have e : ((sign (step S d) c : ℤ) : ℂ) * ((sign S d : ℤ) : ℂ) =
      -(((sign S c : ℤ) : ℂ) * ((sign (step S c) d : ℤ) : ℂ)) := by
    linear_combination hs
  rw [Eb_opposite _ S c d hcd, signed_path, signed_path, e,
    mul_comm ((sign (step S c) d : ℤ) : ℂ) ((sign S c : ℤ) : ℂ)]
  module

/-- **The two paths differ by what is carried around the square** (`E_{S''S}`, second form):
`E_{S''S} = -σ(S, d) σ(S △ d̄, c) U_{S''S₃} U_{S₃S} (W - 1)`. -/
theorem E_opposite (T : Transport n) (S : Vtx) (c d : Fin 5) (hcd : c ≠ d) :
    T.signed.Eb (step (step S c) d) S =
      (-(((sign S d : ℤ) : ℂ) * ((sign (step S d) c : ℤ) : ℂ))) •
        (T.path S d c * (T.around S c d - 1)) := by
  have hs := sign_two_paths S c d hcd
  rw [E_opposite_paths T S c d hcd, mul_sub, path_mul_around, mul_one, hs]

/-- The diagonal blocks of `E E`: each of the twenty ordered pairs of lines gives `1 + W`. -/
theorem Eb_mul_Eb_self (T : Transport n) (S : Vtx) :
    (T.Eb * T.Eb) S S = ∑ c, ∑ d, if d ≠ c then T.around S c d + 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Eb_apply T _ S, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdc : d ≠ c
  · rw [if_pos hdc]
    have e : ∀ x, (if d ≠ c ∧ x = step (step S c) d then T.Eb S x * T.path S c d else 0) =
        (if x = step (step S c) d then T.Eb S x * T.path S c d else 0) :=
      fun x => if_congr (and_iff_right hdc) rfl rfl
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [Eb_opposite_back T S c d (Ne.symm hdc), add_mul, path_around, path_retrace]
  · rw [if_neg hdc]
    exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hdc h.1)

/-- Changing the starting corner along the first line rotates what is carried around the square, in the
other orientation. -/
theorem trace_around_step_left (T : Transport n) (S : Vtx) (c d : Fin 5) :
    (T.around (step S c) c d).trace = (T.around S d c).trace := by
  unfold around
  rw [step_step, step_comm S d c, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]

/-- Changing the starting corner along the second line, likewise. -/
theorem trace_around_step_right (T : Transport n) (S : Vtx) (c d : Fin 5) :
    (T.around (step S d) c d).trace = (T.around S d c).trace := by
  unfold around
  rw [step_step, step_step_step, step_comm S d c]
  rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]

/-- The two orientations of a square carry inverse transports. -/
theorem around_swap (T : Transport n) (S : Vtx) (c d : Fin 5) :
    T.around S d c * T.around S c d = 1 := by
  unfold around
  rw [step_comm S d c]
  have h1 : T.U S d * T.U (step S d) d = 1 := T.fwd S d
  have h2 : T.U (step S d) c * T.U (step (step S c) d) c = 1 := by
    have h := T.fwd (step S d) c
    rwa [← step_comm S c d] at h
  have h3 : T.U (step (step S c) d) d * T.U (step S c) d = 1 := T.back (step S c) d
  have h4 : T.U (step S c) c * T.U S c = 1 := T.back S c
  simp only [mul_assoc]
  rw [← mul_assoc (T.U S d), h1, one_mul, ← mul_assoc (T.U (step S d) c), h2, one_mul,
    ← mul_assoc (T.U (step (step S c) d) d), h3, one_mul, h4]

theorem around_inv (T : Transport n) (S : Vtx) (c d : Fin 5) :
    (T.around S c d)⁻¹ = T.around S d c :=
  Matrix.inv_eq_left_inv (T.around_swap S c d)

/-- With the signs of the steps, what is carried around a square changes sign: the two paths of a square
carry opposite signs (`sign_around`). -/
theorem around_signed (T : Transport n) (S : Vtx) (c d : Fin 5) (hcd : c ≠ d) :
    T.signed.around S c d = -T.around S c d := by
  have h := sign_around S c d hcd
  have hC : ((sign (step S d) d : ℤ) : ℂ) * ((sign (step (step S c) d) c : ℤ) : ℂ) *
      ((sign (step S c) d : ℤ) : ℂ) * ((sign S c : ℤ) : ℂ) = -1 := by
    linear_combination h
  simp only [around, signed, smul_mul_smul_comm]
  rw [hC, neg_one_smul]

/-! ## The table as one matrix of order `16 n` -/

/-- A matrix of blocks as one matrix of order `16 n`. -/
abbrev flat (M : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ :=
  Matrix.compRingEquiv Vtx (Fin n) ℂ M

theorem flat_apply (M : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ)) (x y : Vtx × Fin n) :
    flat M x y = M x.1 y.1 x.2 y.2 := rfl

theorem flat_smul (a : ℂ) (M : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ)) :
    flat (a • M) = a • flat M := by
  ext x y
  rfl

theorem flat_one : flat (1 : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ)) = 1 := map_one _

theorem trace_flat (M : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ)) :
    (flat M).trace = ∑ S, (M S S).trace := by
  simp only [Matrix.trace, Matrix.diag, flat_apply, Fintype.sum_prod_type]

/-- **The table of the lines with the transport** (`A_U`), of order `16 n`: the block in row
`S △ t̄` and column `S` is `σ(S, t) U S t`. -/
def table (T : Transport n) : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ := flat T.signed.blocks

theorem table_apply (T : Transport n) (S' S : Vtx) (i j : Fin n) :
    T.table (S', i) (S, j) = ∑ t, if S' = step S t then ((sign S t : ℤ) : ℂ) * T.U S t i j else 0 := by
  simp only [table, flat_apply, blocks, signed, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- `E = A_U² - 5`. -/
def E (T : Transport n) : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ := T.table * T.table - (5 : ℂ) • 1

theorem E_eq_flat (T : Transport n) : T.E = flat T.signed.Eb := by
  simp only [E, table, Eb, map_sub, map_mul, flat_smul, flat_one]

/-- **The square of the table is `5 + E`.** -/
theorem table_mul_table (T : Transport n) : T.table * T.table = (5 : ℂ) • 1 + T.E := by
  rw [E]
  abel

/-- `Tr E = 0`. -/
theorem trace_E (T : Transport n) : T.E.trace = 0 := by
  rw [E_eq_flat, trace_flat]
  simp only [Eb_self, Matrix.trace_zero, Finset.sum_const_zero]

/-- **`Tr(A E) = 0`**: a closed history of three steps does not exist. -/
theorem trace_table_mul_E (T : Transport n) : (T.table * T.E).trace = 0 := by
  rw [E_eq_flat, table, ← map_mul, trace_flat]
  apply Finset.sum_eq_zero
  intro S _
  rw [blocks_mul_apply]
  simp only [Eb_step, mul_zero, Finset.sum_const_zero, Matrix.trace_zero]

/-- **`det(c - A) det(c + A) = det(c² - 5 - E)`.** -/
theorem det_paired (T : Transport n) (c : ℂ) :
    (c • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - T.table).det * (c • 1 + T.table).det =
      ((c ^ 2 - 5) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - T.E).det := by
  rw [← Matrix.det_mul]
  congr 1
  rw [E]
  simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul]
  rw [sub_smul]
  abel_nf
  module

/-- The trace of `E E` as a sum over the corners and the ordered pairs of lines. -/
theorem trace_E_mul_E_corners (T : Transport n) :
    (T.E * T.E).trace = ∑ S, ∑ c, ∑ d, if d ≠ c then ((n : ℂ) - (T.around S c d).trace) else 0 := by
  rw [E_eq_flat, ← map_mul, trace_flat]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Eb_mul_Eb_self, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdc : d ≠ c
  · rw [if_pos hdc, if_pos hdc, around_signed T S c d (Ne.symm hdc), Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    ring
  · rw [if_neg hdc, if_neg hdc, Matrix.trace_zero]

/-- What is carried around the square `q`, from its corner without its two lines. -/
def W (T : Transport n) (q : Square) : Matrix (Fin n) (Fin n) ℂ := T.around q.1.1 q.1.2.1 q.1.2.2

/-- The ordered pairs of different lines as the pairs `c < d` and their reverses. -/
theorem sum_ne_eq_sum_lt {M : Type*} [AddCommMonoid M] (f : Fin 5 → Fin 5 → M) :
    (∑ c, ∑ d, if d ≠ c then f c d else 0) = ∑ c, ∑ d, if c < d then f c d + f d c else 0 := by
  have h1 : ∀ c d : Fin 5, (if d ≠ c then f c d else 0) =
      (if c < d then f c d else 0) + (if d < c then f c d else 0) := by
    intro c d
    rcases lt_trichotomy c d with h | h | h
    · rw [if_pos (ne_of_gt h), if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · rw [h, if_neg (fun h' => h' rfl), if_neg (lt_irrefl d), add_zero]
    · rw [if_pos (ne_of_lt h), if_neg (not_lt.2 h.le), if_pos h, zero_add]
  have h2 : ∀ c d : Fin 5, (if c < d then f c d + f d c else 0) =
      (if c < d then f c d else 0) + (if c < d then f d c else 0) := by
    intro c d
    by_cases h : c < d
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  simp only [h1, h2, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- **The one formula on the forty squares**: `Tr(E E) = 8 Σ_□ Tr[1 - (W + W⁻¹)/2]`, for every transport,
with `W` what is carried around the square. -/
theorem trace_E_mul_E_squares (T : Transport n) :
    (T.E * T.E).trace = 8 * ∑ q : Square, ((1 : Matrix (Fin n) (Fin n) ℂ) -
      (1 / 2 : ℂ) • (T.W q + (T.W q)⁻¹)).trace := by
  -- the term of one square
  have hq : ∀ (B : Vtx) (c d : Fin 5), ((1 : Matrix (Fin n) (Fin n) ℂ) -
      (1 / 2 : ℂ) • (T.around B c d + (T.around B c d)⁻¹)).trace =
        ((n : ℂ) - (T.around B c d).trace + ((n : ℂ) - (T.around B d c).trace)) / 2 := by
    intro B c d
    rw [around_inv, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    ring
  calc (T.E * T.E).trace
      = ∑ S, ∑ c, ∑ d, (if d ≠ c then ((n : ℂ) - (T.around S c d).trace) else 0) :=
        trace_E_mul_E_corners T
    _ = ∑ c, ∑ d, (if d ≠ c then ∑ S, ((n : ℂ) - (T.around S c d).trace) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    _ = ∑ c, ∑ d, (if c < d then (∑ S, ((n : ℂ) - (T.around S c d).trace) +
          ∑ S, ((n : ℂ) - (T.around S d c).trace)) else 0) :=
        sum_ne_eq_sum_lt (fun c d => ∑ S, ((n : ℂ) - (T.around S c d).trace))
    _ = ∑ c, ∑ d, (if c < d then 8 * ∑ B ∈ univ.filter (fun B : Vtx => c ∉ B.1 ∧ d ∉ B.1),
          ((n : ℂ) - (T.around B c d).trace + ((n : ℂ) - (T.around B d c).trace)) / 2
          else 0) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        by_cases hcd : c < d
        · rw [if_pos hcd, if_pos hcd, ← Finset.sum_add_distrib,
            sum_of_invariant c d (ne_of_lt hcd) _ ?_ ?_]
          · rw [nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            push_cast
            ring
          · intro S
            rw [trace_around_step_left, trace_around_step_right]
            ring
          · intro S
            rw [trace_around_step_right, trace_around_step_left]
            ring
        · rw [if_neg hcd, if_neg hcd]
    _ = 8 * ∑ q : Square, ((1 : Matrix (Fin n) (Fin n) ℂ) -
          (1 / 2 : ℂ) • (T.W q + (T.W q)⁻¹)).trace := by
        simp only [W]
        rw [sum_square (fun B c d => ((1 : Matrix (Fin n) (Fin n) ℂ) -
          (1 / 2 : ℂ) • (T.around B c d + (T.around B c d)⁻¹)).trace)]
        simp only [hq, Finset.mul_sum, mul_ite, mul_zero]

/-! ## A change of frame at every point -/

/-- The same transport expressed in changed frames, `U S t ↦ g (S △ t̄) U S t (g S)⁻¹`. -/
def change (T : Transport n) (F : FrameChange n) : Transport n where
  U S t := F.g (step S t) * T.U S t * F.ginv S
  back S t := by
    rw [step_step]
    calc F.g S * T.U (step S t) t * F.ginv (step S t) * (F.g (step S t) * T.U S t * F.ginv S)
        = F.g S * (T.U (step S t) t * (F.ginv (step S t) * F.g (step S t)) * T.U S t) *
            F.ginv S := by
          simp only [mul_assoc]
      _ = 1 := by rw [F.ginv_mul, mul_one, T.back, mul_one, F.mul_ginv]

/-- A change of frame conjugates every block of the table at its two ends. -/
theorem blocks_change (T : Transport n) (F : FrameChange n) (S' S : Vtx) :
    (T.change F).blocks S' S = F.g S' * T.blocks S' S * F.ginv S := by
  simp only [blocks, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : S' = step S t
  · rw [if_pos h, if_pos h, h]
    rfl
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

theorem signed_blocks_change (T : Transport n) (F : FrameChange n) (S' S : Vtx) :
    (T.change F).signed.blocks S' S = F.g S' * T.signed.blocks S' S * F.ginv S := by
  simp only [blocks, signed, change, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : S' = step S t
  · rw [if_pos h, if_pos h, h, Matrix.mul_smul, Matrix.smul_mul]
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

/-- The block-diagonal matrix of a change of frame, and of its inverse. -/
abbrev frameMat (F : FrameChange n) : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ :=
  flat (Matrix.diagonal F.g)

abbrev frameMatInv (F : FrameChange n) : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ :=
  flat (Matrix.diagonal F.ginv)

theorem frameMat_mul_inv (F : FrameChange n) : frameMat F * frameMatInv F = 1 := by
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  simp only [F.mul_ginv]
  rw [Matrix.diagonal_one]
  exact map_one _

theorem frameMat_inv_mul (F : FrameChange n) : frameMatInv F * frameMat F = 1 := by
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  simp only [F.ginv_mul]
  rw [Matrix.diagonal_one]
  exact map_one _

/-- The table in the changed frames is the table conjugated by the block-diagonal change of frame. -/
theorem table_change (T : Transport n) (F : FrameChange n) :
    (T.change F).table = frameMat F * T.table * frameMatInv F := by
  rw [table, table, ← map_mul, ← map_mul]
  congr 1
  refine Matrix.ext fun S' S => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, signed_blocks_change]

/-- **A change of frame at every point changes no determinant**: `det(a - b A_U)` is the same in every
frame. -/
theorem det_table_change (T : Transport n) (F : FrameChange n) (a b : ℂ) :
    (a • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - b • (T.change F).table).det =
      (a • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - b • T.table).det := by
  have hGG := frameMat_mul_inv F
  have key : a • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - b • (T.change F).table =
      frameMat F * (a • 1 - b • T.table) * frameMatInv F := by
    rw [table_change, mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hGG,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [key, Matrix.det_mul, Matrix.det_mul]
  have h1 : (frameMat F).det * (frameMatInv F).det = 1 := by
    rw [← Matrix.det_mul, hGG, Matrix.det_one]
  calc (frameMat F).det * (a • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - b • T.table).det *
        (frameMatInv F).det
      = (a • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - b • T.table).det *
          ((frameMat F).det * (frameMatInv F).det) := by ring
    _ = _ := by rw [h1, mul_one]

/-- In the changed frames `E` is conjugated by the change of frame. -/
theorem E_change (T : Transport n) (F : FrameChange n) :
    (T.change F).E = frameMat F * T.E * frameMatInv F := by
  have hG'G := frameMat_inv_mul F
  have hGG := frameMat_mul_inv F
  rw [E, E, table_change, mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hGG]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc (frameMatInv F) (frameMat F), hG'G, one_mul]

/-- `Tr(E E)` is the same in every frame. -/
theorem trace_E_mul_E_change (T : Transport n) (F : FrameChange n) :
    ((T.change F).E * (T.change F).E).trace = (T.E * T.E).trace := by
  have hG'G := frameMat_inv_mul F
  rw [E_change]
  simp only [mul_assoc]
  rw [← mul_assoc (frameMatInv F) (frameMat F), hG'G, one_mul, Matrix.trace_mul_comm, mul_assoc,
    mul_assoc, hG'G, mul_one]

/-- **A closed transport is read up to conjugacy**: in the changed frames what is carried around a square
is conjugated by the change of frame at its starting corner. -/
theorem around_change (T : Transport n) (F : FrameChange n) (S : Vtx) (c d : Fin 5) :
    (T.change F).around S c d = F.g S * T.around S c d * F.ginv S := by
  simp only [around, change]
  rw [step_step, step_step_step]
  simp only [mul_assoc]
  rw [← mul_assoc (F.ginv (step S d)), F.ginv_mul, one_mul,
    ← mul_assoc (F.ginv (step (step S c) d)), F.ginv_mul, one_mul,
    ← mul_assoc (F.ginv (step S c)), F.ginv_mul, one_mul]

/-- `v_{S'}† U_{S'S} v_S` is unchanged when both endpoint vectors are changed with unitary frames. -/
theorem inner_change (T : Transport n) (F : FrameChange n)
    (hg : ∀ S, F.g S ∈ Matrix.unitaryGroup (Fin n) ℂ) (S : Vtx) (t : Fin 5) (v v' : Fin n → ℂ) :
    star (F.g (step S t) *ᵥ v') ⬝ᵥ ((T.change F).U S t *ᵥ (F.g S *ᵥ v)) =
      star v' ⬝ᵥ (T.U S t *ᵥ v) := by
  have h1 : (T.change F).U S t * F.g S = F.g (step S t) * T.U S t := by
    simp only [change, mul_assoc, F.ginv_mul, mul_one]
  have h2 : star (F.g (step S t)) * F.g (step S t) = 1 := Matrix.mem_unitaryGroup_iff'.1 (hg _)
  rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, h2,
    Matrix.one_mulVec]

/-- At the identity transport nothing is carried around any square. -/
theorem around_one (S : Vtx) (c d : Fin 5) : (Transport.one n).around S c d = 1 := by
  simp only [around, one, mul_one]

/-- **At the identity transport `E = 0`**: its two paths across every square cancel. -/
theorem E_one : (Transport.one n).E = 0 := by
  rw [E_eq_flat]
  have h : (Transport.one n).signed.Eb = 0 := by
    refine Matrix.ext fun S'' S => ?_
    rw [Matrix.zero_apply]
    by_cases hx : ∃ c d, c ≠ d ∧ S'' = step (step S c) d
    · obtain ⟨c, d, hcd, rfl⟩ := hx
      rw [Eb_opposite _ S c d hcd]
      have hs := sign_two_paths S c d hcd
      simp only [path, signed, one, smul_mul_smul_comm, mul_one]
      rw [← add_smul]
      have h0 : ((sign (step S c) d : ℤ) : ℂ) * ((sign S c : ℤ) : ℂ) +
          ((sign (step S d) c : ℤ) : ℂ) * ((sign S d : ℤ) : ℂ) = 0 := by
        linear_combination hs
      rw [h0, zero_smul]
    · exact Eb_eq_zero_of_not_opposite _ S'' S hx
  rw [h]
  exact map_zero _

end Transport

/-! ## A unitary transport -/

namespace UnitaryTransport

theorem conjTranspose_eq (T : UnitaryTransport n) (S : Vtx) (t : Fin 5) :
    (T.U S t)ᴴ = T.U (step S t) t := by
  have hu := Matrix.mem_unitaryGroup_iff'.1 (T.unitary S t)
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.inv_eq_left_inv hu, T.toTransport.inv_eq]

theorem flat_conjTranspose (M : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ)) :
    (Transport.flat M)ᴴ = Transport.flat Mᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Transport.flat_apply, Matrix.star_apply]

theorem signed_blocks_conjTranspose (T : UnitaryTransport n) :
    (T.toTransport.signed.blocks)ᴴ = T.toTransport.signed.blocks := by
  refine Matrix.ext fun S' S => ?_
  rw [Matrix.conjTranspose_apply, Transport.blocks_apply_in]
  simp only [Transport.blocks, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : S' = step S t
  · rw [if_pos h, if_pos h]
    subst h
    simp only [Transport.signed, star_smul, Matrix.star_eq_conjTranspose, T.conjTranspose_eq,
      step_step, sign_back, star_intCast]
  · rw [if_neg h, if_neg h, star_zero]

/-- **Reciprocity makes the table Hermitian.** -/
theorem table_isHermitian (T : UnitaryTransport n) : (T.toTransport.table).IsHermitian := by
  unfold Matrix.IsHermitian Transport.table
  rw [flat_conjTranspose, signed_blocks_conjTranspose]

/-- **`E` is Hermitian.** -/
theorem E_isHermitian (T : UnitaryTransport n) : (T.toTransport.E).IsHermitian := by
  have hA : (T.toTransport.table)ᴴ = T.toTransport.table := T.table_isHermitian
  unfold Matrix.IsHermitian Transport.E
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  congr 1
  simp

/-- What is carried around a square is unitary. -/
theorem W_mem (T : UnitaryTransport n) (q : Square) :
    T.toTransport.W q ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  unfold Transport.W Transport.around
  exact mul_mem (mul_mem (mul_mem (T.unitary _ _) (T.unitary _ _)) (T.unitary _ _)) (T.unitary _ _)

theorem W_inv (T : UnitaryTransport n) (q : Square) : (T.toTransport.W q)⁻¹ = (T.toTransport.W q)ᴴ := by
  rw [Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 (T.W_mem q)),
    Matrix.star_eq_conjTranspose]

/-- **The one formula on the squares for a unitary transport**:
`Tr(E E) = 8 Σ_□ Tr[1 - (W + W†)/2]`. -/
theorem trace_E_mul_E (T : UnitaryTransport n) :
    (T.toTransport.E * T.toTransport.E).trace = 8 * ∑ q : Square, ((1 : Matrix (Fin n) (Fin n) ℂ) -
      (1 / 2 : ℂ) • (T.toTransport.W q + (T.toTransport.W q)ᴴ)).trace := by
  rw [Transport.trace_E_mul_E_squares]
  simp only [W_inv]

/-- `Tr[1 - (W + W†)/2] = Re Tr(1 - W)`. -/
theorem trace_one_sub_half (W : Matrix (Fin n) (Fin n) ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - (1 / 2 : ℂ) • (W + Wᴴ)).trace =
      (((1 : Matrix (Fin n) (Fin n) ℂ) - W).trace.re : ℂ) := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.star_def] <;> ring

/-- `‖W - 1‖²_HS = 2 Re Tr(1 - W)` for a unitary `W`. -/
theorem normSq_sub_one (W : Matrix (Fin n) (Fin n) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ i, ∑ j, Complex.normSq ((W - 1) i j) = 2 * (((1 : Matrix (Fin n) (Fin n) ℂ) - W).trace.re) := by
  have hu : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hW
  have key : ((∑ i, ∑ j, Complex.normSq ((W - 1) i j) : ℝ) : ℂ) = ((W - 1)ᴴ * (W - 1)).trace := by
    rw [Matrix.trace, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, Matrix.conjTranspose_apply]
    rfl
  have e : (W - 1)ᴴ * (W - 1) = 1 - W - Wᴴ + 1 := by
    have hu' : Wᴴ * W = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact hu
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, one_mul,
      mul_one, hu']
    abel
  have h2 : ((∑ i, ∑ j, Complex.normSq ((W - 1) i j) : ℝ) : ℂ) =
      ((2 * (((1 : Matrix (Fin n) (Fin n) ℂ) - W).trace.re) : ℝ) : ℂ) := by
    rw [key, e]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_one,
      Fintype.card_fin]
    apply Complex.ext <;> simp [Complex.star_def] <;> ring
  exact_mod_cast h2

/-- `Re Tr(1 - W) ≥ 0` for a unitary `W`, with equality exactly for `W = 1`. -/
theorem re_trace_one_sub_nonneg (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) : 0 ≤ (((1 : Matrix (Fin n) (Fin n) ℂ) - W).trace.re) := by
  have h := normSq_sub_one W hW
  have h0 : 0 ≤ ∑ i, ∑ j, Complex.normSq ((W - 1) i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  linarith

/-- **For a unitary transport `Tr(E E)` is a sum of forty terms `8 Re Tr(1 - W) ≥ 0`.** -/
theorem trace_E_mul_E_re (T : UnitaryTransport n) :
    (T.toTransport.E * T.toTransport.E).trace =
      ((8 * ∑ q : Square, (((1 : Matrix (Fin n) (Fin n) ℂ) - T.toTransport.W q).trace.re) : ℝ) : ℂ) := by
  rw [trace_E_mul_E]
  simp only [trace_one_sub_half, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]

theorem trace_E_mul_E_nonneg (T : UnitaryTransport n) :
    0 ≤ (T.toTransport.E * T.toTransport.E).trace.re ∧ (T.toTransport.E * T.toTransport.E).trace.im = 0 := by
  rw [trace_E_mul_E_re]
  refine ⟨?_, by simp⟩
  rw [Complex.ofReal_re]
  have := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset Square)) =>
    re_trace_one_sub_nonneg _ (T.W_mem q)
  linarith

end UnitaryTransport

/-! ## A transport by a real factor: the opposite sign -/

namespace RealTransport

/-- The real factor as a transport of dimension one. -/
noncomputable def toTransport (R : RealTransport) : Transport 1 where
  U S t := ((R.r S t : ℝ) : ℂ) • 1
  back S t := by
    rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, R.back, Complex.ofReal_one, one_smul]

/-- The real factor carried around the square `q`. -/
noncomputable def w (R : RealTransport) (q : Square) : ℝ :=
  R.r (step q.1.1 q.1.2.2) q.1.2.2 * R.r (step (step q.1.1 q.1.2.1) q.1.2.2) q.1.2.1 *
    R.r (step q.1.1 q.1.2.1) q.1.2.2 * R.r q.1.1 q.1.2.1

theorem w_pos (R : RealTransport) (q : Square) : 0 < R.w q :=
  mul_pos (mul_pos (mul_pos (R.pos _ _) (R.pos _ _)) (R.pos _ _)) (R.pos _ _)

theorem W_eq (R : RealTransport) (q : Square) : R.toTransport.W q = ((R.w q : ℝ) : ℂ) • 1 := by
  simp only [Transport.W, Transport.around, toTransport, w, smul_mul_smul_comm, mul_one,
    Complex.ofReal_mul]

theorem trace_smul_one (a : ℂ) : (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace = a := by
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_one, mul_one]

/-- **The sign by what the transport is**: for a transport by a real factor the same formula on the squares
gives `Tr(E E) = -8 Σ_□ [(w + 1/w)/2 - 1]`, of the opposite sign, with `w > 0` the factor around the square. -/
theorem trace_E_mul_E (R : RealTransport) :
    (R.toTransport.E * R.toTransport.E).trace =
      ((-8 * ∑ q : Square, ((R.w q + (R.w q)⁻¹) / 2 - 1) : ℝ) : ℂ) := by
  rw [Transport.trace_E_mul_E_squares]
  have h : ∀ q : Square, ((1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (1 / 2 : ℂ) • (R.toTransport.W q + (R.toTransport.W q)⁻¹)).trace =
        ((-((R.w q + (R.w q)⁻¹) / 2 - 1) : ℝ) : ℂ) := by
    intro q
    have hw : (R.w q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (R.w_pos q).ne'
    have hinv : (R.toTransport.W q)⁻¹ = (((R.w q)⁻¹ : ℝ) : ℂ) • 1 := by
      rw [W_eq]
      apply Matrix.inv_eq_left_inv
      rw [smul_mul_smul_comm, mul_one, Complex.ofReal_inv, inv_mul_cancel₀ hw, one_smul]
    rw [hinv, W_eq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, trace_smul_one,
      trace_smul_one, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  simp only [h]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Each square term is `(w + 1/w)/2 - 1 = (w - 1)²/(2w) ≥ 0`, so `Tr(E E) ≤ 0`, real, and zero exactly
when every factor around a square is one. -/
theorem trace_E_mul_E_nonpos (R : RealTransport) :
    (R.toTransport.E * R.toTransport.E).trace.re ≤ 0 ∧ (R.toTransport.E * R.toTransport.E).trace.im = 0 := by
  rw [trace_E_mul_E]
  refine ⟨?_, by simp⟩
  rw [Complex.ofReal_re]
  have h : ∀ q : Square, 0 ≤ (R.w q + (R.w q)⁻¹) / 2 - 1 := by
    intro q
    have hw := R.w_pos q
    have hw' : R.w q ≠ 0 := hw.ne'
    have e : (R.w q + (R.w q)⁻¹) / 2 - 1 = (R.w q - 1) ^ 2 / (2 * R.w q) := by
      field_simp
      ring
    rw [e]
    positivity
  have := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset Square)) => h q
  linarith

end RealTransport

end ClosedDescription.Transport
