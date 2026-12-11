import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Field.Source
import ClosedDescription.Laws.Transport.Squares
import ClosedDescription.Field.Propagation

/-!
# The point response of a turn on the whole, and one closed word through every turn

A turn at the point `o` arrives along the line `k` and leaves along `h ≠ k`; `a, b, c` are the three other
lines. Its source is `b = δ_F - δ_o`, with `F` two lines away along `h` and `k` (`farPoint`). Every statement
about a point `o` is proved at the origin and carried to `o` by the translation `x ↦ x △ o` (`shiftBy`).

**The two ends.** The five steps add up to nothing (`five_steps`), so `F` is also reached by `a, b, c` together
(`farPoint_eq_three`); the square of `h, k` and the cube of `a, b, c` through `o` meet exactly in `o` and `F`
(`lineSquare_inter_lineCube`).

**The response on the sixteen points.** With `A = 5 - L` (`adj_eq_five_sub_laplacian`):
`(L - 4)(L - 8) b = 0` (`laplacian_four_eight_source`); for `s ≠ 4, 8` the vector
`[(7 - s) b + A b]/((4 - s)(8 - s))` solves `(L - s) φ = b` (`response_solves`; at the origin by
`RestEnergy.resolvent_source`, `response_solves_origin`), adds up to zero, and is the only such solution that
adds up to zero (`response_unique`); for `s ≠ 0` it is the only solution (`response_unique_all`). Its values are
`7 - s` at `F`, `-(7 - s)` at `o`, `-1` at the neighbours along `a, b, c`, `+1` at the three points two of them
away, `0` at the other eight (`responseNum_values`). For `s ≠ 4, 7, 8` it stands exactly on the cube
(`responseSupport_eq_cube`); at `s = 7` on six points only (`responseSupport_seven`). Over the 320 turns these
sets are twenty (`card_image_turnSupport`), each given by sixteen turns (`card_turnSupport_fibre`).

**The ten pair states.** Over the ten sources at one point the squared numerators add up to `10 (7 - s)²` at
`o`, `(7 - s)² + 3` at each pair state, `6` at each neighbour (`ten_sum_squares`). `lapInv` is the inverse of
`L` on the vectors that add up to zero (`laplacian_lapInv`, `lapInv_laplacian`), and
`∑_F b_F · L⁺ b_F = 10 · (7/16) = 35/8` (`ten_readings`, `ten_readings_response`).

**A closed word through every turn.** The word `polygon` of 320 lines repeats no line in succession, also around
the end (`polygon_no_repeat`); each of the 320 turns occurs at exactly one of its steps (`turn_occurs_once`); with
the position of a word its alternating count (`positionAt_step`), it closes in position, on the two sheets and in
the sixteen points (`polygon_closes`); its 320 positions are distinct (`positionAt_injective`); the signs of its
steps multiply to `+1` (`polygon_sign`). No word of fewer than 320 steps holds every turn
(`le_length_of_all_turns`). Between two occurrences of any of its turns the detections add up to `1836`
(`detections_between`). The signs `(-1)^(t + #{a ∈ x : a < t} + [1 ∈ x] + [3 ∈ x])` of a second labelling are
minus the library's after a change of frame at the points (`sign_eq_neg_frame`), so the two agree on every
closed word of even length (`wordSign_frame`, `polygon_labelSign`).

**The standing wave.** `+1` on the first outgoing end, `-σ a` on the far end of a step and `σ a` on the next
outgoing end: at every position exactly two amplitudes, adding up to nothing (`wave_at_position`); the
assignment closes (`wave_closes`); squared norm `640` (`wave_norm`); each of the eighty arrivals is met by eight
ends (`wave_arrivals`), the weight `8/640 = 1/80` (`wave_arrival_weight`).

Thing: the whole (all forty lines): the response of a turn on the sixteen points; one closed word of the walk through every turn.
Unknown: where the response stands and with which values; whether one closed history holds every turn, and what it counts.
Uses: `RestEnergy.laplacian`, `source`, `resolvent_source`, `response`, `Turn`, `card_turn`, `detections`, `detections_eq`, `sum_detections`, `mulVec_apply_eq`, `adjMatrix_rat`; `Source.resolvent_sum_zero`, `adj_sq_mulVec`, `readings_at_zero`; `Transport.sign`, `step_val`, `sign_mul_self`; `Propagation.altCount` (with `altCount_append`, `altCount_append_single_eq_nbr`, `nbr`), `walkEnd` (with `walkEnd_eq`, `walkEnd_append_single`, `endOfCount`); `Problem.Graph`; Mathlib.
Gives: `farPoint_eq_three`, `lineSquare_inter_lineCube`; `laplacian_four_eight_source`, `response_solves`, `response_unique`, `response_unique_all`, `responseNum_values`, `responseSupport_eq_cube`, `responseSupport_seven`, `card_image_turnSupport`, `card_turnSupport_fibre`; `ten_sum_squares`, `lapInv`, `ten_readings`; `polygon`, `polygon_no_repeat`, `turn_occurs_once`, `polygon_closes`, `positionAt_injective`, `polygon_sign`, `le_length_of_all_turns`, `detections_between`, `sign_eq_neg_frame`, `wordSign_frame`; `wave_at_position`, `wave_closes`, `wave_norm`, `wave_arrivals`.
-/

namespace ClosedDescription.PointResponse

open Finset Problem.Graph ClosedDescription.RestEnergy

/-! ## 0. The translation of the sixteen points -/

/-- Two even sets of lines differ by an even set. -/
theorem even_card_symmDiff : ∀ S T : Finset (Fin 5), Even S.card → Even T.card →
    Even (symmDiff S T).card := by
  decide +kernel

/-- The translation `x ↦ x △ o` of the sixteen points; it takes the origin to `o`. -/
def shiftBy (o x : Vtx) : Vtx := ⟨symmDiff x.1 o.1, even_card_symmDiff x.1 o.1 x.2 o.2⟩

theorem shiftBy_val (o x : Vtx) : (shiftBy o x).1 = symmDiff x.1 o.1 := rfl

/-- A translation commutes with the steps. -/
theorem shiftBy_step (o x : Vtx) (t : Fin 5) : shiftBy o (step x t) = step (shiftBy o x) t := by
  apply Subtype.ext
  simp only [shiftBy_val, Transport.step_val]
  exact symmDiff_right_comm _ _ _

theorem shiftBy_shiftBy (o x : Vtx) : shiftBy o (shiftBy o x) = x := by
  apply Subtype.ext
  simp only [shiftBy_val]
  exact symmDiff_symmDiff_cancel_right _ _

theorem shiftBy_vEmpty (o : Vtx) : shiftBy o vEmpty = o := by
  apply Subtype.ext
  ext i
  simp [shiftBy_val, vEmpty, Finset.mem_symmDiff]

theorem shiftBy_self (o : Vtx) : shiftBy o o = vEmpty := by
  apply Subtype.ext
  ext i
  simp [shiftBy_val, vEmpty]

theorem shiftBy_origin (x : Vtx) : shiftBy vEmpty x = x := by
  apply Subtype.ext
  ext i
  simp [shiftBy_val, vEmpty, Finset.mem_symmDiff]

theorem shiftBy_injective (o : Vtx) : Function.Injective (shiftBy o) := fun x y h => by
  rw [← shiftBy_shiftBy o x, h, shiftBy_shiftBy]

/-- A translation keeps the lines. -/
theorem adj_shiftBy (o x y : Vtx) : G.Adj (shiftBy o x) (shiftBy o y) ↔ G.Adj x y := by
  rw [Problem.Graph.adj_iff, Problem.Graph.adj_iff, shiftBy_val, shiftBy_val,
    symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

/-! ## 1. The two ends of the response -/

/-- The point two lines away from `o`, along `h` and then `k`: the far end of the source of a turn. -/
def farPoint (o : Vtx) (h k : Fin 5) : Vtx := step (step o h) k

/-- The square of the lines `h, k` through `o`. -/
def lineSquare (o : Vtx) (h k : Fin 5) : Finset Vtx := {o, step o h, step o k, step (step o h) k}

/-- The cube of the lines `a, b, c` through `o`. -/
def lineCube (o : Vtx) (a b c : Fin 5) : Finset Vtx :=
  {o, step o a, step o b, step o c, step (step o a) b, step (step o b) c, step (step o a) c,
    step (step (step o a) b) c}

theorem farPoint_shiftBy (o : Vtx) (h k : Fin 5) : shiftBy o (farPoint vEmpty h k) = farPoint o h k := by
  simp only [farPoint, shiftBy_step, shiftBy_vEmpty]

/-- Every label lies in four of the five sets `g_t`: their sum is empty. -/
theorem g_five : ∀ h k a b c : Fin 5, [h, k, a, b, c].Nodup →
    symmDiff (g h) (symmDiff (g k) (symmDiff (g a) (symmDiff (g b) (g c)))) = ∅ := by
  decide +kernel

theorem g_three : ∀ h k a b c : Fin 5, [h, k, a, b, c].Nodup →
    symmDiff (g a) (symmDiff (g b) (g c)) = symmDiff (g h) (g k) := by
  decide +kernel

/-- **The five steps add up to nothing**: along five different lines one returns to the start. -/
theorem five_steps (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) :
    step (step (step (step (step o h) k) a) b) c = o := by
  apply Subtype.ext
  simp only [Transport.step_val, symmDiff_assoc, g_five h k a b c hd]
  ext i
  simp [Finset.mem_symmDiff]

/-- **The far end is also reached by the three other lines together.** -/
theorem farPoint_eq_three (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) :
    step (step (step o a) b) c = farPoint o h k := by
  apply Subtype.ext
  simp only [farPoint, Transport.step_val, symmDiff_assoc, g_three h k a b c hd]

set_option maxHeartbeats 10000000 in
theorem lineSquare_inter_lineCube_origin : ∀ h k a b c : Fin 5, [h, k, a, b, c].Nodup →
    lineSquare vEmpty h k ∩ lineCube vEmpty a b c = {vEmpty, farPoint vEmpty h k} := by
  decide +kernel

theorem image_lineSquare (o : Vtx) (h k : Fin 5) :
    (lineSquare vEmpty h k).image (shiftBy o) = lineSquare o h k := by
  simp only [lineSquare, Finset.image_insert, Finset.image_singleton, shiftBy_step, shiftBy_vEmpty]

theorem image_lineCube (o : Vtx) (a b c : Fin 5) :
    (lineCube vEmpty a b c).image (shiftBy o) = lineCube o a b c := by
  simp only [lineCube, Finset.image_insert, Finset.image_singleton, shiftBy_step, shiftBy_vEmpty]

/-- **The square of `h, k` and the cube of `a, b, c` through `o` have exactly `o` and `F` in common.** -/
theorem lineSquare_inter_lineCube (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) :
    lineSquare o h k ∩ lineCube o a b c = {o, farPoint o h k} := by
  rw [← image_lineSquare, ← image_lineCube, ← Finset.image_inter _ _ (shiftBy_injective o),
    lineSquare_inter_lineCube_origin h k a b c hd, Finset.image_insert, Finset.image_singleton,
    shiftBy_vEmpty, farPoint_shiftBy]

theorem card_lineCube_origin : ∀ a b c : Fin 5, [a, b, c].Nodup → (lineCube vEmpty a b c).card = 8 := by
  decide +kernel

/-- The cube has eight points. -/
theorem card_lineCube (o : Vtx) (a b c : Fin 5) (hd : [a, b, c].Nodup) : (lineCube o a b c).card = 8 := by
  rw [← image_lineCube, Finset.card_image_of_injective _ (shiftBy_injective o)]
  exact card_lineCube_origin a b c hd

/-! ## 2. The response on the sixteen points -/

/-- The source of a turn at the point `o` with far end `F`: `b = δ_F - δ_o`. -/
def pairSource (o F : Vtx) : Vtx → ℚ := Pi.single F 1 - Pi.single o 1

/-- At the origin the source is the library's. -/
theorem pairSource_vEmpty (F : Vtx) : pairSource vEmpty F = source F := rfl

/-- `A = 5 - L`. -/
theorem adj_eq_five_sub_laplacian : G.adjMatrix ℚ = (5 : ℚ) • (1 : Matrix Vtx Vtx ℚ) - laplacian := by
  rw [laplacian, sub_sub_cancel]

theorem mulVec_pairSource (M : Matrix Vtx Vtx ℚ) (o F x : Vtx) :
    M.mulVec (pairSource o F) x = M x F - M x o := by
  rw [mulVec_apply_eq]
  simp only [pairSource, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pairSource_dotProduct (o F : Vtx) (v : Vtx → ℚ) : pairSource o F ⬝ᵥ v = v F - v o := by
  simp only [dotProduct, pairSource, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sum_pairSource (o F : Vtx) : ∑ x, pairSource o F x = 0 := by
  simp only [pairSource, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self]

/-- The numerator of the point response: `(7 - s) b + A b`. -/
def responseNum (o F : Vtx) (s : ℚ) : Vtx → ℚ :=
  (7 - s) • pairSource o F + (G.adjMatrix ℚ).mulVec (pairSource o F)

/-- The point response: `[(7 - s) b + A b] / ((4 - s)(8 - s))`. -/
def responseVec (o F : Vtx) (s : ℚ) : Vtx → ℚ := ((4 - s) * (8 - s))⁻¹ • responseNum o F s

/-- **`(L - 4)(L - 8) c = 0`** for every vector `c` that adds up to zero, in particular for `b`. -/
theorem laplacian_four_eight (c : Vtx → ℚ) (hc : ∑ x, c x = 0) :
    (laplacian - (4 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec
      ((laplacian - (8 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec c) = 0 := by
  funext S
  have hA := Source.adj_sq_mulVec c hc S
  simp only [laplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [hA]
  ring

/-- **`(L - 4)(L - 8) b_F = 0`**. -/
theorem laplacian_four_eight_source (o F : Vtx) :
    (laplacian - (4 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec
      ((laplacian - (8 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec (pairSource o F)) = 0 :=
  laplacian_four_eight _ (sum_pairSource o F)

theorem adj_col_sum_int : ∀ y : Vtx, ∑ x, G.adjMatrix ℤ x y = 5 := by
  decide +kernel

theorem adj_row_sum_int : ∀ x : Vtx, ∑ y, G.adjMatrix ℤ x y = 5 := by
  decide +kernel

theorem adj_col_sum (y : Vtx) : ∑ x, G.adjMatrix ℚ x y = 5 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (adj_col_sum_int y)
  simp only [Int.cast_sum, Int.cast_ofNat, ← adjMatrix_rat] at h
  exact h

theorem adj_row_sum (x : Vtx) : ∑ y, G.adjMatrix ℚ x y = 5 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (adj_row_sum_int x)
  simp only [Int.cast_sum, Int.cast_ofNat, ← adjMatrix_rat] at h
  exact h

theorem sum_mulVec_adj (v : Vtx → ℚ) : ∑ x, (G.adjMatrix ℚ).mulVec v x = 5 * ∑ x, v x := by
  simp only [mulVec_apply_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, adj_col_sum]
  rw [Finset.mul_sum]

theorem sum_laplacian_mulVec (v : Vtx → ℚ) : ∑ x, laplacian.mulVec v x = 0 := by
  simp only [laplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mulVec_adj, sub_self]

theorem sum_responseNum (o F : Vtx) (s : ℚ) : ∑ x, responseNum o F s x = 0 := by
  simp only [responseNum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_mulVec_adj, sum_pairSource, mul_zero, add_zero]

/-- The response adds up to zero. -/
theorem sum_responseVec (o F : Vtx) (s : ℚ) : ∑ x, responseVec o F s x = 0 := by
  simp only [responseVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_responseNum, mul_zero]

/-- **The response solves the source equation** `(L - s) φ = b`, for `s ≠ 4, 8`. -/
theorem response_solves (o F : Vtx) (s : ℚ) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec (responseVec o F s) = pairSource o F := by
  have hD : (4 - s) * (8 - s) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8))
  rw [responseVec, Matrix.mulVec_smul, responseNum,
    Source.resolvent_sum_zero _ (sum_pairSource o F) s, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- At the origin the numerator is the vector of `RestEnergy.resolvent_source`, which gives the same
solution with the factor `(4 - s)(8 - s)` not divided out. -/
theorem response_solves_origin (F : Vtx) (s : ℚ) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec (responseVec vEmpty F s) = source F := by
  have hD : (4 - s) * (8 - s) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8))
  rw [responseVec, Matrix.mulVec_smul, responseNum, pairSource_vEmpty, resolvent_source F s,
    smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- On the vectors that add up to zero, `L - s` is injective for `s ≠ 4, 8`. -/
theorem shifted_eq_zero (s : ℚ) (h4 : s ≠ 4) (h8 : s ≠ 8) (v : Vtx → ℚ) (hv : ∑ x, v x = 0)
    (h : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec v = 0) : v = 0 := by
  have hL : laplacian.mulVec v = s • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have e8 : (laplacian - (8 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec v = (s - 8) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL, sub_smul]
  have e4 : (laplacian - (4 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec v = (s - 4) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL, sub_smul]
  have h48 := laplacian_four_eight v hv
  rw [e8, Matrix.mulVec_smul, e4, smul_smul] at h48
  have hne : (s - 8) * (s - 4) ≠ 0 := mul_ne_zero (sub_ne_zero.2 h8) (sub_ne_zero.2 h4)
  exact (smul_eq_zero.1 h48).resolve_left hne

/-- **The response is `(L - s)⁻¹ b` on the vectors that add up to zero** (`s ≠ 4, 8`): it is the only
solution of `(L - s) φ = b` that adds up to zero. -/
theorem response_unique (o F : Vtx) (s : ℚ) (h4 : s ≠ 4) (h8 : s ≠ 8) (φ : Vtx → ℚ)
    (hφ0 : ∑ x, φ x = 0) (hφ : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec φ = pairSource o F) :
    φ = responseVec o F s := by
  have hsum : ∑ x, (φ - responseVec o F s) x = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hφ0, sum_responseVec, sub_self]
  have h0 : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec (φ - responseVec o F s) = 0 := by
    rw [Matrix.mulVec_sub, hφ, response_solves o F s h4 h8, sub_self]
  exact sub_eq_zero.1 (shifted_eq_zero s h4 h8 _ hsum h0)

/-- **For `s ≠ 0, 4, 8` the response is the only solution of `(L - s) φ = b` at all**: every solution adds
up to zero. (At `s = 0` the constants solve `L φ = 0`.) -/
theorem response_unique_all (o F : Vtx) (s : ℚ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8)
    (φ : Vtx → ℚ) (hφ : (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec φ = pairSource o F) :
    φ = responseVec o F s := by
  refine response_unique o F s h4 h8 φ ?_ hφ
  have h := congrArg (fun w : Vtx → ℚ => ∑ x, w x) hφ
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, sum_laplacian_mulVec, sum_pairSource, ← Finset.mul_sum,
    zero_sub, neg_eq_zero] at h
  exact (mul_eq_zero.1 h).resolve_left h0

/-- `b` as integers. -/
def bInt (o F x : Vtx) : ℤ := (if x = F then 1 else 0) - (if x = o then 1 else 0)

/-- `A b` as integers. -/
def abInt (o F x : Vtx) : ℤ := (if G.Adj x F then 1 else 0) - (if G.Adj x o then 1 else 0)

theorem pairSource_apply (o F x : Vtx) : pairSource o F x = (bInt o F x : ℚ) := by
  simp only [pairSource, bInt, Pi.sub_apply, Pi.single_apply, Int.cast_sub, Int.cast_ite,
    Int.cast_one, Int.cast_zero]

theorem adj_pairSource_apply (o F x : Vtx) :
    (G.adjMatrix ℚ).mulVec (pairSource o F) x = (abInt o F x : ℚ) := by
  rw [mulVec_pairSource, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  simp only [abInt, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem responseNum_apply (o F : Vtx) (s : ℚ) (x : Vtx) :
    responseNum o F s x = (7 - s) * bInt o F x + abInt o F x := by
  simp only [responseNum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairSource_apply,
    adj_pairSource_apply]

/-- The values of `b` and of `A b` at a point. -/
def sourcePattern (o F x : Vtx) : ℤ × ℤ := (bInt o F x, abInt o F x)

theorem sourcePattern_shiftBy (o o' F x : Vtx) :
    sourcePattern (shiftBy o o') (shiftBy o F) (shiftBy o x) = sourcePattern o' F x := by
  simp only [sourcePattern, bInt, abInt, (shiftBy_injective o).eq_iff, adj_shiftBy]

theorem sourcePattern_shift_origin (o : Vtx) (h k : Fin 5) (y : Vtx) :
    sourcePattern o (farPoint o h k) (shiftBy o y) = sourcePattern vEmpty (farPoint vEmpty h k) y := by
  rw [← farPoint_shiftBy o h k, ← sourcePattern_shiftBy o vEmpty (farPoint vEmpty h k) y,
    shiftBy_vEmpty]

set_option maxHeartbeats 10000000 in
theorem sourcePattern_origin : ∀ h k a b c : Fin 5, [h, k, a, b, c].Nodup →
    sourcePattern vEmpty (farPoint vEmpty h k) (farPoint vEmpty h k) = (1, 0) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) vEmpty = (-1, 0) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step vEmpty a) = (0, -1) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step vEmpty b) = (0, -1) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step vEmpty c) = (0, -1) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step (step vEmpty a) b) = (0, 1) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step (step vEmpty b) c) = (0, 1) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step (step vEmpty a) c) = (0, 1) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step vEmpty h) = (0, 0) ∧
    sourcePattern vEmpty (farPoint vEmpty h k) (step vEmpty k) = (0, 0) ∧
    ∀ x, x ∉ lineCube vEmpty a b c → sourcePattern vEmpty (farPoint vEmpty h k) x = (0, 0) := by
  decide +kernel

/-- The values of `b` and `A b` around a turn at any point `o`. -/
theorem sourcePattern_values (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) :
    sourcePattern o (farPoint o h k) (farPoint o h k) = (1, 0) ∧
    sourcePattern o (farPoint o h k) o = (-1, 0) ∧
    sourcePattern o (farPoint o h k) (step o a) = (0, -1) ∧
    sourcePattern o (farPoint o h k) (step o b) = (0, -1) ∧
    sourcePattern o (farPoint o h k) (step o c) = (0, -1) ∧
    sourcePattern o (farPoint o h k) (step (step o a) b) = (0, 1) ∧
    sourcePattern o (farPoint o h k) (step (step o b) c) = (0, 1) ∧
    sourcePattern o (farPoint o h k) (step (step o a) c) = (0, 1) ∧
    sourcePattern o (farPoint o h k) (step o h) = (0, 0) ∧
    sourcePattern o (farPoint o h k) (step o k) = (0, 0) ∧
    ∀ x, x ∉ lineCube o a b c → sourcePattern o (farPoint o h k) x = (0, 0) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := sourcePattern_origin h k a b c hd
  have T := sourcePattern_shift_origin o h k
  have s1 : ∀ t, step o t = shiftBy o (step vEmpty t) := fun t => by
    rw [shiftBy_step, shiftBy_vEmpty]
  have s2 : ∀ t u, step (step o t) u = shiftBy o (step (step vEmpty t) u) := fun t u => by
    rw [shiftBy_step, shiftBy_step, shiftBy_vEmpty]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := T (farPoint vEmpty h k)
    rw [farPoint_shiftBy] at h1
    rw [h1]; exact e1
  · have h1 := T vEmpty
    rw [shiftBy_vEmpty] at h1
    rw [h1]; exact e2
  · rw [s1 a, T]; exact e3
  · rw [s1 b, T]; exact e4
  · rw [s1 c, T]; exact e5
  · rw [s2 a b, T]; exact e6
  · rw [s2 b c, T]; exact e7
  · rw [s2 a c, T]; exact e8
  · rw [s1 h, T]; exact e9
  · rw [s1 k, T]; exact e10
  · intro x hx
    have hy : shiftBy o x ∉ lineCube vEmpty a b c := by
      intro hm
      apply hx
      rw [← image_lineCube]
      exact Finset.mem_image.2 ⟨shiftBy o x, hm, shiftBy_shiftBy o x⟩
    rw [← shiftBy_shiftBy o x, T]
    exact e11 _ hy

theorem responseNum_of_pattern {o F x : Vtx} {p q : ℤ} (hp : sourcePattern o F x = (p, q)) (s : ℚ) :
    responseNum o F s x = (7 - s) * p + q := by
  simp only [sourcePattern, Prod.mk.injEq] at hp
  rw [responseNum_apply, hp.1, hp.2]

/-- **The values of the response** (without its denominator `(4 - s)(8 - s)`): `7 - s` at `F`,
`-(7 - s)` at `o`, `-1` at the three neighbours of `o` along `a, b, c`, `+1` at the three points two of
these lines away, `0` at the neighbours along `h, k` (the two shared by `o` and `F` cancel) and at every point
off the cube. -/
theorem responseNum_values (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) (s : ℚ) :
    responseNum o (farPoint o h k) s (farPoint o h k) = 7 - s ∧
    responseNum o (farPoint o h k) s o = -(7 - s) ∧
    responseNum o (farPoint o h k) s (step o a) = -1 ∧
    responseNum o (farPoint o h k) s (step o b) = -1 ∧
    responseNum o (farPoint o h k) s (step o c) = -1 ∧
    responseNum o (farPoint o h k) s (step (step o a) b) = 1 ∧
    responseNum o (farPoint o h k) s (step (step o b) c) = 1 ∧
    responseNum o (farPoint o h k) s (step (step o a) c) = 1 ∧
    responseNum o (farPoint o h k) s (step o h) = 0 ∧
    responseNum o (farPoint o h k) s (step o k) = 0 ∧
    ∀ x, x ∉ lineCube o a b c → responseNum o (farPoint o h k) s x = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := sourcePattern_values o h k a b c hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [responseNum_of_pattern e1]; simp
  · rw [responseNum_of_pattern e2]; simp
  · rw [responseNum_of_pattern e3]; simp
  · rw [responseNum_of_pattern e4]; simp
  · rw [responseNum_of_pattern e5]; simp
  · rw [responseNum_of_pattern e6]; simp
  · rw [responseNum_of_pattern e7]; simp
  · rw [responseNum_of_pattern e8]; simp
  · rw [responseNum_of_pattern e9]; simp
  · rw [responseNum_of_pattern e10]; simp
  · rw [responseNum_of_pattern (e11 x hx)]; simp

/-- The points at which the response does not vanish. -/
def responseSupport (o F : Vtx) (s : ℚ) : Finset Vtx := univ.filter fun x => responseVec o F s x ≠ 0

theorem responseVec_ne_zero_iff (o F : Vtx) (s : ℚ) (h4 : s ≠ 4) (h8 : s ≠ 8) (x : Vtx) :
    responseVec o F s x ≠ 0 ↔ responseNum o F s x ≠ 0 := by
  have hD : ((4 - s) * (8 - s))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8)))
  simp only [responseVec, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hD, false_or]

/-- **The response of a turn stands on the cube of its three other lines** (eight points), for every
`s ≠ 4, 7, 8`. -/
theorem responseSupport_eq_cube (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) (s : ℚ)
    (h4 : s ≠ 4) (h7 : s ≠ 7) (h8 : s ≠ 8) :
    responseSupport o (farPoint o h k) s = lineCube o a b c := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, -, -, v11⟩ := responseNum_values o h k a b c hd s
  have h7' : (7 : ℚ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h7)
  have hF := farPoint_eq_three o h k a b c hd
  ext x
  rw [responseSupport, Finset.mem_filter, responseVec_ne_zero_iff o _ s h4 h8 x]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hx
    by_contra hc
    exact hx (v11 x hc)
  · intro hx
    simp only [lineCube, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
    · rw [v2]; exact neg_ne_zero.2 h7'
    · rw [v3]; norm_num
    · rw [v4]; norm_num
    · rw [v5]; norm_num
    · rw [v6]; norm_num
    · rw [v7]; norm_num
    · rw [v8]; norm_num
    · rw [hF, v1]; exact h7'

/-- **FINDING: at `s = 7` the two ends vanish**, and the response stands on six points only. -/
theorem responseSupport_seven (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) :
    responseSupport o (farPoint o h k) 7 =
      {step o a, step o b, step o c, step (step o a) b, step (step o b) c, step (step o a) c} := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, -, -, v11⟩ := responseNum_values o h k a b c hd 7
  have hF := farPoint_eq_three o h k a b c hd
  ext x
  rw [responseSupport, Finset.mem_filter, responseVec_ne_zero_iff o _ 7 (by norm_num) (by norm_num) x]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hc : x ∈ lineCube o a b c := by
      by_contra hc
      exact hx (v11 x hc)
    simp only [lineCube, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exfalso; rw [h1, v2] at hx; norm_num at hx
    · left; exact h1
    · right; left; exact h1
    · right; right; left; exact h1
    · right; right; right; left; exact h1
    · right; right; right; right; left; exact h1
    · right; right; right; right; right; exact h1
    · exfalso; rw [h1, hF, v1] at hx; norm_num at hx
  · intro hx
    rcases hx with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
    · rw [v3]; norm_num
    · rw [v4]; norm_num
    · rw [v5]; norm_num
    · rw [v6]; norm_num
    · rw [v7]; norm_num
    · rw [v8]; norm_num

/-! ## 3. Over the 320 turns: twenty sets of eight points -/

/-- The points that differ from `o` in both or in neither of the lines `h, k`. -/
def sideSet (o : Vtx) (h k : Fin 5) : Finset Vtx :=
  univ.filter fun x => (h ∈ (shiftBy o x).1 ↔ k ∈ (shiftBy o x).1)

set_option maxHeartbeats 10000000 in
theorem lineCube_eq_sideSet_origin : ∀ h k a b c : Fin 5, [h, k, a, b, c].Nodup →
    lineCube vEmpty a b c = sideSet vEmpty h k := by
  decide +kernel

theorem image_sideSet (o : Vtx) (h k : Fin 5) :
    (sideSet vEmpty h k).image (shiftBy o) = sideSet o h k := by
  ext x
  simp only [Finset.mem_image, sideSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [shiftBy_shiftBy]
    rwa [shiftBy_origin] at hy
  · intro hx
    exact ⟨shiftBy o x, by rwa [shiftBy_origin], shiftBy_shiftBy o x⟩

/-- The cube of the three other lines is the set of points that differ from `o` in both or neither of
`h, k`. -/
theorem lineCube_eq_sideSet (o : Vtx) (h k a b c : Fin 5) (hd : [h, k, a, b, c].Nodup) :
    lineCube o a b c = sideSet o h k := by
  rw [← image_lineCube, ← image_sideSet, lineCube_eq_sideSet_origin h k a b c hd]

theorem exists_other_lines : ∀ h k : Fin 5, h ≠ k → ∃ a b c : Fin 5, [h, k, a, b, c].Nodup := by
  decide +kernel

/-- The far end of the source of a turn (arrival at `τ.1.1.1` along `τ.1.1.2`, departure along `τ.1.2`). -/
def turnFar (τ : Turn) : Vtx := farPoint τ.1.1.1 τ.1.2 τ.1.1.2

/-- The points on which the response of the turn stands at `s`. -/
def turnSupport (τ : Turn) (s : ℚ) : Finset Vtx := responseSupport τ.1.1.1 (turnFar τ) s

theorem turnSupport_eq_sideSet (τ : Turn) (s : ℚ) (h4 : s ≠ 4) (h7 : s ≠ 7) (h8 : s ≠ 8) :
    turnSupport τ s = sideSet τ.1.1.1 τ.1.2 τ.1.1.2 := by
  obtain ⟨a, b, c, hd⟩ := exists_other_lines τ.1.2 τ.1.1.2 τ.2
  rw [turnSupport, turnFar, responseSupport_eq_cube _ _ _ a b c hd s h4 h7 h8,
    lineCube_eq_sideSet _ _ _ a b c hd]

/-- **The response of every turn stands on eight points** (`s ≠ 4, 7, 8`). -/
theorem card_turnSupport (τ : Turn) (s : ℚ) (h4 : s ≠ 4) (h7 : s ≠ 7) (h8 : s ≠ 8) :
    (turnSupport τ s).card = 8 := by
  obtain ⟨a, b, c, hd⟩ := exists_other_lines τ.1.2 τ.1.1.2 τ.2
  rw [turnSupport, turnFar, responseSupport_eq_cube _ _ _ a b c hd s h4 h7 h8]
  exact card_lineCube _ a b c (List.nodup_cons.1 (List.nodup_cons.1 hd).2).2

/-- The key of a turn: its two lines, and whether its point holds both or neither of them. -/
def turnKey (τ : Turn) : Finset (Fin 5) × Bool :=
  ({τ.1.2, τ.1.1.2}, decide (τ.1.2 ∈ τ.1.1.1.1 ↔ τ.1.1.2 ∈ τ.1.1.1.1))

/-- The points of a key `(Q, v)`: those holding an even number of the lines of `Q` if `v`, an odd number
otherwise. -/
def keySet (q : Finset (Fin 5) × Bool) : Finset Vtx :=
  univ.filter fun x => decide (Even (q.1 ∩ x.1).card) = q.2

/-- The twenty keys: ten pairs of lines, two values. -/
def turnKeys : Finset (Finset (Fin 5) × Bool) := (univ.filter fun Q : Finset (Fin 5) => Q.card = 2) ×ˢ univ

set_option maxHeartbeats 20000000 in
theorem sideSet_eq_keySet : ∀ τ : Turn, sideSet τ.1.1.1 τ.1.2 τ.1.1.2 = keySet (turnKey τ) := by
  decide +kernel

theorem card_turnKeys : turnKeys.card = 20 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem keySet_injOn : ∀ q ∈ turnKeys, ∀ q' ∈ turnKeys, keySet q = keySet q' → q = q' := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem image_turnKey : univ.image turnKey = turnKeys := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem card_turnKey_fibre : ∀ q ∈ turnKeys, (univ.filter fun τ : Turn => turnKey τ = q).card = 16 := by
  decide +kernel

theorem turnSupport_eq_keySet (τ : Turn) (s : ℚ) (h4 : s ≠ 4) (h7 : s ≠ 7) (h8 : s ≠ 8) :
    turnSupport τ s = keySet (turnKey τ) := by
  rw [turnSupport_eq_sideSet τ s h4 h7 h8, sideSet_eq_keySet τ]

theorem turnKey_mem : ∀ τ : Turn, turnKey τ ∈ turnKeys := by
  decide +kernel

/-- **Over the 320 turns the sets of eight points are exactly twenty** (`s ≠ 4, 7, 8`). -/
theorem card_image_turnSupport (s : ℚ) (h4 : s ≠ 4) (h7 : s ≠ 7) (h8 : s ≠ 8) :
    (univ.image fun τ : Turn => turnSupport τ s).card = 20 := by
  have hf : (fun τ : Turn => turnSupport τ s) = keySet ∘ turnKey := by
    funext τ
    exact turnSupport_eq_keySet τ s h4 h7 h8
  rw [hf, ← Finset.image_image, image_turnKey,
    Finset.card_image_of_injOn (fun q hq q' hq' h =>
      keySet_injOn q (Finset.mem_coe.1 hq) q' (Finset.mem_coe.1 hq') h), card_turnKeys]

/-- **Each of the twenty sets is given by sixteen turns.** -/
theorem card_turnSupport_fibre (s : ℚ) (h4 : s ≠ 4) (h7 : s ≠ 7) (h8 : s ≠ 8) (τ : Turn) :
    (univ.filter fun τ' : Turn => turnSupport τ' s = turnSupport τ s).card = 16 := by
  have e : (univ.filter fun τ' : Turn => turnSupport τ' s = turnSupport τ s) =
      univ.filter fun τ' : Turn => turnKey τ' = turnKey τ := by
    apply Finset.filter_congr
    intro τ' _
    rw [turnSupport_eq_keySet τ' s h4 h7 h8, turnSupport_eq_keySet τ s h4 h7 h8]
    exact ⟨keySet_injOn _ (turnKey_mem τ') _ (turnKey_mem τ), fun h => by rw [h]⟩
  rw [e]
  exact card_turnKey_fibre _ (turnKey_mem τ)

/-! ## 4. The ten pair states together -/

/-- The ten pair states of `o`: the points two lines away. -/
def pairStates (o : Vtx) : Finset Vtx := univ.filter fun F => (shiftBy o F).1.card = 2

theorem card_pairStates : ∀ o : Vtx, (pairStates o).card = 10 := by
  decide +kernel

theorem image_pairStates (o : Vtx) : (pairStates vEmpty).image (shiftBy o) = pairStates o := by
  ext F
  simp only [Finset.mem_image, pairStates, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨F', hF, rfl⟩
    rw [shiftBy_shiftBy]
    rwa [shiftBy_origin] at hF
  · intro hF
    exact ⟨shiftBy o F, by rwa [shiftBy_origin], shiftBy_shiftBy o F⟩

/-- The sums over the ten pair states of `b²`, of `b · A b` and of `(A b)²` at a point. -/
def tenSums (o x : Vtx) : ℤ × ℤ × ℤ :=
  (∑ F ∈ pairStates o, bInt o F x ^ 2, ∑ F ∈ pairStates o, bInt o F x * abInt o F x,
    ∑ F ∈ pairStates o, abInt o F x ^ 2)

set_option maxHeartbeats 10000000 in
theorem tenSums_origin : ∀ x : Vtx, tenSums vEmpty x =
    if x = vEmpty then (10, 0, 0) else if G.Adj x vEmpty then (0, 0, 6) else (1, 0, 3) := by
  decide +kernel

theorem sum_pairStates_shiftBy (o y : Vtx) (f : Vtx → Vtx → Vtx → ℤ)
    (hf : ∀ o' F x, f (shiftBy o o') (shiftBy o F) (shiftBy o x) = f o' F x) :
    ∑ F ∈ pairStates o, f o F (shiftBy o y) = ∑ F ∈ pairStates vEmpty, f vEmpty F y := by
  rw [← image_pairStates o, Finset.sum_image (fun a _ b _ h => shiftBy_injective o h)]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h1 := hf vEmpty F y
  rw [shiftBy_vEmpty] at h1
  exact h1

theorem bInt_shiftBy (o o' F x : Vtx) : bInt (shiftBy o o') (shiftBy o F) (shiftBy o x) = bInt o' F x := by
  simp only [bInt, (shiftBy_injective o).eq_iff]

theorem abInt_shiftBy (o o' F x : Vtx) :
    abInt (shiftBy o o') (shiftBy o F) (shiftBy o x) = abInt o' F x := by
  simp only [abInt, adj_shiftBy]

theorem tenSums_shiftBy (o y : Vtx) : tenSums o (shiftBy o y) = tenSums vEmpty y := by
  have h1 := sum_pairStates_shiftBy o y (fun o F x => bInt o F x ^ 2)
    (fun o' F x => by simp only [bInt_shiftBy])
  have h2 := sum_pairStates_shiftBy o y (fun o F x => bInt o F x * abInt o F x)
    (fun o' F x => by simp only [bInt_shiftBy, abInt_shiftBy])
  have h3 := sum_pairStates_shiftBy o y (fun o F x => abInt o F x ^ 2)
    (fun o' F x => by simp only [abInt_shiftBy])
  simp only [tenSums, h1, h2, h3]

theorem tenSums_eq (o x : Vtx) : tenSums o x =
    if x = o then (10, 0, 0) else if G.Adj x o then (0, 0, 6) else (1, 0, 3) := by
  have h := tenSums_shiftBy o (shiftBy o x)
  rw [shiftBy_shiftBy] at h
  rw [h, tenSums_origin]
  have e1 : (shiftBy o x = vEmpty) ↔ (x = o) := by
    rw [← shiftBy_self o]
    exact (shiftBy_injective o).eq_iff
  have e2 : G.Adj (shiftBy o x) vEmpty ↔ G.Adj x o := by
    rw [← shiftBy_self o]
    exact adj_shiftBy o x o
  simp only [e1, e2]

/-- **The ten pair states together**: summed over the ten sources at one point, the squared numerators of
the responses are `10 (7 - s)²` at the point, `6` at each of its five neighbours and `(7 - s)² + 3` at each
of the ten pair states. -/
theorem ten_sum_squares (o x : Vtx) (s : ℚ) :
    ∑ F ∈ pairStates o, responseNum o F s x ^ 2 =
      if x = o then 10 * (7 - s) ^ 2 else if G.Adj x o then 6 else (7 - s) ^ 2 + 3 := by
  have e : ∀ F, responseNum o F s x ^ 2 = (7 - s) ^ 2 * (bInt o F x : ℚ) ^ 2 +
      2 * (7 - s) * ((bInt o F x : ℚ) * (abInt o F x : ℚ)) + (abInt o F x : ℚ) ^ 2 := by
    intro F
    rw [responseNum_apply]
    ring
  rw [Finset.sum_congr rfl fun F _ => e F, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hv := tenSums_eq o x
  simp only [tenSums] at hv
  split_ifs at hv ⊢ with c1 c2
  · simp only [Prod.mk.injEq] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have q1 : ∑ F ∈ pairStates o, (bInt o F x : ℚ) ^ 2 = 10 := by exact_mod_cast h1
    have q2 : ∑ F ∈ pairStates o, (bInt o F x : ℚ) * (abInt o F x : ℚ) = 0 := by exact_mod_cast h2
    have q3 : ∑ F ∈ pairStates o, (abInt o F x : ℚ) ^ 2 = 0 := by exact_mod_cast h3
    rw [q1, q2, q3]
    ring
  · simp only [Prod.mk.injEq] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have q1 : ∑ F ∈ pairStates o, (bInt o F x : ℚ) ^ 2 = 0 := by exact_mod_cast h1
    have q2 : ∑ F ∈ pairStates o, (bInt o F x : ℚ) * (abInt o F x : ℚ) = 0 := by exact_mod_cast h2
    have q3 : ∑ F ∈ pairStates o, (abInt o F x : ℚ) ^ 2 = 6 := by exact_mod_cast h3
    rw [q1, q2, q3]
    ring
  · simp only [Prod.mk.injEq] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have q1 : ∑ F ∈ pairStates o, (bInt o F x : ℚ) ^ 2 = 1 := by exact_mod_cast h1
    have q2 : ∑ F ∈ pairStates o, (bInt o F x : ℚ) * (abInt o F x : ℚ) = 0 := by exact_mod_cast h2
    have q3 : ∑ F ∈ pairStates o, (abInt o F x : ℚ) ^ 2 = 3 := by exact_mod_cast h3
    rw [q1, q2, q3]
    ring

/-- The same for the responses themselves: the common factor `((4 - s)(8 - s))⁻²`. -/
theorem ten_sum_squares_response (o x : Vtx) (s : ℚ) :
    ∑ F ∈ pairStates o, responseVec o F s x ^ 2 = ((4 - s) * (8 - s))⁻¹ ^ 2 *
      (if x = o then 10 * (7 - s) ^ 2 else if G.Adj x o then 6 else (7 - s) ^ 2 + 3) := by
  rw [← ten_sum_squares o x s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [responseVec, Pi.smul_apply, smul_eq_mul]
  ring

/-- The inverse of `L` on the vectors that add up to zero, zero on the constants:
`L⁺ = (7 + A)/32 - (3/128) J`. -/
def lapInv : Matrix Vtx Vtx ℚ :=
  (1 / 32 : ℚ) • ((7 : ℚ) • (1 : Matrix Vtx Vtx ℚ) + G.adjMatrix ℚ) -
    (3 / 128 : ℚ) • Matrix.of fun _ _ => (1 : ℚ)

theorem lapInv_mulVec (v : Vtx → ℚ) (hv : ∑ x, v x = 0) :
    lapInv.mulVec v = (1 / 32 : ℚ) • ((7 : ℚ) • v + (G.adjMatrix ℚ).mulVec v) := by
  have hJ : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Vtx Vtx ℚ).mulVec v = 0 := by
    funext x
    simp only [mulVec_apply_eq, Matrix.of_apply, one_mul, hv, Pi.zero_apply]
  simp only [lapInv, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hJ,
    smul_zero, sub_zero]

theorem sum_lapInv_mulVec (v : Vtx → ℚ) (hv : ∑ x, v x = 0) : ∑ x, lapInv.mulVec v x = 0 := by
  rw [lapInv_mulVec v hv]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_mulVec_adj, hv, mul_zero, add_zero]

/-- `L L⁺ v = v` on the vectors that add up to zero. -/
theorem laplacian_lapInv (v : Vtx → ℚ) (hv : ∑ x, v x = 0) :
    laplacian.mulVec (lapInv.mulVec v) = v := by
  have h := Source.resolvent_sum_zero v hv 0
  simp only [zero_smul, sub_zero] at h
  rw [lapInv_mulVec v hv, Matrix.mulVec_smul, h, smul_smul]
  norm_num

/-- `L⁺ L v = v` on the vectors that add up to zero. -/
theorem lapInv_laplacian (v : Vtx → ℚ) (hv : ∑ x, v x = 0) :
    lapInv.mulVec (laplacian.mulVec v) = v := by
  have h1 : ∑ x, laplacian.mulVec v x = 0 := sum_laplacian_mulVec v
  have h2 := laplacian_lapInv (laplacian.mulVec v) h1
  have hsum : ∑ x, (lapInv.mulVec (laplacian.mulVec v) - v) x = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_lapInv_mulVec _ h1, hv, sub_self]
  have h0 : (laplacian - (0 : ℚ) • (1 : Matrix Vtx Vtx ℚ)).mulVec
      (lapInv.mulVec (laplacian.mulVec v) - v) = 0 := by
    rw [zero_smul, sub_zero, Matrix.mulVec_sub, h2, sub_self]
  exact sub_eq_zero.1 (shifted_eq_zero 0 (by norm_num) (by norm_num) _ hsum h0)

/-- `L⁺` vanishes on the constants. -/
theorem lapInv_const : lapInv.mulVec (fun _ => 1) = 0 := by
  funext x
  have hJ : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Vtx Vtx ℚ).mulVec (fun _ => 1) x = 16 := by
    rw [mulVec_apply_eq]
    simp only [Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, card_vertices]
    norm_num
  have hA : (G.adjMatrix ℚ).mulVec (fun _ => 1) x = 5 := by
    rw [mulVec_apply_eq]
    simp only [mul_one]
    exact adj_row_sum x
  simp only [lapInv, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hJ, hA, Pi.zero_apply]
  norm_num

theorem pair_values : ∀ o F : Vtx, F ∈ pairStates o →
    bInt o F F = 1 ∧ bInt o F o = -1 ∧ abInt o F F = 0 ∧ abInt o F o = 0 := by
  decide +kernel

/-- Each pair state reads `b_F · L⁺ b_F = 7/16`. -/
theorem reading_pair (o F : Vtx) (hF : F ∈ pairStates o) :
    pairSource o F ⬝ᵥ lapInv.mulVec (pairSource o F) = 7 / 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := pair_values o F hF
  rw [lapInv_mulVec _ (sum_pairSource o F), pairSource_dotProduct]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pairSource_apply, adj_pairSource_apply, h1, h2,
    h3, h4]
  norm_num

/-- **The ten together read `∑_F b_F · L⁺ b_F = 35/8`.** -/
theorem ten_readings (o : Vtx) :
    ∑ F ∈ pairStates o, pairSource o F ⬝ᵥ lapInv.mulVec (pairSource o F) = 35 / 8 := by
  rw [Finset.sum_congr rfl fun F hF => reading_pair o F hF, Finset.sum_const, card_pairStates o]
  norm_num

/-- `35/8 = 10 · (7/16)`, with `7/16 = response 0` the library's reading (`Source.readings_at_zero`). -/
theorem ten_readings_response (o : Vtx) :
    ((∑ F ∈ pairStates o, pairSource o F ⬝ᵥ lapInv.mulVec (pairSource o F) : ℚ) : ℝ) =
      10 * response 0 ∧ 10 * response 0 = 35 / 8 := by
  rw [ten_readings o, Source.readings_at_zero.1]
  norm_num

/-! ## 5. The closed word through every turn -/

/-- **The closed word**: its 320 lines, in order (read cyclically). -/
def polygon : List (Fin 5) :=
  [4, 1, 3, 2, 0, 1, 0, 2, 1, 3, 4, 0, 1, 0, 2, 4, 1, 2, 0, 2, 0, 4, 0, 4, 0, 3, 4, 2, 4, 2, 1, 0,
   2, 0, 3, 4, 0, 3, 1, 0, 3, 4, 0, 3, 1, 4, 1, 3, 0, 3, 1, 0, 1, 2, 0, 3, 4, 2, 1, 4, 2, 3, 0, 3,
   4, 1, 3, 0, 2, 4, 3, 1, 2, 1, 3, 4, 2, 0, 2, 3, 0, 2, 4, 1, 4, 0, 1, 0, 4, 2, 3, 0, 1, 2, 4, 3,
   1, 2, 4, 2, 4, 3, 2, 0, 1, 2, 0, 4, 3, 2, 1, 4, 2, 3, 0, 4, 2, 3, 2, 0, 3, 4, 3, 2, 3, 1, 3, 0,
   2, 4, 3, 4, 3, 1, 0, 1, 0, 2, 3, 1, 2, 3, 0, 4, 1, 4, 0, 3, 0, 2, 1, 0, 4, 1, 3, 4, 0, 1, 4, 0,
   3, 2, 1, 2, 1, 3, 1, 0, 2, 3, 0, 3, 2, 0, 1, 0, 1, 4, 2, 3, 1, 0, 3, 4, 0, 4, 2, 0, 2, 4, 2, 3,
   0, 4, 3, 4, 2, 3, 4, 3, 2, 1, 4, 0, 3, 1, 3, 2, 0, 1, 3, 2, 0, 1, 2, 1, 0, 1, 0, 1, 3, 1, 4, 1,
   4, 1, 3, 0, 4, 0, 4, 3, 4, 0, 2, 3, 0, 3, 1, 4, 1, 3, 2, 0, 2, 0, 4, 1, 2, 1, 2, 1, 4, 1, 0, 2,
   0, 3, 2, 4, 3, 4, 3, 4, 1, 2, 1, 4, 3, 1, 4, 1, 3, 1, 2, 3, 0, 4, 2, 1, 3, 2, 4, 0, 4, 1, 4, 0,
   4, 2, 4, 2, 4, 1, 2, 4, 3, 0, 1, 0, 1, 2, 4, 3, 0, 2, 1, 3, 2, 3, 1, 2, 3, 2, 1, 4, 3, 2, 4, 0]

/-- The line of step `n` (the steps are counted from `0`). -/
def lineAt (n : ℕ) : Fin 5 := polygon.getD n 0

/-- The line of the step before step `i`, around the end. -/
def lineBefore (i : Fin 320) : Fin 5 := lineAt ((i.val + 319) % 320)

theorem polygon_length : polygon.length = 320 := by
  decide +kernel

/-- **No line twice in succession**, also around the end. -/
theorem polygon_no_repeat : ∀ i : Fin 320, lineAt ((i.val + 1) % 320) ≠ lineAt i.val := by
  decide +kernel

theorem lineAt_ne_lineBefore : ∀ i : Fin 320, lineAt i.val ≠ lineBefore i := by
  decide +kernel

theorem lineBefore_succ : ∀ i : Fin 320, lineBefore (i + 1) = lineAt i.val := by
  decide +kernel

/-- The point after the first `n` steps from the origin. -/
def pointAt (n : ℕ) : Vtx := Propagation.walkEnd vEmpty (polygon.take n)

/-- The position after the first `n` steps: the alternating count of the first `n` lines. -/
def positionAt (n : ℕ) : Fin 5 → ℤ := Propagation.altCount (polygon.take n)

/-- The turn at step `i`: the arrival at its point along the line before, the departure along its line. -/
def turnAt (i : Fin 320) : Turn := ⟨((pointAt i.val, lineBefore i), lineAt i.val), lineAt_ne_lineBefore i⟩

set_option maxHeartbeats 10000000 in
theorem polygon_take_succ : ∀ n, n < 320 → polygon.take (n + 1) = polygon.take n ++ [lineAt n] := by
  decide +kernel

theorem polygon_take_length : polygon.take 320 = polygon := by
  decide +kernel

/-- **The position along the word**: a step along `t` from the sheet of parity `n` adds `(-1)^n e_t`. -/
theorem positionAt_step (n : ℕ) (hn : n < 320) :
    positionAt (n + 1) = positionAt n + (-1 : ℤ) ^ n • Pi.single (lineAt n) 1 := by
  have hl : (polygon.take n).length = n := by
    rw [List.length_take, polygon_length]
    omega
  simp only [positionAt]
  rw [polygon_take_succ n hn, Propagation.altCount_append, hl, Propagation.altCount_cons,
    Propagation.altCount_nil, sub_zero]

theorem positionAt_succ (n : ℕ) (hn : n < 320) :
    positionAt (n + 1) = Propagation.nbr (lineAt n) (positionAt n) := by
  simp only [positionAt]
  rw [polygon_take_succ n hn, Propagation.altCount_append_single_eq_nbr]

theorem pointAt_succ (n : ℕ) (hn : n < 320) : pointAt (n + 1) = step (pointAt n) (lineAt n) := by
  simp only [pointAt]
  rw [polygon_take_succ n hn, Propagation.walkEnd_append_single]

set_option maxHeartbeats 2000000 in
/-- The positions of the polygon, step by step, `y_0, …, y_320`, as integer tuples (checked against the
steps below). -/
def positionData : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (0, -1, 0, 0, 1), (0, -1, 0, 1, 1), (0, -1, -1, 1, 1),
   (1, -1, -1, 1, 1), (1, -2, -1, 1, 1), (2, -2, -1, 1, 1), (2, -2, -2, 1, 1), (2, -1, -2, 1, 1),
   (2, -1, -2, 0, 1), (2, -1, -2, 0, 2), (1, -1, -2, 0, 2), (1, 0, -2, 0, 2), (0, 0, -2, 0, 2),
   (0, 0, -1, 0, 2), (0, 0, -1, 0, 1), (0, 1, -1, 0, 1), (0, 1, -2, 0, 1), (1, 1, -2, 0, 1),
   (1, 1, -3, 0, 1), (2, 1, -3, 0, 1), (2, 1, -3, 0, 0), (3, 1, -3, 0, 0), (3, 1, -3, 0, -1),
   (4, 1, -3, 0, -1), (4, 1, -3, -1, -1), (4, 1, -3, -1, 0), (4, 1, -4, -1, 0), (4, 1, -4, -1, 1),
   (4, 1, -5, -1, 1), (4, 2, -5, -1, 1), (3, 2, -5, -1, 1), (3, 2, -4, -1, 1), (2, 2, -4, -1, 1),
   (2, 2, -4, 0, 1), (2, 2, -4, 0, 0), (3, 2, -4, 0, 0), (3, 2, -4, -1, 0), (3, 3, -4, -1, 0),
   (2, 3, -4, -1, 0), (2, 3, -4, 0, 0), (2, 3, -4, 0, -1), (3, 3, -4, 0, -1), (3, 3, -4, -1, -1),
   (3, 4, -4, -1, -1), (3, 4, -4, -1, -2), (3, 5, -4, -1, -2), (3, 5, -4, -2, -2),
   (4, 5, -4, -2, -2), (4, 5, -4, -3, -2), (4, 6, -4, -3, -2), (3, 6, -4, -3, -2),
   (3, 7, -4, -3, -2), (3, 7, -5, -3, -2), (4, 7, -5, -3, -2), (4, 7, -5, -4, -2),
   (4, 7, -5, -4, -1), (4, 7, -6, -4, -1), (4, 8, -6, -4, -1), (4, 8, -6, -4, -2),
   (4, 8, -5, -4, -2), (4, 8, -5, -5, -2), (5, 8, -5, -5, -2), (5, 8, -5, -6, -2),
   (5, 8, -5, -6, -1), (5, 7, -5, -6, -1), (5, 7, -5, -5, -1), (4, 7, -5, -5, -1),
   (4, 7, -4, -5, -1), (4, 7, -4, -5, -2), (4, 7, -4, -4, -2), (4, 6, -4, -4, -2),
   (4, 6, -3, -4, -2), (4, 5, -3, -4, -2), (4, 5, -3, -3, -2), (4, 5, -3, -3, -3),
   (4, 5, -2, -3, -3), (3, 5, -2, -3, -3), (3, 5, -1, -3, -3), (3, 5, -1, -4, -3),
   (4, 5, -1, -4, -3), (4, 5, -2, -4, -3), (4, 5, -2, -4, -2), (4, 4, -2, -4, -2),
   (4, 4, -2, -4, -1), (3, 4, -2, -4, -1), (3, 5, -2, -4, -1), (2, 5, -2, -4, -1),
   (2, 5, -2, -4, 0), (2, 5, -3, -4, 0), (2, 5, -3, -3, 0), (1, 5, -3, -3, 0), (1, 6, -3, -3, 0),
   (1, 6, -4, -3, 0), (1, 6, -4, -3, 1), (1, 6, -4, -4, 1), (1, 7, -4, -4, 1), (1, 7, -5, -4, 1),
   (1, 7, -5, -4, 2), (1, 7, -6, -4, 2), (1, 7, -6, -4, 3), (1, 7, -6, -5, 3), (1, 7, -5, -5, 3),
   (0, 7, -5, -5, 3), (0, 8, -5, -5, 3), (0, 8, -6, -5, 3), (1, 8, -6, -5, 3), (1, 8, -6, -5, 2),
   (1, 8, -6, -4, 2), (1, 8, -7, -4, 2), (1, 9, -7, -4, 2), (1, 9, -7, -4, 1), (1, 9, -6, -4, 1),
   (1, 9, -6, -5, 1), (2, 9, -6, -5, 1), (2, 9, -6, -5, 0), (2, 9, -5, -5, 0), (2, 9, -5, -6, 0),
   (2, 9, -4, -6, 0), (1, 9, -4, -6, 0), (1, 9, -4, -5, 0), (1, 9, -4, -5, -1), (1, 9, -4, -4, -1),
   (1, 9, -5, -4, -1), (1, 9, -5, -3, -1), (1, 8, -5, -3, -1), (1, 8, -5, -2, -1),
   (0, 8, -5, -2, -1), (0, 8, -4, -2, -1), (0, 8, -4, -2, -2), (0, 8, -4, -1, -2),
   (0, 8, -4, -1, -3), (0, 8, -4, 0, -3), (0, 7, -4, 0, -3), (1, 7, -4, 0, -3), (1, 6, -4, 0, -3),
   (2, 6, -4, 0, -3), (2, 6, -5, 0, -3), (2, 6, -5, 1, -3), (2, 5, -5, 1, -3), (2, 5, -4, 1, -3),
   (2, 5, -4, 0, -3), (3, 5, -4, 0, -3), (3, 5, -4, 0, -4), (3, 6, -4, 0, -4), (3, 6, -4, 0, -5),
   (4, 6, -4, 0, -5), (4, 6, -4, -1, -5), (5, 6, -4, -1, -5), (5, 6, -5, -1, -5),
   (5, 7, -5, -1, -5), (4, 7, -5, -1, -5), (4, 7, -5, -1, -4), (4, 6, -5, -1, -4),
   (4, 6, -5, 0, -4), (4, 6, -5, 0, -5), (5, 6, -5, 0, -5), (5, 5, -5, 0, -5), (5, 5, -5, 0, -4),
   (4, 5, -5, 0, -4), (4, 5, -5, 1, -4), (4, 5, -6, 1, -4), (4, 6, -6, 1, -4), (4, 6, -7, 1, -4),
   (4, 7, -7, 1, -4), (4, 7, -7, 0, -4), (4, 8, -7, 0, -4), (3, 8, -7, 0, -4), (3, 8, -6, 0, -4),
   (3, 8, -6, -1, -4), (4, 8, -6, -1, -4), (4, 8, -6, -2, -4), (4, 8, -5, -2, -4),
   (3, 8, -5, -2, -4), (3, 9, -5, -2, -4), (2, 9, -5, -2, -4), (2, 10, -5, -2, -4),
   (2, 10, -5, -2, -5), (2, 10, -4, -2, -5), (2, 10, -4, -3, -5), (2, 11, -4, -3, -5),
   (1, 11, -4, -3, -5), (1, 11, -4, -2, -5), (1, 11, -4, -2, -6), (2, 11, -4, -2, -6),
   (2, 11, -4, -2, -7), (2, 11, -3, -2, -7), (1, 11, -3, -2, -7), (1, 11, -2, -2, -7),
   (1, 11, -2, -2, -8), (1, 11, -1, -2, -8), (1, 11, -1, -3, -8), (2, 11, -1, -3, -8),
   (2, 11, -1, -3, -9), (2, 11, -1, -2, -9), (2, 11, -1, -2, -10), (2, 11, 0, -2, -10),
   (2, 11, 0, -3, -10), (2, 11, 0, -3, -9), (2, 11, 0, -4, -9), (2, 11, 1, -4, -9),
   (2, 10, 1, -4, -9), (2, 10, 1, -4, -8), (1, 10, 1, -4, -8), (1, 10, 1, -3, -8),
   (1, 9, 1, -3, -8), (1, 9, 1, -2, -8), (1, 9, 0, -2, -8), (2, 9, 0, -2, -8), (2, 8, 0, -2, -8),
   (2, 8, 0, -1, -8), (2, 8, -1, -1, -8), (3, 8, -1, -1, -8), (3, 7, -1, -1, -8),
   (3, 7, 0, -1, -8), (3, 6, 0, -1, -8), (4, 6, 0, -1, -8), (4, 5, 0, -1, -8), (5, 5, 0, -1, -8),
   (5, 4, 0, -1, -8), (5, 4, 0, 0, -8), (5, 3, 0, 0, -8), (5, 3, 0, 0, -7), (5, 2, 0, 0, -7),
   (5, 2, 0, 0, -6), (5, 1, 0, 0, -6), (5, 1, 0, 1, -6), (4, 1, 0, 1, -6), (4, 1, 0, 1, -5),
   (3, 1, 0, 1, -5), (3, 1, 0, 1, -4), (3, 1, 0, 0, -4), (3, 1, 0, 0, -3), (2, 1, 0, 0, -3),
   (2, 1, 1, 0, -3), (2, 1, 1, -1, -3), (3, 1, 1, -1, -3), (3, 1, 1, -2, -3), (3, 2, 1, -2, -3),
   (3, 2, 1, -2, -4), (3, 3, 1, -2, -4), (3, 3, 1, -3, -4), (3, 3, 2, -3, -4), (2, 3, 2, -3, -4),
   (2, 3, 3, -3, -4), (1, 3, 3, -3, -4), (1, 3, 3, -3, -3), (1, 2, 3, -3, -3), (1, 2, 4, -3, -3),
   (1, 1, 4, -3, -3), (1, 1, 5, -3, -3), (1, 0, 5, -3, -3), (1, 0, 5, -3, -2), (1, -1, 5, -3, -2),
   (2, -1, 5, -3, -2), (2, -1, 4, -3, -2), (3, -1, 4, -3, -2), (3, -1, 4, -4, -2),
   (3, -1, 5, -4, -2), (3, -1, 5, -4, -3), (3, -1, 5, -3, -3), (3, -1, 5, -3, -4),
   (3, -1, 5, -2, -4), (3, -1, 5, -2, -5), (3, 0, 5, -2, -5), (3, 0, 4, -2, -5), (3, 1, 4, -2, -5),
   (3, 1, 4, -2, -6), (3, 1, 4, -1, -6), (3, 0, 4, -1, -6), (3, 0, 4, -1, -5), (3, -1, 4, -1, -5),
   (3, -1, 4, 0, -5), (3, -2, 4, 0, -5), (3, -2, 5, 0, -5), (3, -2, 5, -1, -5), (4, -2, 5, -1, -5),
   (4, -2, 5, -1, -6), (4, -2, 6, -1, -6), (4, -3, 6, -1, -6), (4, -3, 6, 0, -6),
   (4, -3, 5, 0, -6), (4, -3, 5, 0, -5), (3, -3, 5, 0, -5), (3, -3, 5, 0, -4), (3, -4, 5, 0, -4),
   (3, -4, 5, 0, -3), (2, -4, 5, 0, -3), (2, -4, 5, 0, -2), (2, -4, 4, 0, -2), (2, -4, 4, 0, -1),
   (2, -4, 3, 0, -1), (2, -4, 3, 0, 0), (2, -5, 3, 0, 0), (2, -5, 4, 0, 0), (2, -5, 4, 0, -1),
   (2, -5, 4, 1, -1), (1, -5, 4, 1, -1), (1, -4, 4, 1, -1), (0, -4, 4, 1, -1), (0, -3, 4, 1, -1),
   (0, -3, 3, 1, -1), (0, -3, 3, 1, 0), (0, -3, 3, 0, 0), (1, -3, 3, 0, 0), (1, -3, 2, 0, 0),
   (1, -2, 2, 0, 0), (1, -2, 2, -1, 0), (1, -2, 3, -1, 0), (1, -2, 3, -2, 0), (1, -1, 3, -2, 0),
   (1, -1, 2, -2, 0), (1, -1, 2, -1, 0), (1, -1, 1, -1, 0), (1, 0, 1, -1, 0), (1, 0, 1, -1, -1),
   (1, 0, 1, 0, -1), (1, 0, 0, 0, -1), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0)]

/-- An integer tuple as a vector on the five lines. -/
def tupleToFun (p : ℤ × ℤ × ℤ × ℤ × ℤ) : Fin 5 → ℤ := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]

/-- The positions of the polygon as vectors on the five lines. -/
def positionTable : List (Fin 5 → ℤ) := positionData.map tupleToFun

set_option maxHeartbeats 10000000 in
theorem positionTable_step : ∀ n, n < 320 →
    positionTable.getD (n + 1) 0 = Propagation.nbr (lineAt n) (positionTable.getD n 0) := by
  decide +kernel

theorem positionTable_zero : positionTable.getD 0 0 = 0 := by
  decide +kernel

theorem positionTable_last : positionTable.getD 320 0 = 0 := by
  decide +kernel

theorem positionAt_eq_table : ∀ n, n ≤ 320 → positionAt n = positionTable.getD n 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [positionTable_zero]
    rfl
  | succ n ih =>
    intro hn
    rw [positionAt_succ n (by omega), ih (by omega), positionTable_step n (by omega)]

/-- **The word closes in position** (the alternating count of the whole word vanishes), hence **on the two
sheets** (the sheet is the sum of the count) and **in the sixteen points**. -/
theorem polygon_closes :
    Propagation.altCount polygon = 0 ∧ (∑ j, Propagation.altCount polygon j = 0) ∧
      Propagation.walkEnd vEmpty polygon = vEmpty := by
  have h0 : Propagation.altCount polygon = 0 := by
    have h := positionAt_eq_table 320 le_rfl
    rw [positionAt, polygon_take_length, positionTable_last] at h
    exact h
  refine ⟨h0, by simp [h0], ?_⟩
  apply Subtype.ext
  rw [Propagation.walkEnd_eq, h0]
  decide +kernel

theorem positionAt_last : positionAt 320 = positionAt 0 := by
  rw [positionAt_eq_table 320 le_rfl, positionAt_eq_table 0 (by norm_num), positionTable_last,
    positionTable_zero]

theorem pointAt_last : pointAt 320 = pointAt 0 := by
  rw [pointAt, polygon_take_length, polygon_closes.2.2]
  rfl

/-- The first index at which an element occurs in a list (the length if it does not occur). -/
def firstIndex {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | b :: l => if a = b then 0 else firstIndex a l + 1

set_option maxHeartbeats 20000000 in
theorem positionTable_first : ∀ n : Fin 320, firstIndex (positionTable.getD n.val 0) positionTable = n.val := by
  decide +kernel

/-- **The 320 positions of the polygon are distinct.** -/
theorem positionAt_injective : ∀ i j : Fin 320, positionAt i.val = positionAt j.val → i = j := by
  intro i j h
  rw [positionAt_eq_table i.val i.isLt.le, positionAt_eq_table j.val j.isLt.le] at h
  have h1 := positionTable_first i
  rw [h, positionTable_first j] at h1
  exact Fin.ext h1.symm

/-- The point is read off the position. -/
theorem pointAt_val (n : ℕ) (hn : n ≤ 320) :
    (pointAt n).1 = Propagation.endOfCount ∅ (positionTable.getD n 0) := by
  rw [pointAt, Propagation.walkEnd_eq, ← positionAt_eq_table n hn]
  rfl

/-- The binary number of a set of lines. -/
def setCode (S : Finset (Fin 5)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

/-- The number of a turn: `25 ·` (its point) `+ 5 ·` (its line of arrival) `+` (its line of departure). -/
def turnCode (τ : Turn) : ℕ := 25 * setCode τ.1.1.1.1 + 5 * (τ.1.1.2 : ℕ) + (τ.1.2 : ℕ)

/-- The numbers of the turns of the 320 steps (checked against the steps below). -/
def turnCodeTable : List ℕ :=
  [4, 396, 458, 142, 760, 1, 730, 77, 611, 133, 469, 745, 76, 755, 2, 689, 521, 232, 460, 302, 585,
   229, 170, 604, 595, 228, 769, 447, 264, 147, 761, 80, 727, 160, 603, 394, 20, 753, 241, 505,
   253, 744, 470, 303, 691, 159, 246, 508, 90, 728, 266, 580, 226, 507, 385, 428, 169, 247, 461,
   384, 22, 688, 315, 453, 144, 271, 583, 15, 752, 139, 273, 741, 7, 686, 158, 444, 772, 135, 677,
   13, 590, 227, 464, 746, 9, 395, 426, 305, 454, 747, 163, 440, 376, 457, 239, 173, 441, 307, 589,
   622, 89, 323, 692, 10, 751, 82, 610, 154, 248, 767, 136, 609, 597, 313, 690, 129, 272, 438, 167,
   735, 78, 519, 698, 317, 588, 16, 733, 265, 502, 389, 23, 594, 623, 391, 455, 301, 430, 377, 513,
   91, 757, 138, 465, 304, 96, 759, 445, 378, 615, 152, 736, 5, 754, 446, 308, 694, 520, 251, 584,
   620, 153, 442, 261, 582, 311, 433, 166, 680, 127, 763, 240, 578, 17, 685, 126, 605, 151, 684,
   522, 388, 616, 130, 678, 319, 95, 729, 472, 235, 577, 314, 97, 613, 390, 429, 773, 244, 172,
   738, 269, 148, 467, 236, 509, 695, 128, 466, 383, 617, 85, 726, 8, 592, 310, 451, 382, 511, 230,
   576, 255, 501, 233, 766, 84, 321, 434, 771, 83, 515, 254, 145, 679, 523, 94, 320, 452, 238, 765,
   3, 591, 259, 146, 608, 392, 510, 252, 435, 379, 21, 732, 161, 682, 11, 734, 471, 380, 427, 260,
   503, 92, 614, 598, 19, 398, 619, 596, 257, 436, 309, 98, 516, 234, 171, 683, 316, 432, 263, 740,
   79, 322, 586, 258, 742, 164, 245, 579, 621, 134, 270, 504, 697, 14, 397, 514, 696, 157, 739,
   473, 140, 676, 155, 601, 132, 764, 448, 165, 602, 86, 758, 242, 463, 141, 607, 88, 517, 386,
   459, 748, 267, 439, 770]

set_option maxHeartbeats 10000000 in
theorem turnCodeTable_eq : ∀ n : Fin 320, turnCodeTable.getD n.val 0 =
    25 * setCode (Propagation.endOfCount ∅ (positionTable.getD n.val 0)) + 5 * (lineBefore n : ℕ) +
      (lineAt n.val : ℕ) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem turnCodeTable_first : ∀ n : Fin 320, firstIndex (turnCodeTable.getD n.val 0) turnCodeTable = n.val := by
  decide +kernel

theorem turnCode_turnAt (i : Fin 320) : turnCode (turnAt i) = turnCodeTable.getD i.val 0 := by
  rw [turnCodeTable_eq i, turnCode]
  simp only [turnAt]
  rw [pointAt_val i.val i.isLt.le]

theorem turnAt_injective : Function.Injective turnAt := by
  intro i j h
  have hc := congrArg turnCode h
  rw [turnCode_turnAt, turnCode_turnAt] at hc
  have h1 := turnCodeTable_first i
  rw [hc, turnCodeTable_first j] at h1
  exact Fin.ext h1.symm

/-- **Every one of the 320 turns occurs at exactly one step of the polygon.** -/
theorem turnAt_bijective : Function.Bijective turnAt :=
  (Fintype.bijective_iff_injective_and_card turnAt).2
    ⟨turnAt_injective, by rw [Fintype.card_fin, card_turn]⟩

/-- Each turn (a point, the line of arrival, a different line of departure) occurs at exactly one step. -/
theorem turn_occurs_once (τ : Turn) : ∃! i : Fin 320, turnAt i = τ :=
  turnAt_bijective.existsUnique τ

/-- The library's sign of a step, listed by the number of its point (five lines each; zero at the odd
numbers, which are no points). -/
def signTable : List ℤ :=
  [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1,
   -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 0, 0, 0,
   0, 0, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1, 1,
   1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1,
   -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 1, -1,
   -1, 1, -1, -1, -1, 1, -1, 1, 0, 0, 0, 0, 0]

/-- The sign of the step along `t` from the point of number `c`, read off `signTable`. -/
def signCode (c : ℕ) (t : Fin 5) : ℤ := signTable.getD (5 * c + t) 0

set_option maxHeartbeats 20000000 in
theorem sign_eq_signCode : ∀ (x : Vtx) (t : Fin 5), Transport.sign x t = signCode (setCode x.1) t := by
  decide +kernel

/-- **The product of the signs of the 320 steps is `+1`** (the library's signs, `Transport.sign`). -/
theorem polygon_sign : ∏ i : Fin 320, Transport.sign (pointAt i.val) (lineAt i.val) = 1 := by
  have e : ∀ i : Fin 320, Transport.sign (pointAt i.val) (lineAt i.val) =
      signCode (setCode (Propagation.endOfCount ∅ (positionTable.getD i.val 0))) (lineAt i.val) := by
    intro i
    rw [sign_eq_signCode, pointAt_val i.val i.isLt.le]
  rw [Finset.prod_congr rfl fun i _ => e i]
  decide +kernel

/-- The sign of a step in a second labelling: `(-1)^(t + #{a ∈ x : a < t} + [1 ∈ x] + [3 ∈ x])`. -/
def labelSign (x : Vtx) (t : Fin 5) : ℤ :=
  (-1) ^ ((t : ℕ) + (x.1.filter fun a => a < t).card + (if (1 : Fin 5) ∈ x.1 then 1 else 0) +
    (if (3 : Fin 5) ∈ x.1 then 1 else 0))

/-- A change of frame at the points: a sign at each of the sixteen points, listed by their numbers. -/
def frameTable : List ℤ :=
  [1, 0, 0, -1, 0, 1, -1, 0, 0, -1, 1, 0, -1, 0, 0, 1, 0, 1, -1, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0,
   -1, 1, 0]

/-- The sign of the change of frame at a point. -/
def frameSign (x : Vtx) : ℤ := frameTable.getD (setCode x.1) 0

/-- **The second labelling is minus the library's signs after a change of frame at the points**:
`σ(x, t) = -ε(x) ε(x △ t̄) σ'(x, t)`. (It is not a change of frame alone.) -/
theorem sign_eq_neg_frame : ∀ (x : Vtx) (t : Fin 5),
    Transport.sign x t = -(frameSign x * frameSign (step x t) * labelSign x t) := by
  decide +kernel

theorem frameSign_sq : ∀ x : Vtx, frameSign x * frameSign x = 1 := by
  decide +kernel

/-- The product of the signs `σ` of the steps of a word from the point `x`. -/
def wordSign (σ : Vtx → Fin 5 → ℤ) : Vtx → List (Fin 5) → ℤ
  | _, [] => 1
  | x, t :: w => σ x t * wordSign σ (step x t) w

theorem walkEnd_nil (x : Vtx) : Propagation.walkEnd x [] = x := rfl

theorem walkEnd_cons (x : Vtx) (t : Fin 5) (w : List (Fin 5)) :
    Propagation.walkEnd x (t :: w) = Propagation.walkEnd (step x t) w := rfl

/-- **Along any word the two signs differ by `(-1)^(length)` and the change of frame at its ends**; so on
every closed word of even length (every word that closes on the two sheets) the two products agree. -/
theorem wordSign_frame (x : Vtx) (w : List (Fin 5)) :
    wordSign Transport.sign x w = (-1) ^ w.length * frameSign x *
      frameSign (Propagation.walkEnd x w) * wordSign labelSign x w := by
  induction w generalizing x with
  | nil => simp only [wordSign, List.length_nil, pow_zero, one_mul, mul_one, walkEnd_nil, frameSign_sq]
  | cons t w ih =>
    simp only [wordSign, walkEnd_cons, List.length_cons, pow_succ]
    rw [ih (step x t), sign_eq_neg_frame]
    have h := frameSign_sq (step x t)
    linear_combination (-((-1 : ℤ) ^ w.length) * frameSign x * labelSign x t *
      frameSign (Propagation.walkEnd (step x t) w) * wordSign labelSign (step x t) w) * h

theorem wordSign_append_single (σ : Vtx → Fin 5 → ℤ) (x : Vtx) (l : List (Fin 5)) (t : Fin 5) :
    wordSign σ x (l ++ [t]) = wordSign σ x l * σ (Propagation.walkEnd x l) t := by
  induction l generalizing x with
  | nil => simp [wordSign, walkEnd_nil]
  | cons u l ih =>
    simp only [List.cons_append, wordSign, walkEnd_cons, ih]
    ring

theorem wordSign_prefix (σ : Vtx → Fin 5 → ℤ) : ∀ n, n ≤ 320 →
    wordSign σ vEmpty (polygon.take n) = ∏ i ∈ Finset.range n, σ (pointAt i) (lineAt i) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [wordSign]
  | succ n ih =>
    intro hn
    rw [polygon_take_succ n (by omega), wordSign_append_single, ih (by omega), Finset.prod_range_succ]
    rfl

theorem prod_eq_wordSign (σ : Vtx → Fin 5 → ℤ) :
    ∏ i : Fin 320, σ (pointAt i.val) (lineAt i.val) = wordSign σ vEmpty polygon := by
  have h := Fin.prod_univ_eq_prod_range (fun i => σ (pointAt i) (lineAt i)) 320
  rw [h, ← wordSign_prefix σ 320 le_rfl, polygon_take_length]

/-- The signs of the second labelling also multiply to `+1` along the polygon (320 steps, closed). -/
theorem polygon_labelSign : ∏ i : Fin 320, labelSign (pointAt i.val) (lineAt i.val) = 1 := by
  have h := wordSign_frame vEmpty polygon
  rw [polygon_closes.2.2, ← prod_eq_wordSign, ← prod_eq_wordSign, polygon_sign, polygon_length] at h
  linear_combination -h - (∏ i : Fin 320, labelSign (pointAt i.val) (lineAt i.val)) * frameSign_sq vEmpty

/-- The turn at position `i` of a word `w` read cyclically from `x₀`, as an arrival and a departure. -/
def cyclicTurn (w : List (Fin 5)) (x₀ : Vtx) (i : ℕ) : Flag × Fin 5 :=
  ((Propagation.walkEnd x₀ (w.take i), w.getD ((i + w.length - 1) % w.length) 0), w.getD i 0)

/-- **No word of fewer than 320 steps holds every turn**: one step holds one turn. -/
theorem le_length_of_all_turns (w : List (Fin 5)) (x₀ : Vtx)
    (hw : ∀ τ : Turn, ∃ i < w.length, cyclicTurn w x₀ i = τ.1) : 320 ≤ w.length := by
  choose f hf using hw
  have hinj : Function.Injective fun τ : Turn => (⟨f τ, (hf τ).1⟩ : Fin w.length) := by
    intro τ τ' h
    simp only [Fin.mk.injEq] at h
    apply Subtype.ext
    rw [← (hf τ).2, ← (hf τ').2, h]
  have h := Fintype.card_le_of_injective _ hinj
  rwa [card_turn, Fintype.card_fin] at h

/-- The polygon holds every turn, read cyclically from the origin: 320 steps suffice. -/
theorem polygon_all_turns : ∀ τ : Turn, ∃ i < polygon.length, cyclicTurn polygon vEmpty i = τ.1 := by
  intro τ
  obtain ⟨i, hi⟩ := turnAt_bijective.2 τ
  refine ⟨i.val, by rw [polygon_length]; exact i.isLt, ?_⟩
  rw [← hi]
  have e : i.val + 320 - 1 = i.val + 319 := by omega
  simp only [cyclicTurn, turnAt, lineBefore, lineAt, pointAt, polygon_length, e]

/-- The translate of a turn by `o`: its point moved by `x ↦ x △ o`, its lines kept. -/
def turnShift (o : Vtx) (τ : Turn) : Turn := ⟨((shiftBy o τ.1.1.1, τ.1.1.2), τ.1.2), τ.2⟩

theorem turnShift_turnShift (o : Vtx) (τ : Turn) : turnShift o (turnShift o τ) = τ := by
  apply Subtype.ext
  simp only [turnShift, shiftBy_shiftBy, Prod.mk.eta]

theorem turnShift_bijective (o : Vtx) : Function.Bijective (turnShift o) :=
  Function.Involutive.bijective (turnShift_turnShift o)

theorem detections_self (i : Fin 320) :
    detections (lineAt i.val) (turnShift (pointAt i.val) (turnAt i)) = 0 := by
  rw [detections_eq]
  simp [turnShift, turnAt, shiftBy_self, vEmpty]

/-- **Between two occurrences of any turn of the polygon the detections add up to `1836`**: the turn at
step `i`, moved to the origin, is the reference turn leaving along its line; the other 319 steps, moved with
it, are all the other turns once. -/
theorem detections_between (i : Fin 320) :
    ∑ j ∈ univ.erase i, detections (lineAt i.val) (turnShift (pointAt i.val) (turnAt j)) = 1836 := by
  have hall : ∑ j : Fin 320, detections (lineAt i.val) (turnShift (pointAt i.val) (turnAt j)) = 1836 :=
    (Fintype.sum_bijective (fun j => turnShift (pointAt i.val) (turnAt j))
      ((turnShift_bijective _).comp turnAt_bijective) _ (fun τ => detections (lineAt i.val) τ)
      (fun _ => rfl)).trans (sum_detections (lineAt i.val))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), detections_self i, add_zero] at hall
  exact hall

/-! ## 6. The standing wave on the polygon -/

/-- The amplitude on the outgoing end of step `n`: `+1` on the first; then the sign of each step times the
amplitude before it. -/
def waveAmp : ℕ → ℤ
  | 0 => 1
  | n + 1 => Transport.sign (pointAt n) (lineAt n) * waveAmp n

theorem waveAmp_succ (n : ℕ) : waveAmp (n + 1) = Transport.sign (pointAt n) (lineAt n) * waveAmp n := rfl

/-- An end of a step of the polygon: the outgoing end (`false`) or the far end (`true`) of step `i`. -/
abbrev PolygonEnd : Type := Fin 320 × Bool

/-- The amplitude of an end: `a_i` on the outgoing end of step `i`, `-σ_i a_i` on its far end. -/
def endAmp (e : PolygonEnd) : ℤ :=
  if e.2 then -(Transport.sign (pointAt e.1.val) (lineAt e.1.val) * waveAmp e.1.val) else waveAmp e.1.val

/-- The step at whose start an end lies (the far end of the last step lies at the start of the first). -/
def endStep (e : PolygonEnd) : Fin 320 := if e.2 then e.1 + 1 else e.1

/-- The position of an end: the start of its step, or the start of the next step. -/
def endPosition (e : PolygonEnd) : Fin 5 → ℤ := positionAt (if e.2 then e.1.val + 1 else e.1.val)

/-- The arrival (point and line) on which an end lies. -/
def endFlag (e : PolygonEnd) : Flag := (pointAt (if e.2 then e.1.val + 1 else e.1.val), lineAt e.1.val)

theorem waveAmp_eq_prod (n : ℕ) :
    waveAmp n = ∏ i ∈ Finset.range n, Transport.sign (pointAt i) (lineAt i) := by
  induction n with
  | zero => simp [waveAmp]
  | succ n ih => rw [waveAmp_succ, ih, Finset.prod_range_succ, mul_comm]

/-- **The assignment closes**: after the 320 steps the amplitude is again `+1`. -/
theorem wave_closes : waveAmp 320 = waveAmp 0 := by
  have h := Fin.prod_univ_eq_prod_range (fun i => Transport.sign (pointAt i) (lineAt i)) 320
  rw [waveAmp_eq_prod, ← h, polygon_sign]
  all_goals rfl

theorem waveAmp_sq (n : ℕ) : waveAmp n * waveAmp n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := Transport.sign_mul_self (pointAt n) (lineAt n)
    rw [waveAmp_succ]
    linear_combination (waveAmp n * waveAmp n) * h + ih

theorem endAmp_sq (e : PolygonEnd) : endAmp e ^ 2 = 1 := by
  have h1 := waveAmp_sq e.1.val
  have h2 := Transport.sign_mul_self (pointAt e.1.val) (lineAt e.1.val)
  unfold endAmp
  split_ifs
  · linear_combination (waveAmp e.1.val * waveAmp e.1.val) * h2 + h1
  · linear_combination h1

/-- **Squared norm `640`.** -/
theorem wave_norm : ∑ e : PolygonEnd, endAmp e ^ 2 = 640 := by
  rw [Finset.sum_congr rfl fun e _ => endAmp_sq e]
  decide +kernel

theorem fin_succ_val : ∀ i : Fin 320, (i + 1 : Fin 320).val = if i.val = 319 then 0 else i.val + 1 := by
  decide +kernel

theorem fin_pred_val : ∀ i : Fin 320, (i - 1 : Fin 320).val = if i.val = 0 then 319 else i.val - 1 := by
  decide +kernel

theorem endPosition_eq (e : PolygonEnd) : endPosition e = positionAt (endStep e).val := by
  rcases e with ⟨j, b⟩
  cases b
  · rfl
  · show positionAt (j.val + 1) = positionAt (j + 1 : Fin 320).val
    rw [fin_succ_val j]
    split_ifs with h
    · rw [h]
      exact positionAt_last
    · rfl

theorem endStep_eq_iff (e : PolygonEnd) (i : Fin 320) :
    endStep e = i ↔ e = (i, false) ∨ e = (i - 1, true) := by
  rcases e with ⟨j, b⟩
  cases b
  · simp [endStep]
  · simp only [endStep, ite_true, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or, and_true]
    exact (eq_sub_iff_add_eq).symm

theorem endAmp_far_pred (i : Fin 320) : endAmp (i - 1, true) = -waveAmp i.val := by
  have hp := fin_pred_val i
  simp only [endAmp, ite_true]
  congr 1
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0] at hp
    rw [hp, h0, ← waveAmp_succ, wave_closes]
  · rw [ite_eq_right h0] at hp
    rw [hp, ← waveAmp_succ]
    congr 1
    omega

/-- **The standing wave: at every position exactly two amplitudes, adding up to nothing** (the outgoing end of
step `i` and the far end of step `i - 1`). -/
theorem wave_at_position (i : Fin 320) :
    (univ.filter fun e : PolygonEnd => endPosition e = positionAt i.val) = {(i, false), (i - 1, true)} ∧
      ∑ e ∈ univ.filter (fun e : PolygonEnd => endPosition e = positionAt i.val), endAmp e = 0 := by
  have hset : (univ.filter fun e : PolygonEnd => endPosition e = positionAt i.val) =
      {(i, false), (i - 1, true)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [endPosition_eq, ← endStep_eq_iff]
    exact ⟨fun h => positionAt_injective _ _ h, fun h => by rw [h]⟩
  refine ⟨hset, ?_⟩
  rw [hset, Finset.sum_pair (by simp), endAmp_far_pred]
  simp [endAmp]

theorem card_departures : ∀ f : Flag, (univ.filter fun τ : Turn => (τ.1.1.1, τ.1.2) = f).card = 4 := by
  decide +kernel

theorem card_arrivals : ∀ f : Flag, (univ.filter fun τ : Turn => τ.1.1 = f).card = 4 := by
  decide +kernel

theorem endFlag_far (i : Fin 320) : endFlag (i, true) = (turnAt (i + 1)).1.1 := by
  show (pointAt (i.val + 1), lineAt i.val) = (pointAt (i + 1 : Fin 320).val, lineBefore (i + 1))
  rw [lineBefore_succ, fin_succ_val i]
  split_ifs with h
  · rw [h, pointAt_last]
  · rfl

/-- **Each of the eighty arrivals is met by eight of the occupied ends**: the departures of the four turns
leaving along its line and the arrivals of the four turns arriving along it. -/
theorem wave_arrivals (f : Flag) : (univ.filter fun e : PolygonEnd => endFlag e = f).card = 8 := by
  have hb1 : Function.Bijective fun i : Fin 320 => turnAt (i + 1) :=
    turnAt_bijective.comp (Finite.injective_iff_bijective.1 (add_left_injective 1))
  have e1 : ∑ i : Fin 320, (if endFlag (i, true) = f then 1 else 0) = 4 := by
    have h := Fintype.sum_bijective (fun i : Fin 320 => turnAt (i + 1)) hb1
      (fun i => if endFlag (i, true) = f then (1 : ℕ) else 0) (fun τ : Turn => if τ.1.1 = f then 1 else 0)
      (fun i => by rw [endFlag_far i])
    rw [h, ← Finset.card_filter]
    exact card_arrivals f
  have e2 : ∑ i : Fin 320, (if endFlag (i, false) = f then 1 else 0) = 4 := by
    have h := Fintype.sum_bijective turnAt turnAt_bijective
      (fun i => if endFlag (i, false) = f then (1 : ℕ) else 0)
      (fun τ : Turn => if (τ.1.1.1, τ.1.2) = f then 1 else 0) (fun i => rfl)
    rw [h, ← Finset.card_filter]
    exact card_departures f
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib, e1, e2]

/-- The weight of an arrival in the standing wave: `8/640 = 1/80`. -/
theorem wave_arrival_weight (f : Flag) :
    ((∑ e ∈ univ.filter (fun e : PolygonEnd => endFlag e = f), endAmp e ^ 2 : ℤ) : ℚ) /
      ((∑ e : PolygonEnd, endAmp e ^ 2 : ℤ) : ℚ) = 1 / 80 := by
  have h1 : ∑ e ∈ univ.filter (fun e : PolygonEnd => endFlag e = f), endAmp e ^ 2 = 8 := by
    rw [Finset.sum_congr rfl fun e _ => endAmp_sq e, Finset.sum_const, wave_arrivals]
    rfl
  rw [h1, wave_norm]
  norm_num

end ClosedDescription.PointResponse
