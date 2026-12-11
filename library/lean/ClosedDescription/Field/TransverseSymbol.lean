import Mathlib

/-!
# The symbol of the walk on the transverse lattice

Two sources at relative rest are joined by the walk on the transverse graph: a point of the body-centred
cubic lattice (in units of half the step) and a sheet; each of the five steps changes the sheet and moves by
`0` or by one of the four vectors `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`. Two steps return
to the sheet and move by the difference of two of the five. The sum over the five steps of the phases
`e^{i θ · t}` has the squared modulus `25 (1 - D(θ))`, with `D` the symbol defined here: the static field of
a unit source is the integral of `cos(y · θ)/D(θ)` over a domain of the angles.

This file holds the objects: the square of the length and the pairing of two vectors of three reals, the
domain of the angles that belongs to a direction, the comparison kernel `e^{-κ|θ|²}/(κ|θ|²)`, the symbol and
its derivative in one angle.

It shows that the symbol vanishes in the domain of a direction only at `θ = 0`, where it is `(4/5)|θ|²` up to
the fourth order. With `C = cos θ₀ cos θ₁ cos θ₂` and `S = sin θ₀ sin θ₁ sin θ₂`: `25 (1 - D) = (1 + 4C)² + 16 S²`
(1) and `C² + S² ≤ 1`, hence `(8/25)(1 - C) ≤ D ≤ 1` (2). The Taylor bounds of the cosine give
`0 ≤ 1 - C ≤ |θ|²/2` with an error at most `|θ|⁴/8`, and `D ≤ (4/5)|θ|²` (3). In the domain of the direction
`j` (the angle `j` in `[-π, π]`, the two others in `[-π/2, π/2]`) `D ≥ (16/(75π²))|θ|²`, so that `D = 0` there
only at `θ = 0` (4); outside it the bound fails (`D(π, π, 0) = 0`). Everywhere `|D - (4/5)|θ|²| ≤ (13/25)|θ|⁴`
(5). `symbolD'` is the derivative in the angle `j` (6), with `|D'_j - (8/5)θ_j| ≤ (68/25)|θ|³` and
`|D'_j| ≤ (136/25)|θ_j|` (7). The symbol and its derivative are continuous (8); the symbol has the period
`2π` in each angle and is even (9). The last theorem gathers these facts in the form in which the far field of
the static field uses them, with `κ = 4/5` (10).

Thing: the walk on the transverse lattice, on the angles.
Unknown: the symbol of two steps; where it vanishes; its form at the zero.
Uses: Mathlib.
Gives: `sqNorm`, `pair`, `box`, `gaussKernel`, `symbolD`, `symbolD'`; `symbolD_eq` (1); `sq_add_sq_le_one`, `symbolD_ge`, `symbolD_nonneg`, `symbolD_le_one` (2); `one_sub_le`, `symbolD_le` (3); `symbolD_lower`, `symbolD_eq_zero` (4); `symbolD_taylor` (5); `hasDerivAt_symbolD` (6); `symbolD'_taylor`, `symbolD'_le` (7); `continuous_symbolD`, `continuous_symbolD'` (8); `symbolD_periodic`, `symbolD_neg` (9); `symbol_hypotheses` (10).
-/

namespace ClosedDescription.TransverseSymbol

noncomputable section

/-- The square of the length of a vector of three reals. -/
def sqNorm (θ : Fin 3 → ℝ) : ℝ := ∑ i, θ i ^ 2

/-- The pairing `y · θ` of two vectors of three reals. -/
def pair (y θ : Fin 3 → ℝ) : ℝ := ∑ i, y i * θ i

/-- The domain of the angles that belongs to the direction `j`: the angle `j` in `[-π, π]`, the two others
in `[-π/2, π/2]`. -/
def box (j : Fin 3) : Set (Fin 3 → ℝ) :=
  {θ | |θ j| ≤ Real.pi ∧ ∀ i, i ≠ j → |θ i| ≤ Real.pi / 2}

/-- The comparison kernel `e^{-κ|θ|²}/(κ|θ|²)`. -/
def gaussKernel (κ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(κ * sqNorm θ)) / (κ * sqNorm θ)

/-- The symbol of two steps of the walk on the transverse lattice:
`D = (8/5) p - (16/25) (p² + S²)`, `p = 1 - cos θ₀ cos θ₁ cos θ₂`, `S = sin θ₀ sin θ₁ sin θ₂`. -/
def symbolD (θ : Fin 3 → ℝ) : ℝ :=
  8 / 5 * (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) -
    16 / 25 * ((1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) ^ 2 +
      (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) ^ 2)

/-- The derivative of the symbol in the angle `j`. -/
def symbolD' (j : Fin 3) (θ : Fin 3 → ℝ) : ℝ :=
  8 / 5 * (Real.sin (θ j) * ∏ i ∈ Finset.univ.erase j, Real.cos (θ i)) -
    32 / 25 * ((1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) *
        (Real.sin (θ j) * ∏ i ∈ Finset.univ.erase j, Real.cos (θ i)) +
      Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) *
        (Real.cos (θ j) * ∏ i ∈ Finset.univ.erase j, Real.sin (θ i)))

/-! ## The sine and the cosine near zero -/

/-- `x - x³/6 ≤ sin x` for `x ≥ 0`. -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.sin y - y + y ^ 3 / 6)
      (Real.cos y - 1 + y ^ 2 / 2) y := by
    intro y
    have h := ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
      ((hasDerivAt_pow 3 y).div_const 6)
    convert h using 1
    norm_num
    ring
  have hmono : MonotoneOn (fun y => Real.sin y - y + y ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      have := Real.one_sub_sq_div_two_le_cos (x := y)
      linarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  norm_num at this
  linarith

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for every real `x`. -/
theorem cos_le_one_sub_add_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
      (-y + y ^ 3 / 6 + Real.sin y) y := by
    intro y
    have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
    convert h using 1
    norm_num
    ring
  have hmono : MonotoneOn (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      rw [interior_Ici] at hy
      have := sub_cube_div_six_le_sin (le_of_lt hy)
      linarith
  have key : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
    norm_num at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have := key (-x) (by linarith)
    rw [Real.cos_neg, show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring] at this
    exact this

/-- `|sin x - x| ≤ |x|³/6` for every real `x`. -/
theorem abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · have h1 := sub_cube_div_six_le_sin hx
    have h2 := Real.sin_le hx
    have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    rw [abs_of_nonneg hx, abs_le]
    constructor <;> linarith
  · have hx' : 0 ≤ -x := neg_nonneg.mpr hx
    have h1 := sub_cube_div_six_le_sin hx'
    have h2 := Real.sin_le hx'
    have h3 : 0 ≤ (-x) ^ 3 := pow_nonneg hx' 3
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hx, abs_le]
    constructor <;> linarith

/-- `2 x² ≤ π² (1 - cos x)` for `|x| ≤ π`. -/
theorem two_mul_sq_le_pi_sq_mul (x : ℝ) (hx : |x| ≤ Real.pi) :
    2 * x ^ 2 ≤ Real.pi ^ 2 * (1 - Real.cos x) := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hπ : 0 < Real.pi ^ 2 := by positivity
  have h1 : 2 / Real.pi ^ 2 * x ^ 2 ≤ 1 - Real.cos x := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h1
  linarith

/-- A product of two reals in `[-1, 1]` lies in `[-1, 1]`. -/
theorem two_factor_bounds {u v : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1) (hv : -1 ≤ v) (hv' : v ≤ 1) :
    -1 ≤ u * v ∧ u * v ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) (by linarith : (0 : ℝ) ≤ 1 + v),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith : (0 : ℝ) ≤ 1 - v)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith : (0 : ℝ) ≤ 1 + v),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) (by linarith : (0 : ℝ) ≤ 1 - v)]

/-- The square of the length, written out. -/
theorem sqNorm_eq (θ : Fin 3 → ℝ) : sqNorm θ = θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := by
  simp only [sqNorm, Fin.sum_univ_three]

/-- The product over the two angles other than `0`. -/
theorem prod_erase_zero (f : Fin 3 → ℝ) : ∏ i ∈ Finset.univ.erase (0 : Fin 3), f i = f 1 * f 2 := by
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]

/-- The product over the two angles other than `1`. -/
theorem prod_erase_one (f : Fin 3 → ℝ) : ∏ i ∈ Finset.univ.erase (1 : Fin 3), f i = f 0 * f 2 := by
  rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]

/-- The product over the two angles other than `2`. -/
theorem prod_erase_two (f : Fin 3 → ℝ) : ∏ i ∈ Finset.univ.erase (2 : Fin 3), f i = f 0 * f 1 := by
  rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]

/-! ## 1. The squared modulus of the sum of the five phases -/

/-- **`25 (1 - D) = (1 + 4C)² + 16 S²`.** -/
theorem symbolD_eq (θ : Fin 3 → ℝ) :
    25 * (1 - symbolD θ) =
      (1 + 4 * (Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2))) ^ 2 +
        16 * (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) ^ 2 := by
  unfold symbolD
  ring

/-! ## 2. `C² + S² ≤ 1`, and the symbol between `(8/25)(1 - C)` and `1` -/

/-- **`C² + S² ≤ 1`.** -/
theorem sq_add_sq_le_one (θ : Fin 3 → ℝ) :
    (Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) ^ 2 +
      (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) ^ 2 ≤ 1 := by
  have h0 := Real.sin_sq_add_cos_sq (θ 0)
  have h1 := Real.sin_sq_add_cos_sq (θ 1)
  have h2 := Real.sin_sq_add_cos_sq (θ 2)
  have c2 : Real.cos (θ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin (θ 2))]
  have s2 : Real.sin (θ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos (θ 2))]
  have c1 : Real.cos (θ 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin (θ 1))]
  have s1 : Real.sin (θ 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos (θ 1))]
  have cc : Real.cos (θ 1) ^ 2 * Real.cos (θ 2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.cos (θ 1))) (sub_nonneg.2 c2)]
  have ss : Real.sin (θ 1) ^ 2 * Real.sin (θ 2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.sin (θ 1))) (sub_nonneg.2 s2)]
  nlinarith [mul_nonneg (sq_nonneg (Real.cos (θ 0))) (sub_nonneg.2 cc),
    mul_nonneg (sq_nonneg (Real.sin (θ 0))) (sub_nonneg.2 ss)]

/-- **`(8/25)(1 - C) ≤ D`**: `D - (8/25)(1 - C) = (16/25)(1 - C² - S²)`. -/
theorem symbolD_ge (θ : Fin 3 → ℝ) :
    8 / 25 * (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) ≤ symbolD θ := by
  have h := sq_add_sq_le_one θ
  unfold symbolD
  linarith

/-! ## 3. The Taylor bounds of `1 - C` -/

/-- The bounds of `1 - c₀ c₁ c₂` from the bounds of each cosine. -/
theorem one_sub_le_aux {x0 x1 x2 c0 c1 c2 : ℝ}
    (l0 : 1 - x0 ^ 2 / 2 ≤ c0) (l1 : 1 - x1 ^ 2 / 2 ≤ c1) (l2 : 1 - x2 ^ 2 / 2 ≤ c2)
    (u0 : c0 ≤ 1 - x0 ^ 2 / 2 + x0 ^ 4 / 24) (u1 : c1 ≤ 1 - x1 ^ 2 / 2 + x1 ^ 4 / 24)
    (u2 : c2 ≤ 1 - x2 ^ 2 / 2 + x2 ^ 4 / 24)
    (b0 : -1 ≤ c0) (b1 : -1 ≤ c1) (b2 : -1 ≤ c2) (d0 : c0 ≤ 1) (d1 : c1 ≤ 1) (d2 : c2 ≤ 1) :
    0 ≤ 1 - c0 * c1 * c2 ∧ 1 - c0 * c1 * c2 ≤ (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) / 2 ∧
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) / 2 - (1 - c0 * c1 * c2) ≤ (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ^ 2 / 8 := by
  obtain ⟨m0, m1⟩ := two_factor_bounds b0 d0 b1 d1
  obtain ⟨n0, n1⟩ := two_factor_bounds m0 m1 b2 d2
  have a0 : 0 ≤ 1 - c0 := by linarith
  have a1 : 0 ≤ 1 - c1 := by linarith
  have a2 : 0 ≤ 1 - c2 := by linarith
  have a0' : 1 - c0 ≤ x0 ^ 2 / 2 := by linarith
  have a1' : 1 - c1 ≤ x1 ^ 2 / 2 := by linarith
  have a2' : 1 - c2 ≤ x2 ^ 2 / 2 := by linarith
  have P1 : 0 ≤ (1 - c0) * (1 - c1) := mul_nonneg a0 a1
  have P2 : 0 ≤ (1 - c0 * c1) * (1 - c2) := mul_nonneg (by linarith) a2
  have Q1 : (1 - c0) * (1 - c1) ≤ x0 ^ 2 / 2 * (x1 ^ 2 / 2) := by
    linarith [mul_nonneg (sub_nonneg.2 a0') a1,
      mul_nonneg (sub_nonneg.2 a1') (by positivity : (0 : ℝ) ≤ x0 ^ 2 / 2)]
  have R : 1 - c0 * c1 ≤ (x0 ^ 2 + x1 ^ 2) / 2 := by linarith
  have Q2 : (1 - c0 * c1) * (1 - c2) ≤ (x0 ^ 2 + x1 ^ 2) / 2 * (x2 ^ 2 / 2) := by
    linarith [mul_nonneg (sub_nonneg.2 R) a2,
      mul_nonneg (sub_nonneg.2 a2') (by positivity : (0 : ℝ) ≤ (x0 ^ 2 + x1 ^ 2) / 2)]
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [pow_nonneg (sq_nonneg x0) 2, pow_nonneg (sq_nonneg x1) 2, pow_nonneg (sq_nonneg x2) 2]

/-- **`0 ≤ 1 - C ≤ |θ|²/2` and `|θ|²/2 - (1 - C) ≤ |θ|⁴/8`.** -/
theorem one_sub_le (θ : Fin 3 → ℝ) :
    0 ≤ 1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2) ∧
      1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2) ≤ sqNorm θ / 2 ∧
      sqNorm θ / 2 - (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) ≤ sqNorm θ ^ 2 / 8 := by
  rw [sqNorm_eq]
  exact one_sub_le_aux Real.one_sub_sq_div_two_le_cos Real.one_sub_sq_div_two_le_cos
    Real.one_sub_sq_div_two_le_cos (cos_le_one_sub_add_quartic _) (cos_le_one_sub_add_quartic _)
    (cos_le_one_sub_add_quartic _) (Real.neg_one_le_cos _) (Real.neg_one_le_cos _)
    (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.cos_le_one _) (Real.cos_le_one _)

/-- **`0 ≤ D`.** -/
theorem symbolD_nonneg (θ : Fin 3 → ℝ) : 0 ≤ symbolD θ := by
  have h1 := symbolD_ge θ
  have h2 := (one_sub_le θ).1
  linarith

/-- **`D ≤ 1`.** -/
theorem symbolD_le_one (θ : Fin 3 → ℝ) : symbolD θ ≤ 1 := by
  have h := symbolD_eq θ
  nlinarith [sq_nonneg (1 + 4 * (Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2))),
    sq_nonneg (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2))]

/-- **`D ≤ (4/5)|θ|²`.** -/
theorem symbolD_le (θ : Fin 3 → ℝ) : symbolD θ ≤ 4 / 5 * sqNorm θ := by
  have h := (one_sub_le θ).2.1
  unfold symbolD
  nlinarith [sq_nonneg (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)),
    sq_nonneg (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2))]

/-! ## 4. The lower bound in the domain of a direction -/

/-- In the domain of a direction, with `x` the angle of the direction and `y`, `z` the two others:
`2 (x² + y² + z²) ≤ 3 π² (1 - cos x cos y cos z)`. -/
theorem two_mul_sq_le_of_box {x y z : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi / 2)
    (hz : |z| ≤ Real.pi / 2) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 3 * Real.pi ^ 2 * (1 - Real.cos x * Real.cos y * Real.cos z) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have cy0 : 0 ≤ Real.cos y := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hy1 hy2
  have cz0 : 0 ≤ Real.cos z := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hz1 hz2
  have cx1 := Real.cos_le_one x
  have cy1 := Real.cos_le_one y
  have cz1 := Real.cos_le_one z
  have cyz0 : 0 ≤ Real.cos y * Real.cos z := mul_nonneg cy0 cz0
  have cyz1 : Real.cos y * Real.cos z ≤ 1 := by
    nlinarith [mul_nonneg cy0 (sub_nonneg.2 cz1)]
  rcases le_total (Real.cos x) 0 with hc | hc
  · have hC : Real.cos x * Real.cos y * Real.cos z ≤ 0 := by
      nlinarith [mul_nonneg (neg_nonneg.2 hc) cyz0]
    have ex : x ^ 2 ≤ Real.pi ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx2) (by linarith : (0 : ℝ) ≤ Real.pi + x)]
    have ey : y ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy2) (by linarith : (0 : ℝ) ≤ Real.pi / 2 + y)]
    have ez : z ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hz2) (by linarith : (0 : ℝ) ≤ Real.pi / 2 + z)]
    linarith [mul_nonneg (sq_nonneg Real.pi) (neg_nonneg.2 hC)]
  · have kx := two_mul_sq_le_pi_sq_mul x hx
    have ky := two_mul_sq_le_pi_sq_mul y (by linarith)
    have kz := two_mul_sq_le_pi_sq_mul z (by linarith)
    have cxz1 : Real.cos x * Real.cos z ≤ 1 := by
      nlinarith [mul_nonneg hc (sub_nonneg.2 cz1)]
    have cxy1 : Real.cos x * Real.cos y ≤ 1 := by
      nlinarith [mul_nonneg hc (sub_nonneg.2 cy1)]
    have h1 : Real.cos x * Real.cos y * Real.cos z ≤ Real.cos x := by
      nlinarith [mul_nonneg hc (sub_nonneg.2 cyz1)]
    have h2 : Real.cos x * Real.cos y * Real.cos z ≤ Real.cos y := by
      nlinarith [mul_nonneg cy0 (sub_nonneg.2 cxz1)]
    have h3 : Real.cos x * Real.cos y * Real.cos z ≤ Real.cos z := by
      nlinarith [mul_nonneg cz0 (sub_nonneg.2 cxy1)]
    linarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.2 h1),
      mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.2 h2),
      mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.2 h3)]

/-- The bound `2|θ|² ≤ 3π²(1 - C)` in the domain of the direction `0`. -/
theorem two_mul_sqNorm_le_zero (θ : Fin 3 → ℝ) (h : θ ∈ box 0) :
    2 * sqNorm θ ≤ 3 * Real.pi ^ 2 * (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) := by
  obtain ⟨hj, ho⟩ := h
  rw [sqNorm_eq]
  have := two_mul_sq_le_of_box hj (ho 1 (by decide)) (ho 2 (by decide))
  linarith

/-- The bound `2|θ|² ≤ 3π²(1 - C)` in the domain of the direction `1`. -/
theorem two_mul_sqNorm_le_one (θ : Fin 3 → ℝ) (h : θ ∈ box 1) :
    2 * sqNorm θ ≤ 3 * Real.pi ^ 2 * (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) := by
  obtain ⟨hj, ho⟩ := h
  rw [sqNorm_eq]
  have := two_mul_sq_le_of_box hj (ho 0 (by decide)) (ho 2 (by decide))
  linarith

/-- The bound `2|θ|² ≤ 3π²(1 - C)` in the domain of the direction `2`. -/
theorem two_mul_sqNorm_le_two (θ : Fin 3 → ℝ) (h : θ ∈ box 2) :
    2 * sqNorm θ ≤ 3 * Real.pi ^ 2 * (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) := by
  obtain ⟨hj, ho⟩ := h
  rw [sqNorm_eq]
  have := two_mul_sq_le_of_box hj (ho 0 (by decide)) (ho 1 (by decide))
  linarith

/-- The bound `2|θ|² ≤ 3π²(1 - C)` in the domain of each direction. -/
theorem two_mul_sqNorm_le (j : Fin 3) (θ : Fin 3 → ℝ) (h : θ ∈ box j) :
    2 * sqNorm θ ≤ 3 * Real.pi ^ 2 * (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) := by
  fin_cases j
  · exact two_mul_sqNorm_le_zero θ h
  · exact two_mul_sqNorm_le_one θ h
  · exact two_mul_sqNorm_le_two θ h

/-- **In the domain of the direction `j`, `D ≥ (16/(75π²))|θ|²`.** -/
theorem symbolD_lower (j : Fin 3) (θ : Fin 3 → ℝ) :
    θ ∈ box j → 16 / (75 * Real.pi ^ 2) * sqNorm θ ≤ symbolD θ := by
  intro h
  have k := two_mul_sqNorm_le j θ h
  have g := symbolD_ge θ
  have hπ : 0 < 75 * Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
  linarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.2 g)]

/-- **In the domain of a direction the symbol vanishes only at `θ = 0`.** -/
theorem symbolD_eq_zero (j : Fin 3) (θ : Fin 3 → ℝ) : θ ∈ box j → symbolD θ = 0 → θ = 0 := by
  intro h h0
  have k := symbolD_lower j θ h
  rw [h0] at k
  have hc : 0 < 16 / (75 * Real.pi ^ 2) := by positivity
  have hs := sqNorm_eq θ
  have hsq : sqNorm θ ≤ 0 := by
    by_contra hne
    have := mul_pos hc (not_le.mp hne)
    linarith
  have q0 := sq_nonneg (θ 0)
  have q1 := sq_nonneg (θ 1)
  have q2 := sq_nonneg (θ 2)
  have e0 : θ 0 = 0 := le_antisymm (by nlinarith) (by nlinarith)
  have e1 : θ 1 = 0 := le_antisymm (by nlinarith) (by nlinarith)
  have e2 : θ 2 = 0 := le_antisymm (by nlinarith) (by nlinarith)
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-! ## 5. The symbol at the zero, to the fourth order -/

/-- `S² ≤ |θ|⁴/4`. -/
theorem sin_prod_sq_le (θ : Fin 3 → ℝ) :
    (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) ^ 2 ≤ sqNorm θ ^ 2 / 4 := by
  rw [sqNorm_eq]
  have s0 : Real.sin (θ 0) ^ 2 ≤ θ 0 ^ 2 := Real.sin_sq_le_sq
  have s1 : Real.sin (θ 1) ^ 2 ≤ θ 1 ^ 2 := Real.sin_sq_le_sq
  have s2 : Real.sin (θ 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ 2), sq_nonneg (Real.cos (θ 2))]
  have t1 : (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) ^ 2 ≤
      Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (Real.sin (θ 0))) (sq_nonneg (Real.sin (θ 1))))
      (sub_nonneg.2 s2)]
  have t2 : Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 ≤ θ 0 ^ 2 * θ 1 ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 s0) (sq_nonneg (Real.sin (θ 1))),
      mul_nonneg (sub_nonneg.2 s1) (sq_nonneg (θ 0))]
  have t3 : θ 0 ^ 2 * θ 1 ^ 2 ≤ (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) ^ 2 / 4 := by
    nlinarith [sq_nonneg (θ 0 ^ 2 - θ 1 ^ 2),
      mul_nonneg (add_nonneg (sq_nonneg (θ 0)) (sq_nonneg (θ 1))) (sq_nonneg (θ 2)),
      pow_nonneg (sq_nonneg (θ 2)) 2]
  linarith

/-- **`|D - (4/5)|θ|²| ≤ (13/25)|θ|⁴`.** -/
theorem symbolD_taylor (θ : Fin 3 → ℝ) :
    |symbolD θ - 4 / 5 * sqNorm θ| ≤ 13 / 25 * sqNorm θ ^ 2 := by
  obtain ⟨hp0, hp1, hp2⟩ := one_sub_le θ
  have hS := sin_prod_sq_le θ
  have hp3 : (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) ^ 2 ≤ sqNorm θ ^ 2 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1)
      (by linarith : (0 : ℝ) ≤ sqNorm θ / 2 + (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)))]
  rw [abs_le]
  constructor
  · unfold symbolD
    linarith
  · unfold symbolD
    nlinarith [sq_nonneg (1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)),
      sq_nonneg (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)), sq_nonneg (sqNorm θ)]

/-! ## 6. The derivative in one angle -/

/-- The derivative of `(8/5) P - (16/25)(P² + Q²)` with `P = 1 - cos s · a`, `Q = sin s · b`. -/
theorem hasDerivAt_form (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => 8 / 5 * (1 - Real.cos s * a) -
        16 / 25 * ((1 - Real.cos s * a) ^ 2 + (Real.sin s * b) ^ 2))
      (8 / 5 * (Real.sin t * a) -
        32 / 25 * ((1 - Real.cos t * a) * (Real.sin t * a) + Real.sin t * b * (Real.cos t * b))) t := by
  have hP : HasDerivAt (fun s : ℝ => 1 - Real.cos s * a) (-(-Real.sin t * a)) t :=
    ((Real.hasDerivAt_cos t).mul_const a).const_sub 1
  have hQ : HasDerivAt (fun s : ℝ => Real.sin s * b) (Real.cos t * b) t :=
    (Real.hasDerivAt_sin t).mul_const b
  have hD := (hP.const_mul (8 / 5 : ℝ)).sub (((hP.mul hP).add (hQ.mul hQ)).const_mul (16 / 25 : ℝ))
  convert hD using 1
  · funext s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  · ring

/-- The derivative in the angle `0`. -/
theorem hasDerivAt_symbolD_zero (θ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => symbolD (Function.update θ 0 s)) (symbolD' 0 (Function.update θ 0 t)) t := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hf : (fun s : ℝ => symbolD (Function.update θ 0 s)) = fun s : ℝ =>
      8 / 5 * (1 - Real.cos s * (Real.cos (θ 1) * Real.cos (θ 2))) -
        16 / 25 * ((1 - Real.cos s * (Real.cos (θ 1) * Real.cos (θ 2))) ^ 2 +
          (Real.sin s * (Real.sin (θ 1) * Real.sin (θ 2))) ^ 2) := by
    funext s
    simp only [symbolD, Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20]
    ring
  have hv : symbolD' 0 (Function.update θ 0 t) =
      8 / 5 * (Real.sin t * (Real.cos (θ 1) * Real.cos (θ 2))) -
        32 / 25 * ((1 - Real.cos t * (Real.cos (θ 1) * Real.cos (θ 2))) *
            (Real.sin t * (Real.cos (θ 1) * Real.cos (θ 2))) +
          Real.sin t * (Real.sin (θ 1) * Real.sin (θ 2)) *
            (Real.cos t * (Real.sin (θ 1) * Real.sin (θ 2)))) := by
    simp only [symbolD', prod_erase_zero, Function.update_self, Function.update_of_ne h10,
      Function.update_of_ne h20]
    ring
  rw [hf, hv]
  exact hasDerivAt_form _ _ t

/-- The derivative in the angle `1`. -/
theorem hasDerivAt_symbolD_one (θ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => symbolD (Function.update θ 1 s)) (symbolD' 1 (Function.update θ 1 t)) t := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hf : (fun s : ℝ => symbolD (Function.update θ 1 s)) = fun s : ℝ =>
      8 / 5 * (1 - Real.cos s * (Real.cos (θ 0) * Real.cos (θ 2))) -
        16 / 25 * ((1 - Real.cos s * (Real.cos (θ 0) * Real.cos (θ 2))) ^ 2 +
          (Real.sin s * (Real.sin (θ 0) * Real.sin (θ 2))) ^ 2) := by
    funext s
    simp only [symbolD, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h21]
    ring
  have hv : symbolD' 1 (Function.update θ 1 t) =
      8 / 5 * (Real.sin t * (Real.cos (θ 0) * Real.cos (θ 2))) -
        32 / 25 * ((1 - Real.cos t * (Real.cos (θ 0) * Real.cos (θ 2))) *
            (Real.sin t * (Real.cos (θ 0) * Real.cos (θ 2))) +
          Real.sin t * (Real.sin (θ 0) * Real.sin (θ 2)) *
            (Real.cos t * (Real.sin (θ 0) * Real.sin (θ 2)))) := by
    simp only [symbolD', prod_erase_one, Function.update_self, Function.update_of_ne h01,
      Function.update_of_ne h21]
    ring
  rw [hf, hv]
  exact hasDerivAt_form _ _ t

/-- The derivative in the angle `2`. -/
theorem hasDerivAt_symbolD_two (θ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => symbolD (Function.update θ 2 s)) (symbolD' 2 (Function.update θ 2 t)) t := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hf : (fun s : ℝ => symbolD (Function.update θ 2 s)) = fun s : ℝ =>
      8 / 5 * (1 - Real.cos s * (Real.cos (θ 0) * Real.cos (θ 1))) -
        16 / 25 * ((1 - Real.cos s * (Real.cos (θ 0) * Real.cos (θ 1))) ^ 2 +
          (Real.sin s * (Real.sin (θ 0) * Real.sin (θ 1))) ^ 2) := by
    funext s
    simp only [symbolD, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12]
    ring
  have hv : symbolD' 2 (Function.update θ 2 t) =
      8 / 5 * (Real.sin t * (Real.cos (θ 0) * Real.cos (θ 1))) -
        32 / 25 * ((1 - Real.cos t * (Real.cos (θ 0) * Real.cos (θ 1))) *
            (Real.sin t * (Real.cos (θ 0) * Real.cos (θ 1))) +
          Real.sin t * (Real.sin (θ 0) * Real.sin (θ 1)) *
            (Real.cos t * (Real.sin (θ 0) * Real.sin (θ 1)))) := by
    simp only [symbolD', prod_erase_two, Function.update_self, Function.update_of_ne h02,
      Function.update_of_ne h12]
    ring
  rw [hf, hv]
  exact hasDerivAt_form _ _ t

/-- **The derivative of the symbol in the angle `j` is `symbolD' j`.** -/
theorem hasDerivAt_symbolD (j : Fin 3) (θ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => symbolD (Function.update θ j s)) (symbolD' j (Function.update θ j t)) t := by
  fin_cases j
  · exact hasDerivAt_symbolD_zero θ t
  · exact hasDerivAt_symbolD_one θ t
  · exact hasDerivAt_symbolD_two θ t

/-! ## 7. The bounds of the derivative -/

/-- The derivative in the angle `x`, with `y`, `z` the two others, minus `(8/5) x`: the bound
`(68/25)|x|(x² + y² + z²)`, from bounds of the sines and cosines. -/
theorem deriv_taylor_core {x y z sx sy sz cx cy cz : ℝ}
    (hsx : |sx| ≤ |x|) (hT : |sx - x| ≤ |x| ^ 3 / 6)
    (cx0 : -1 ≤ cx) (cx1 : cx ≤ 1) (cy0 : -1 ≤ cy) (cy1 : cy ≤ 1) (cz0 : -1 ≤ cz) (cz1 : cz ≤ 1)
    (sy2 : sy ^ 2 ≤ y ^ 2) (sz2 : sz ^ 2 ≤ 1) (hm : 1 - cy * cz ≤ (y ^ 2 + z ^ 2) / 2)
    (p0 : 0 ≤ 1 - cx * cy * cz) (p1 : 1 - cx * cy * cz ≤ (x ^ 2 + y ^ 2 + z ^ 2) / 2) :
    |8 / 5 * (sx * (cy * cz)) - 32 / 25 * ((1 - cx * cy * cz) * (sx * (cy * cz)) +
        sx * sy * sz * (cx * (sy * sz))) - 8 / 5 * x| ≤ 68 / 25 * (|x| * (x ^ 2 + y ^ 2 + z ^ 2)) := by
  obtain ⟨s1, s2⟩ := abs_le.mp hsx
  obtain ⟨t1, t2⟩ := abs_le.mp hT
  have ha : 0 ≤ |x| := abs_nonneg x
  have hx3 : |x| ^ 3 = |x| * x ^ 2 := by
    rw [← sq_abs x]
    ring
  obtain ⟨m0, m1⟩ := two_factor_bounds cy0 cy1 cz0 cz1
  have hm0 : 0 ≤ 1 - cy * cz := by linarith
  -- the term `sin x · cos y cos z - x`
  have A1 : sx * (cy * cz) - x ≤ |x| * (x ^ 2 + y ^ 2 + z ^ 2) / 2 := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ sx + |x|) hm0, mul_nonneg ha (sub_nonneg.2 hm),
      mul_nonneg ha (sq_nonneg x)]
  have A2 : -(|x| * (x ^ 2 + y ^ 2 + z ^ 2) / 2) ≤ sx * (cy * cz) - x := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |x| - sx) hm0, mul_nonneg ha (sub_nonneg.2 hm),
      mul_nonneg ha (sq_nonneg x)]
  -- `|sin x · cos y cos z| ≤ |x|`
  have B1 : sx * (cy * cz) ≤ |x| := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |x| - sx) (by linarith : (0 : ℝ) ≤ 1 + cy * cz),
      mul_nonneg (by linarith : (0 : ℝ) ≤ |x| + sx) (by linarith : (0 : ℝ) ≤ 1 - cy * cz)]
  have B2 : -|x| ≤ sx * (cy * cz) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |x| - sx) (by linarith : (0 : ℝ) ≤ 1 - cy * cz),
      mul_nonneg (by linarith : (0 : ℝ) ≤ |x| + sx) (by linarith : (0 : ℝ) ≤ 1 + cy * cz)]
  -- the term `p · sin x · cos y cos z`
  have C1 : (1 - cx * cy * cz) * (sx * (cy * cz)) ≤ (x ^ 2 + y ^ 2 + z ^ 2) / 2 * |x| := by
    linarith [mul_nonneg p0 (sub_nonneg.2 B1), mul_nonneg ha (sub_nonneg.2 p1)]
  have C2 : -((x ^ 2 + y ^ 2 + z ^ 2) / 2 * |x|) ≤ (1 - cx * cy * cz) * (sx * (cy * cz)) := by
    linarith [mul_nonneg p0 (by linarith : (0 : ℝ) ≤ sx * (cy * cz) + |x|),
      mul_nonneg ha (sub_nonneg.2 p1)]
  -- the term `S · dS = (sin x · cos x sin² z) sin² y`
  have w0 : -1 ≤ cx * sz ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cx) (sq_nonneg sz)]
  have w1 : cx * sz ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - cx) (sq_nonneg sz)]
  have D1 : sx * (cx * sz ^ 2) ≤ |x| := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |x| - sx) (by linarith : (0 : ℝ) ≤ 1 + cx * sz ^ 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ |x| + sx) (by linarith : (0 : ℝ) ≤ 1 - cx * sz ^ 2)]
  have D2 : -|x| ≤ sx * (cx * sz ^ 2) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |x| - sx) (by linarith : (0 : ℝ) ≤ 1 - cx * sz ^ 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ |x| + sx) (by linarith : (0 : ℝ) ≤ 1 + cx * sz ^ 2)]
  have E1 : sx * sy * sz * (cx * (sy * sz)) ≤ |x| * y ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.2 D1) (sq_nonneg sy), mul_nonneg ha (sub_nonneg.2 sy2)]
  have E2 : -(|x| * y ^ 2) ≤ sx * sy * sz * (cx * (sy * sz)) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ sx * (cx * sz ^ 2) + |x|) (sq_nonneg sy),
      mul_nonneg ha (sub_nonneg.2 sy2)]
  have F : 0 ≤ |x| * (x ^ 2 + z ^ 2) := mul_nonneg ha (add_nonneg (sq_nonneg x) (sq_nonneg z))
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- The derivative in the angle `x`, with `y`, `z` the two others: the bound `(136/25)|x|`. -/
theorem deriv_le_core {x sx sy sz cx cy cz : ℝ} (hsx : |sx| ≤ |x|)
    (cx0 : -1 ≤ cx) (cx1 : cx ≤ 1) (cy0 : -1 ≤ cy) (cy1 : cy ≤ 1) (cz0 : -1 ≤ cz) (cz1 : cz ≤ 1)
    (sy0 : -1 ≤ sy) (sy1 : sy ≤ 1) (sz0 : -1 ≤ sz) (sz1 : sz ≤ 1) :
    |8 / 5 * (sx * (cy * cz)) - 32 / 25 * ((1 - cx * cy * cz) * (sx * (cy * cz)) +
        sx * sy * sz * (cx * (sy * sz)))| ≤ 136 / 25 * |x| := by
  have e : 8 / 5 * (sx * (cy * cz)) - 32 / 25 * ((1 - cx * cy * cz) * (sx * (cy * cz)) +
        sx * sy * sz * (cx * (sy * sz))) =
      sx * (8 / 5 * (cy * cz) - 32 / 25 * ((1 - cx * cy * cz) * (cy * cz) + cx * (sy * sz) ^ 2)) := by
    ring
  obtain ⟨m0, m1⟩ := two_factor_bounds cy0 cy1 cz0 cz1
  obtain ⟨k0, k1⟩ := two_factor_bounds cx0 cx1 cy0 cy1
  obtain ⟨q0, q1⟩ := two_factor_bounds k0 k1 cz0 cz1
  obtain ⟨r0, r1⟩ := two_factor_bounds sy0 sy1 sz0 sz1
  have r2 : (sy * sz) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - sy * sz) (by linarith : (0 : ℝ) ≤ 1 + sy * sz)]
  have w0 : -1 ≤ cx * (sy * sz) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cx) (sq_nonneg (sy * sz))]
  have w1 : cx * (sy * sz) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - cx) (sq_nonneg (sy * sz))]
  have K1 : 8 / 5 * (cy * cz) - 32 / 25 * ((1 - cx * cy * cz) * (cy * cz) + cx * (sy * sz) ^ 2) ≤
      136 / 25 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - cx * cy * cz) (by linarith : (0 : ℝ) ≤ 1 + cy * cz)]
  have K2 : -(136 / 25) ≤
      8 / 5 * (cy * cz) - 32 / 25 * ((1 - cx * cy * cz) * (cy * cz) + cx * (sy * sz) ^ 2) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - cx * cy * cz) (by linarith : (0 : ℝ) ≤ 1 - cy * cz)]
  have hK : |8 / 5 * (cy * cz) - 32 / 25 * ((1 - cx * cy * cz) * (cy * cz) + cx * (sy * sz) ^ 2)| ≤
      136 / 25 := abs_le.mpr ⟨K2, K1⟩
  rw [e, abs_mul]
  linarith [mul_le_mul_of_nonneg_left hK (abs_nonneg sx)]

/-- The derivative in the angle `x`, with `y`, `z` the two others, for the sines and cosines themselves:
`|D' - (8/5) x| ≤ (68/25)|x|(x² + y² + z²)`. -/
theorem deriv_form_taylor (x y z : ℝ) :
    |8 / 5 * (Real.sin x * (Real.cos y * Real.cos z)) -
        32 / 25 * ((1 - Real.cos x * Real.cos y * Real.cos z) * (Real.sin x * (Real.cos y * Real.cos z)) +
          Real.sin x * Real.sin y * Real.sin z * (Real.cos x * (Real.sin y * Real.sin z))) - 8 / 5 * x|
      ≤ 68 / 25 * (|x| * (x ^ 2 + y ^ 2 + z ^ 2)) := by
  obtain ⟨p0, p1, -⟩ := one_sub_le_aux (Real.one_sub_sq_div_two_le_cos (x := x))
    (Real.one_sub_sq_div_two_le_cos (x := y)) (Real.one_sub_sq_div_two_le_cos (x := z))
    (cos_le_one_sub_add_quartic x) (cos_le_one_sub_add_quartic y) (cos_le_one_sub_add_quartic z)
    (Real.neg_one_le_cos x) (Real.neg_one_le_cos y) (Real.neg_one_le_cos z)
    (Real.cos_le_one x) (Real.cos_le_one y) (Real.cos_le_one z)
  have ly := Real.one_sub_sq_div_two_le_cos (x := y)
  have lz := Real.one_sub_sq_div_two_le_cos (x := z)
  have hm : 1 - Real.cos y * Real.cos z ≤ (y ^ 2 + z ^ 2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 (Real.cos_le_one y)) (sub_nonneg.2 (Real.cos_le_one z))]
  have sz2 : Real.sin z ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq z, sq_nonneg (Real.cos z)]
  exact deriv_taylor_core Real.abs_sin_le_abs (abs_sin_sub_self_le x) (Real.neg_one_le_cos x)
    (Real.cos_le_one x) (Real.neg_one_le_cos y) (Real.cos_le_one y) (Real.neg_one_le_cos z)
    (Real.cos_le_one z) Real.sin_sq_le_sq sz2 hm p0 p1

/-- The derivative in the angle `x`, with `y`, `z` the two others, for the sines and cosines themselves:
`|D'| ≤ (136/25)|x|`. -/
theorem deriv_form_le (x y z : ℝ) :
    |8 / 5 * (Real.sin x * (Real.cos y * Real.cos z)) -
        32 / 25 * ((1 - Real.cos x * Real.cos y * Real.cos z) * (Real.sin x * (Real.cos y * Real.cos z)) +
          Real.sin x * Real.sin y * Real.sin z * (Real.cos x * (Real.sin y * Real.sin z)))|
      ≤ 136 / 25 * |x| :=
  deriv_le_core Real.abs_sin_le_abs (Real.neg_one_le_cos x) (Real.cos_le_one x) (Real.neg_one_le_cos y)
    (Real.cos_le_one y) (Real.neg_one_le_cos z) (Real.cos_le_one z) (Real.neg_one_le_sin y)
    (Real.sin_le_one y) (Real.neg_one_le_sin z) (Real.sin_le_one z)

/-- `|x| s ≤ s √s` when `x² ≤ s`. -/
theorem abs_mul_le_mul_sqrt {x s : ℝ} (hxs : x ^ 2 ≤ s) : |x| * s ≤ s * Real.sqrt s := by
  have hs : 0 ≤ s := le_trans (sq_nonneg x) hxs
  have hx : |x| ≤ Real.sqrt s := Real.abs_le_sqrt hxs
  linarith [mul_le_mul_of_nonneg_left hx hs]

/-- The bound of statement 7 for the sines and cosines of `x`, `y`, `z` with `x² + y² + z² = s`. -/
theorem deriv_form_taylor_sqrt (x y z s : ℝ) (hs : x ^ 2 + y ^ 2 + z ^ 2 = s) :
    |8 / 5 * (Real.sin x * (Real.cos y * Real.cos z)) -
        32 / 25 * ((1 - Real.cos x * Real.cos y * Real.cos z) * (Real.sin x * (Real.cos y * Real.cos z)) +
          Real.sin x * Real.sin y * Real.sin z * (Real.cos x * (Real.sin y * Real.sin z))) - 8 / 5 * x|
      ≤ 68 / 25 * (s * Real.sqrt s) := by
  have h1 := deriv_form_taylor x y z
  have h2 := abs_mul_le_mul_sqrt (x := x) (s := s) (by nlinarith [sq_nonneg y, sq_nonneg z])
  rw [hs] at h1
  linarith

/-- `symbolD' 0` written out. -/
theorem symbolD'_zero_eq (θ : Fin 3 → ℝ) :
    symbolD' 0 θ = 8 / 5 * (Real.sin (θ 0) * (Real.cos (θ 1) * Real.cos (θ 2))) -
      32 / 25 * ((1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) *
          (Real.sin (θ 0) * (Real.cos (θ 1) * Real.cos (θ 2))) +
        Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) *
          (Real.cos (θ 0) * (Real.sin (θ 1) * Real.sin (θ 2)))) := by
  simp only [symbolD', prod_erase_zero]

/-- `symbolD' 1` written out, with the angle `1` first. -/
theorem symbolD'_one_eq (θ : Fin 3 → ℝ) :
    symbolD' 1 θ = 8 / 5 * (Real.sin (θ 1) * (Real.cos (θ 0) * Real.cos (θ 2))) -
      32 / 25 * ((1 - Real.cos (θ 1) * Real.cos (θ 0) * Real.cos (θ 2)) *
          (Real.sin (θ 1) * (Real.cos (θ 0) * Real.cos (θ 2))) +
        Real.sin (θ 1) * Real.sin (θ 0) * Real.sin (θ 2) *
          (Real.cos (θ 1) * (Real.sin (θ 0) * Real.sin (θ 2)))) := by
  simp only [symbolD', prod_erase_one]
  ring

/-- `symbolD' 2` written out, with the angle `2` first. -/
theorem symbolD'_two_eq (θ : Fin 3 → ℝ) :
    symbolD' 2 θ = 8 / 5 * (Real.sin (θ 2) * (Real.cos (θ 0) * Real.cos (θ 1))) -
      32 / 25 * ((1 - Real.cos (θ 2) * Real.cos (θ 0) * Real.cos (θ 1)) *
          (Real.sin (θ 2) * (Real.cos (θ 0) * Real.cos (θ 1))) +
        Real.sin (θ 2) * Real.sin (θ 0) * Real.sin (θ 1) *
          (Real.cos (θ 2) * (Real.sin (θ 0) * Real.sin (θ 1)))) := by
  simp only [symbolD', prod_erase_two]
  ring

/-- Statement 7 in the angle `0`. -/
theorem symbolD'_taylor_zero (θ : Fin 3 → ℝ) :
    |symbolD' 0 θ - 8 / 5 * θ 0| ≤ 68 / 25 * (sqNorm θ * Real.sqrt (sqNorm θ)) := by
  rw [symbolD'_zero_eq]
  exact deriv_form_taylor_sqrt _ _ _ _ (sqNorm_eq θ).symm

/-- Statement 7 in the angle `1`. -/
theorem symbolD'_taylor_one (θ : Fin 3 → ℝ) :
    |symbolD' 1 θ - 8 / 5 * θ 1| ≤ 68 / 25 * (sqNorm θ * Real.sqrt (sqNorm θ)) := by
  rw [symbolD'_one_eq]
  exact deriv_form_taylor_sqrt _ _ _ _ (by rw [sqNorm_eq]; ring)

/-- Statement 7 in the angle `2`. -/
theorem symbolD'_taylor_two (θ : Fin 3 → ℝ) :
    |symbolD' 2 θ - 8 / 5 * θ 2| ≤ 68 / 25 * (sqNorm θ * Real.sqrt (sqNorm θ)) := by
  rw [symbolD'_two_eq]
  exact deriv_form_taylor_sqrt _ _ _ _ (by rw [sqNorm_eq]; ring)

/-- **`|D'_j - (8/5)θ_j| ≤ (68/25)|θ|³`.** -/
theorem symbolD'_taylor (j : Fin 3) (θ : Fin 3 → ℝ) :
    |symbolD' j θ - 8 / 5 * θ j| ≤ 68 / 25 * (sqNorm θ * Real.sqrt (sqNorm θ)) := by
  fin_cases j
  · exact symbolD'_taylor_zero θ
  · exact symbolD'_taylor_one θ
  · exact symbolD'_taylor_two θ

/-- **`|D'_j| ≤ (136/25)|θ_j|`.** -/
theorem symbolD'_le (j : Fin 3) (θ : Fin 3 → ℝ) : |symbolD' j θ| ≤ 136 / 25 * |θ j| := by
  fin_cases j
  · show |symbolD' 0 θ| ≤ 136 / 25 * |θ 0|
    rw [symbolD'_zero_eq]
    exact deriv_form_le _ _ _
  · show |symbolD' 1 θ| ≤ 136 / 25 * |θ 1|
    rw [symbolD'_one_eq]
    exact deriv_form_le _ _ _
  · show |symbolD' 2 θ| ≤ 136 / 25 * |θ 2|
    rw [symbolD'_two_eq]
    exact deriv_form_le _ _ _

/-! ## 8. Continuity -/

/-- **The symbol is continuous.** -/
theorem continuous_symbolD : Continuous symbolD := by
  unfold symbolD
  fun_prop

/-- **The derivative in the angle `j` is continuous.** -/
theorem continuous_symbolD' (j : Fin 3) : Continuous (symbolD' j) := by
  have hc : Continuous fun θ : Fin 3 → ℝ => ∏ i ∈ Finset.univ.erase j, Real.cos (θ i) :=
    continuous_finsetProd _ fun i _ => Real.continuous_cos.comp (continuous_apply i)
  have hs : Continuous fun θ : Fin 3 → ℝ => ∏ i ∈ Finset.univ.erase j, Real.sin (θ i) :=
    continuous_finsetProd _ fun i _ => Real.continuous_sin.comp (continuous_apply i)
  have c0 : Continuous fun θ : Fin 3 → ℝ => Real.cos (θ 0) := Real.continuous_cos.comp (continuous_apply 0)
  have c1 : Continuous fun θ : Fin 3 → ℝ => Real.cos (θ 1) := Real.continuous_cos.comp (continuous_apply 1)
  have c2 : Continuous fun θ : Fin 3 → ℝ => Real.cos (θ 2) := Real.continuous_cos.comp (continuous_apply 2)
  have s0 : Continuous fun θ : Fin 3 → ℝ => Real.sin (θ 0) := Real.continuous_sin.comp (continuous_apply 0)
  have s1 : Continuous fun θ : Fin 3 → ℝ => Real.sin (θ 1) := Real.continuous_sin.comp (continuous_apply 1)
  have s2 : Continuous fun θ : Fin 3 → ℝ => Real.sin (θ 2) := Real.continuous_sin.comp (continuous_apply 2)
  have sj : Continuous fun θ : Fin 3 → ℝ => Real.sin (θ j) := Real.continuous_sin.comp (continuous_apply j)
  have cj : Continuous fun θ : Fin 3 → ℝ => Real.cos (θ j) := Real.continuous_cos.comp (continuous_apply j)
  exact (continuous_const.mul (sj.mul hc)).sub (continuous_const.mul
    (((continuous_const.sub ((c0.mul c1).mul c2)).mul (sj.mul hc)).add
      (((s0.mul s1).mul s2).mul (cj.mul hs))))

/-! ## 9. Period and parity -/

/-- **The symbol has the period `2π` in each angle.** -/
theorem symbolD_periodic (j : Fin 3) (θ : Fin 3 → ℝ) :
    symbolD (Function.update θ j (θ j + 2 * Real.pi)) = symbolD θ := by
  have hc : ∀ i, Real.cos (Function.update θ j (θ j + 2 * Real.pi) i) = Real.cos (θ i) := by
    intro i
    by_cases h : i = j
    · subst h
      rw [Function.update_self, Real.cos_add_two_pi]
    · rw [Function.update_of_ne h]
  have hs : ∀ i, Real.sin (Function.update θ j (θ j + 2 * Real.pi) i) = Real.sin (θ i) := by
    intro i
    by_cases h : i = j
    · subst h
      rw [Function.update_self, Real.sin_add_two_pi]
    · rw [Function.update_of_ne h]
  unfold symbolD
  rw [hc 0, hc 1, hc 2, hs 0, hs 1, hs 2]

/-- **The symbol is even.** -/
theorem symbolD_neg (θ : Fin 3 → ℝ) : symbolD (fun i => -θ i) = symbolD θ := by
  unfold symbolD
  simp only [Real.cos_neg, Real.sin_neg]
  ring

/-! ## 10. The facts in the form of the far field -/

/-- **The symbol in the form in which the far field uses it**, with `κ = 4/5`, `c = 16/(75π²)`,
`A = 13/25`, `B = 68/25`: continuous with its derivative in the angle `j`; that derivative; the period `2π`
in the angle `j`; `D ≥ c|θ|²` in the domain of `j`; `|D - κ|θ|²| ≤ A|θ|⁴`; `|D'_j - 2κθ_j| ≤ B|θ|³`. -/
theorem symbol_hypotheses (j : Fin 3) :
    Continuous symbolD ∧ Continuous (symbolD' j) ∧
    (∀ θ : Fin 3 → ℝ, ∀ t : ℝ, HasDerivAt (fun s : ℝ => symbolD (Function.update θ j s)) (symbolD' j (Function.update θ j t)) t) ∧
    (∀ θ : Fin 3 → ℝ, symbolD (Function.update θ j (θ j + 2 * Real.pi)) = symbolD θ) ∧
    (∀ θ ∈ box j, 16 / (75 * Real.pi ^ 2) * sqNorm θ ≤ symbolD θ) ∧
    (∀ θ : Fin 3 → ℝ, |symbolD θ - 4 / 5 * sqNorm θ| ≤ 13 / 25 * sqNorm θ ^ 2) ∧
    (∀ θ : Fin 3 → ℝ, |symbolD' j θ - 2 * (4 / 5) * θ j| ≤ 68 / 25 * (sqNorm θ * Real.sqrt (sqNorm θ))) := by
  refine ⟨continuous_symbolD, continuous_symbolD' j, fun θ t => hasDerivAt_symbolD j θ t,
    fun θ => symbolD_periodic j θ, fun θ hθ => symbolD_lower j θ hθ, symbolD_taylor, fun θ => ?_⟩
  have e : (2 : ℝ) * (4 / 5) * θ j = 8 / 5 * θ j := by ring
  rw [e]
  exact symbolD'_taylor j θ

end

end ClosedDescription.TransverseSymbol
