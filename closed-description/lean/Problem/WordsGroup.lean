import Mathlib
import Problem.Words

/-!
# The universal group `U m` of signed words and its quotients (Brief A, for every `m`)

Seat LC6. The form of A proved here is the universal group with the sign `z` as a separate central
generator (as in `WORDS_PROOFS.tex`); for `m ≥ 2` it is the page's group, since there `z` is the word
`g_s g_t g_s g_t` (`Problem.Words.z_eq_word`). An element is a pair `(a, u)`: a sign `a ∈ 𝔽₂` and a
support `u ∈ 𝔽₂^m`, with `(a, u)(a', v) = (a + a' + c(u, v), u + v)`, `c(u, v) = Σ_{i > j} u_i v_j`
(`cocyc`). `z = (1, 0)`, `g_s = (0, e_s)`, `ω = g_1 ⋯ g_m` (`omega gU`).

* `rel_U`: (E1), (E2) hold in `U m`; `zU_ne_one`.
* `omegaU_commutes_iff`: `ω` commutes with every letter iff `m` is odd; `omegaU_sq`:
  `ω ω = z^{m(m−1)/2}`.
* `quotient_iff`: a quotient of `U m` (a surjective homomorphism onto a group) in which `z ≠ 1` and
  `ω ∈ {1, z}` exists iff `m ≡ 1 (mod 4)`; `quotient_E1_iff`: with moreover no letter `1` or `z`
  (E1) iff `m ≡ 1 (mod 4)` and `m ≥ 5`.
* `quotient_E4_le_five`: in a quotient with `z ≠ 1` in which (E4) holds, `m ≤ 5`; with the above,
  `m = 5` (`quotient_E4_eq_five`); the witness for `m ≥ 6` is `Problem.Words.witness_against_E4`.
-/

namespace Problem.Words

/-! ## Powers indexed by `𝔽₂` -/

section Powers

variable {M : Type*} [Monoid M]

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

theorem two_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

/-- `z^a` for `a ∈ 𝔽₂`. -/
def zp (z : M) (a : ZMod 2) : M := if a = 0 then 1 else z

/-- `x^a` for `a ∈ 𝔽₂`. -/
def lp (x : M) (a : ZMod 2) : M := if a = 0 then 1 else x

@[simp] theorem zp_zero (z : M) : zp z 0 = 1 := by
  unfold zp
  rw [if_pos rfl]

@[simp] theorem zp_one (z : M) : zp z 1 = z := by
  unfold zp
  rw [if_neg (by decide : ¬ (1 : ZMod 2) = 0)]

@[simp] theorem lp_zero (x : M) : lp x 0 = 1 := by
  unfold lp
  rw [if_pos rfl]

@[simp] theorem lp_one (x : M) : lp x 1 = x := by
  unfold lp
  rw [if_neg (by decide : ¬ (1 : ZMod 2) = 0)]

theorem zp_add {z : M} (hz : z * z = 1) (a b : ZMod 2) : zp z (a + b) = zp z a * zp z b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [one_add_one_zmod2]
    simp [hz]

theorem lp_add {x : M} (hx : x * x = 1) (a b : ZMod 2) : lp x a * lp x b = lp x (a + b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [one_add_one_zmod2]
    simp [hx]

theorem commute_zp {z y : M} (h : Commute z y) (a : ZMod 2) : Commute (zp z a) y := by
  rcases zmod2_cases a with rfl | rfl
  · rw [zp_zero]
    exact Commute.one_left y
  · rw [zp_one]
    exact h

theorem comm_lp {z h x : M} (hhx : h * x = z * (x * h)) (a : ZMod 2) :
    h * lp x a = zp z a * (lp x a * h) := by
  rcases zmod2_cases a with rfl | rfl
  · rw [lp_zero, zp_zero, mul_one, one_mul, one_mul]
  · rw [lp_one, zp_one]
    exact hhx

end Powers

/-! ## The cocycle and the group `U m` -/

/-- `c(u, v) = Σ_{i > j} u_i v_j` over `𝔽₂`. -/
def cocyc {m : ℕ} (u v : Fin m → ZMod 2) : ZMod 2 := ∑ i, ∑ j, if j < i then u i * v j else 0

theorem cocyc_add_left {m : ℕ} (u v w : Fin m → ZMod 2) :
    cocyc (u + v) w = cocyc u w + cocyc v w := by
  unfold cocyc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Pi.add_apply, add_mul]
  · rw [add_zero]

theorem cocyc_add_right {m : ℕ} (u v w : Fin m → ZMod 2) :
    cocyc u (v + w) = cocyc u v + cocyc u w := by
  unfold cocyc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Pi.add_apply, mul_add]
  · rw [add_zero]

theorem cocyc_zero_left {m : ℕ} (v : Fin m → ZMod 2) : cocyc 0 v = 0 := by
  simp [cocyc]

theorem cocyc_zero_right {m : ℕ} (u : Fin m → ZMod 2) : cocyc u 0 = 0 := by
  simp [cocyc]

/-- The signed words in `m` letters: a sign and a support. -/
@[ext] structure U (m : ℕ) where
  a : ZMod 2
  u : Fin m → ZMod 2

namespace U

variable {m : ℕ}

instance : DecidableEq (U m) := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.u = y.u)
    ⟨fun h => U.ext h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance : Mul (U m) := ⟨fun x y => ⟨x.a + y.a + cocyc x.u y.u, x.u + y.u⟩⟩

instance : One (U m) := ⟨⟨0, 0⟩⟩

instance : Inv (U m) := ⟨fun x => ⟨x.a + cocyc x.u x.u, x.u⟩⟩

@[simp] theorem mul_a (x y : U m) : (x * y).a = x.a + y.a + cocyc x.u y.u := rfl
@[simp] theorem mul_u (x y : U m) : (x * y).u = x.u + y.u := rfl
@[simp] theorem one_a : (1 : U m).a = 0 := rfl
@[simp] theorem one_u : (1 : U m).u = 0 := rfl
@[simp] theorem inv_a (x : U m) : x⁻¹.a = x.a + cocyc x.u x.u := rfl
@[simp] theorem inv_u (x : U m) : x⁻¹.u = x.u := rfl

theorem mul_assoc' (x y w : U m) : x * y * w = x * (y * w) := by
  refine U.ext ?_ ?_
  · simp only [mul_a, mul_u, cocyc_add_left, cocyc_add_right]
    ring
  · simp only [mul_u]
    exact add_assoc _ _ _

theorem one_mul' (x : U m) : 1 * x = x := by
  refine U.ext ?_ ?_
  · simp only [mul_a, one_a, one_u, cocyc_zero_left, zero_add, add_zero]
  · simp only [mul_u, one_u, zero_add]

theorem inv_mul_cancel' (x : U m) : x⁻¹ * x = 1 := by
  refine U.ext ?_ ?_
  · simp only [mul_a, inv_a, inv_u, one_a]
    linear_combination two_add_self x.a + two_add_self (cocyc x.u x.u)
  · simp only [mul_u, inv_u, one_u]
    funext i
    exact two_add_self (x.u i)

instance : Group (U m) := Group.ofLeftAxioms mul_assoc' one_mul' inv_mul_cancel'

end U

open U

variable {m : ℕ}

/-- The sign `z = (1, 0)`. -/
def zU : U m := ⟨1, 0⟩

/-- The letter `g_s = (0, e_s)`. -/
def gU (s : Fin m) : U m := ⟨0, Pi.single s 1⟩

theorem cocyc_single (s t : Fin m) :
    cocyc (Pi.single s (1 : ZMod 2)) (Pi.single t 1) = if t < s then 1 else 0 := by
  unfold cocyc
  rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ t) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [Pi.single_apply, hi]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- (E1), (E2) in `U m`. -/
theorem rel_U : Rel (zU : U m) gU where
  sq s := by
    refine U.ext ?_ ?_
    · simp only [U.mul_a, U.one_a, gU]
      rw [cocyc_single, if_neg (lt_irrefl s)]
      decide
    · simp only [U.mul_u, U.one_u, gU]
      funext i
      exact two_add_self _
  anti s t hst := by
    refine U.ext ?_ ?_
    · simp only [U.mul_a, U.mul_u, gU, zU]
      rw [cocyc_single, cocyc_single, cocyc_zero_left]
      rcases lt_or_gt_of_ne hst with h | h
      · rw [if_neg (not_lt_of_gt h), if_pos h]
        decide
      · rw [if_pos h, if_neg (not_lt_of_gt h)]
        decide
    · simp only [U.mul_u, gU, zU]
      rw [zero_add, add_comm]
  zz := by
    refine U.ext ?_ ?_
    · simp only [U.mul_a, U.one_a, zU]
      rw [cocyc_zero_left]
      decide
    · simp only [U.mul_u, U.one_u, zU, add_zero]
  zc s := by
    refine U.ext ?_ ?_
    · simp only [U.mul_a, gU, zU]
      rw [cocyc_zero_left, cocyc_zero_right]
      decide
    · simp only [U.mul_u, gU, zU, zero_add, add_zero]

theorem zU_ne_one : (zU : U m) ≠ 1 := by
  intro h
  have h2 := congrArg U.a h
  simp [zU] at h2

theorem list_prod_u (l : List (U m)) : l.prod.u = (l.map U.u).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.prod_cons, U.mul_u, ih, List.map_cons, List.sum_cons]

/-- The support of `ω` is all of `[m]`. -/
theorem omegaU_u : (omega (gU (m := m))).u = fun _ => 1 := by
  rw [omega, list_prod_u, List.map_ofFn, List.sum_ofFn]
  funext j
  rw [Finset.sum_apply]
  simp [gU, Pi.single_apply]

/-- **A**: `ω` commutes with every letter if and only if `m` is odd (`m ≥ 1`). -/
theorem omegaU_commutes_iff (hm : 1 ≤ m) :
    (∀ s, gU s * omega (gU (m := m)) = omega gU * gU s) ↔ m % 2 = 1 :=
  omega_commutes_iff rel_U zU_ne_one hm

/-- **A**: `ω ω = z^{m(m−1)/2}`. -/
theorem omegaU_sq : omega (gU (m := m)) * omega gU = zU ^ (m * (m - 1) / 2) := by
  rw [omega_sq rel_U, Nat.choose_two_right]

theorem cocyc_ones_add (u : Fin m → ZMod 2) :
    cocyc u (fun _ => 1) + cocyc (fun _ => 1) u = ∑ i, ((m : ZMod 2) - 1) * u i := by
  have h1 : cocyc u (fun _ => 1) = ∑ i, ∑ j, if j < i then u i else 0 := by
    unfold cocyc
    simp only [mul_one]
  have h2 : cocyc (fun _ => 1) u = ∑ i, ∑ j, if i < j then u i else 0 := by
    unfold cocyc
    conv_lhs => rw [Finset.sum_comm]
    simp only [one_mul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have e : ∀ j, ((if j < i then u i else 0) + (if i < j then u i else 0)) =
      u i - if j = i then u i else 0 := by
    intro j
    rcases lt_trichotomy j i with h | h | h
    · rw [if_pos h, if_neg (not_lt_of_gt h), if_neg (ne_of_lt h)]
      ring
    · subst h
      rw [if_neg (lt_irrefl _), if_pos rfl]
      ring
    · rw [if_neg (not_lt_of_gt h), if_pos h, if_neg (ne_of_gt h)]
      ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem cocyc_ones_symm (hodd : m % 2 = 1) (u : Fin m → ZMod 2) :
    cocyc u (fun _ => 1) = cocyc (fun _ => 1) u := by
  have h := cocyc_ones_add u
  have hm1 : (m : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod m 2, hodd, Nat.cast_one]
  rw [hm1, sub_self] at h
  simp only [zero_mul, Finset.sum_const_zero] at h
  linear_combination h - two_add_self (cocyc (fun _ => 1) u)

/-- For `m` odd, `ω` is central in `U m`. -/
theorem omegaU_central (hodd : m % 2 = 1) (y : U m) : y * omega gU = omega gU * y := by
  refine U.ext ?_ ?_
  · simp only [U.mul_a, omegaU_u]
    rw [cocyc_ones_symm hodd]
    ring
  · simp only [U.mul_u, omegaU_u]
    exact add_comm _ _

/-! ## The subgroup `{1, n}` of an involution -/

/-- `{1, n}` for `n n = 1`. -/
def pairSub {H : Type*} [Group H] (n : H) (hn : n * n = 1) : Subgroup H where
  carrier := {x | x = 1 ∨ x = n}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul n)
    · exact Or.inr (mul_one n)
    · exact Or.inl hn
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha <;> rw [ha]
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hn)

theorem mem_pairSub {H : Type*} [Group H] {n : H} {hn : n * n = 1} {x : H} :
    x ∈ pairSub n hn ↔ x = 1 ∨ x = n := Iff.rfl

instance {H : Type*} [Group H] [DecidableEq H] (n : H) (hn : n * n = 1) :
    DecidablePred (· ∈ pairSub n hn) := fun x => decidable_of_iff (x = 1 ∨ x = n) Iff.rfl

theorem pairSub_normal {H : Type*} [Group H] {n : H} (hn : n * n = 1) (hc : ∀ y, y * n = n * y) :
    (pairSub n hn).Normal :=
  ⟨fun x hx y => by
    rcases mem_pairSub.1 hx with h | h <;> rw [h]
    · exact mem_pairSub.2 (Or.inl (by rw [mul_one, mul_inv_cancel]))
    · exact mem_pairSub.2 (Or.inr (by rw [hc y, mul_assoc, mul_inv_cancel, mul_one]))⟩

/-! ## Quotients of `U m` -/

/-- The relations pass to every homomorphic image. -/
theorem Rel.map {M N : Type*} [Monoid M] [Monoid N] {z : M} {g : Fin m → M} (h : Rel z g)
    (f : M →* N) : Rel (f z) (fun s => f (g s)) where
  sq s := by rw [← map_mul, h.sq, map_one]
  anti s t hst := by rw [← map_mul, h.anti s t hst, map_mul, map_mul]
  zz := by rw [← map_mul, h.zz, map_one]
  zc s := by rw [← map_mul, h.zc, map_mul]

theorem omega_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (g : Fin m → M) :
    omega (fun s => f (g s)) = f (omega g) := by
  unfold omega
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem choose_two_even (h4 : m % 4 = 1) : m.choose 2 % 2 = 0 := by
  rw [Nat.choose_two_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  have e : (4 * k + 1) * (4 * k + 1 - 1) / 2 = 2 * (k * (4 * k + 1)) := by
    have : (4 * k + 1) * (4 * k + 1 - 1) = 2 * (2 * (k * (4 * k + 1))) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [e, Nat.mul_mod_right]

theorem omegaU_sq_one (h4 : m % 4 = 1) : omega (gU (m := m)) * omega gU = 1 := by
  rw [omega_sq rel_U]
  exact (zpow_eq_one_iff rel_U zU_ne_one _).2 (choose_two_even h4)

theorem zU_ne_omegaU (hm : 1 ≤ m) : (zU : U m) ≠ omega gU := by
  intro h
  have h2 := congrFun (congrArg U.u h) ⟨0, hm⟩
  rw [omegaU_u] at h2
  simp [zU] at h2

/-- The quotient `U m ⧸ {1, ω}` (for `m ≡ 1 (mod 4)`). -/
abbrev Nomega (h4 : m % 4 = 1) : Subgroup (U m) := pairSub (omega gU) (omegaU_sq_one h4)

instance Nomega_normal (h4 : m % 4 = 1) : (Nomega h4).Normal :=
  pairSub_normal _ (fun y => omegaU_central (by omega) y)

/-- **A, the quotient**: for `m ≥ 1`, a quotient of `U m` (a surjective homomorphism onto a group) in
which `z ≠ 1` and `ω ∈ {1, z}` exists if and only if `m ≡ 1 (mod 4)`. -/
theorem quotient_iff (hm : 1 ≤ m) :
    (∃ (H : Type) (_ : Group H) (f : U m →* H), Function.Surjective f ∧ f zU ≠ 1 ∧
      (f (omega gU) = 1 ∨ f (omega gU) = f zU)) ↔ m % 4 = 1 := by
  constructor
  · rintro ⟨H, _, f, -, hz, h3⟩
    rw [← omega_map f gU] at h3
    exact mod_four_of_rel hm (rel_U.map f) hz h3
  · intro h4
    refine ⟨U m ⧸ Nomega h4, inferInstance, QuotientGroup.mk' _,
      fun x => QuotientGroup.mk_surjective x, ?_, Or.inl ?_⟩
    · rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_pairSub]
      rintro (h | h)
      · exact zU_ne_one h
      · exact zU_ne_omegaU hm h
    · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_pairSub]
      exact Or.inr rfl

theorem omegaU_one : omega (gU (m := 1)) = gU 0 := by
  simp [omega]

theorem gU_ne_omegaU (hm : 2 ≤ m) (s : Fin m) : gU s ≠ omega gU := by
  intro h
  obtain ⟨t, hts⟩ := exists_other hm s
  have h2 := congrFun (congrArg U.u h) t
  rw [omegaU_u] at h2
  simp [gU, Pi.single_apply, hts] at h2

theorem gU_ne_one (s : Fin m) : gU s ≠ 1 := by
  intro h
  have h2 := congrFun (congrArg U.u h) s
  simp [gU] at h2

/-- **A, (E1) in the quotient**: for `m ≥ 1`, a quotient of `U m` in which `z ≠ 1`, `ω ∈ {1, z}` and
no letter is `1` or `z` exists if and only if `m ≡ 1 (mod 4)` and `m ≥ 5`. -/
theorem quotient_E1_iff (hm : 1 ≤ m) :
    (∃ (H : Type) (_ : Group H) (f : U m →* H), Function.Surjective f ∧ f zU ≠ 1 ∧
      (f (omega gU) = 1 ∨ f (omega gU) = f zU) ∧ ∀ s, f (gU s) ≠ 1 ∧ f (gU s) ≠ f zU) ↔
      m % 4 = 1 ∧ 5 ≤ m := by
  constructor
  · rintro ⟨H, _, f, -, hz, h3, hl⟩
    have h4 : m % 4 = 1 := by
      rw [← omega_map f gU] at h3
      exact mod_four_of_rel hm (rel_U.map f) hz h3
    refine ⟨h4, ?_⟩
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    rw [omegaU_one] at h3
    rcases h3 with h3 | h3
    · exact (hl 0).1 h3
    · exact (hl 0).2 h3
  · rintro ⟨h4, h5⟩
    refine ⟨U m ⧸ Nomega h4, inferInstance, QuotientGroup.mk' _,
      fun x => QuotientGroup.mk_surjective x, ?_, Or.inl ?_, fun s => ⟨?_, ?_⟩⟩
    · rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_pairSub]
      rintro (h | h)
      · exact zU_ne_one h
      · exact zU_ne_omegaU hm h
    · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_pairSub]
      exact Or.inr rfl
    · rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_pairSub]
      rintro (h | h)
      · exact gU_ne_one s h
      · exact gU_ne_omegaU (by omega) s h
    · rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, mem_pairSub]
      rintro (h | h)
      · have h2 := congrArg U.a h
        simp only [U.mul_a, U.inv_a, U.one_a, gU, zU] at h2
        rw [cocyc_zero_right, cocyc_single, if_neg (lt_irrefl s)] at h2
        exact absurd h2 (by decide)
      · obtain ⟨t, hts⟩ := exists_other (show 2 ≤ m by omega) s
        have h3 := congrFun (congrArg U.u h) t
        rw [omegaU_u] at h3
        simp [gU, zU, Pi.single_apply, hts] at h3

/-- **A, (E4) in the quotient**: in any quotient of `U m` (`m ≥ 2`) in which `z ≠ 1` and (E4) holds,
`m ≤ 5`. -/
theorem quotient_E4_le_five (hm : 2 ≤ m) {H : Type*} [Group H] (f : U m →* H) (hz : f zU ≠ 1)
    (hE4 : ∀ (x : H) (s : Fin m), x * x = 1 → x * f (gU s) = f (gU s) * x →
      x = 1 ∨ x = f zU ∨ x = f (gU s) ∨ x = f zU * f (gU s)) : m ≤ 5 :=
  le_five_of_E124 hm (rel_U.map f).sq (rel_U.map f).anti hz (fun x _ s => hE4 x s)

/-- **A**: in a quotient of `U m` in which `z ≠ 1`, `ω ∈ {1, z}` and (E4) holds, `m = 5`
(`m ≥ 2`). -/
theorem quotient_E4_eq_five (hm : 2 ≤ m) {H : Type*} [Group H] (f : U m →* H) (hz : f zU ≠ 1)
    (h3 : f (omega gU) = 1 ∨ f (omega gU) = f zU)
    (hE4 : ∀ (x : H) (s : Fin m), x * x = 1 → x * f (gU s) = f (gU s) * x →
      x = 1 ∨ x = f zU ∨ x = f (gU s) ∨ x = f zU * f (gU s)) : m = 5 := by
  have h4 : m % 4 = 1 := by
    rw [← omega_map f gU] at h3
    exact mod_four_of_rel (by omega) (rel_U.map f) hz h3
  have := quotient_E4_le_five hm f hz hE4
  omega

end Problem.Words
