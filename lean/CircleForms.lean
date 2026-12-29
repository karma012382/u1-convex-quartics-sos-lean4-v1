import RealForms

section PartA1

open Finset RealTheory
namespace CircleTheory
open QT

structure Circ {ι : Type*} (T : QT (ι → ℂ)) : Prop where
  inv : ∀ x y z w, T.f (Complex.I • x) (Complex.I • y) (Complex.I • z) (Complex.I • w) = T.f x y z w
  third : ∀ x, 3 * T.f x x (Complex.I • x) (Complex.I • x) = T.f x x x x

section core
variable {ι : Type*} {T : QT (ι → ℂ)}

lemma II (x : ι → ℂ) : Complex.I • Complex.I • x = (-1 : ℝ) • x := by
  ext j; simp [← mul_assoc]

lemma Circ.inv2 (h : Circ T) (x y z w : ι → ℂ) :
    T.f (Complex.I • x) (Complex.I • y) z w = T.f x y (Complex.I • z) (Complex.I • w) := by
  rw [← h.inv x y, II, II, T.smul3, T.smul4]; ring

noncomputable def b (T : QT (ι → ℂ)) (x y : ι → ℂ) : ℝ := T.f x x y y + T.f x x (Complex.I • y) (Complex.I • y)

lemma b_comm (h : Circ T) (x y : ι → ℂ) : b T x y = b T y x := by
  unfold b
  rw [T.swap x x y y, ← h.inv2 x x y y, T.swap (Complex.I • x)]

lemma b_self (h : Circ T) (x : ι → ℂ) : b T x x = 4 / 3 * T.f x x x x := by
  unfold b; have := h.third x; linarith

lemma b_nonneg (hT : T.Conv) (x y : ι → ℂ) : 0 ≤ b T x y := add_nonneg (hT _ _) (hT _ _)

lemma F_I (h : Circ T) (x : ι → ℂ) :
    T.f (Complex.I • x) (Complex.I • x) (Complex.I • x) (Complex.I • x) = T.f x x x x := h.inv x x x x

lemma pair_bound (hT : T.Conv) (h : Circ T) (x y : ι → ℂ) (s t m : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : 0 < m) :
    b T x y * (s * t) ≤ m * (T.f x x x x * s ^ 2) + m⁻¹ * (T.f y y y y * t ^ 2) := by
  have key : ∀ y' : ι → ℂ, T.f y' y' y' y' = T.f y y y y → 2 * (T.f x x y' y' * (s * t)) ≤
      m * (T.f x x x x * s ^ 2) + m⁻¹ * (T.f y y y y * t ^ 2) := by
    intro y' hy'
    have h1 := hT (Real.sqrt (Real.sqrt m * s) • x + Real.sqrt ((Real.sqrt m)⁻¹ * t) • y')
      (Real.sqrt (Real.sqrt m * s) • x - Real.sqrt ((Real.sqrt m)⁻¹ * t) • y')
    rw [T.pair_id] at h1
    simp only [T.smul1, T.smul2, T.smul3, T.smul4, hy'] at h1
    have hq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have e1 := Real.mul_self_sqrt (mul_nonneg hq.le hs)
    have e2 := Real.mul_self_sqrt (mul_nonneg (inv_nonneg.mpr hq.le) ht)
    have e3 := Real.mul_self_sqrt hm.le
    generalize Real.sqrt (Real.sqrt m * s) = p at h1 e1
    generalize Real.sqrt ((Real.sqrt m)⁻¹ * t) = q at h1 e2
    have a1 : p * (p * (p * (p * T.f x x x x))) = m * (T.f x x x x * s ^ 2) := by
      calc _ = (p * p) * (p * p) * T.f x x x x := by ring
        _ = (Real.sqrt m * Real.sqrt m) * (T.f x x x x * s ^ 2) := by rw [e1]; ring
        _ = _ := by rw [e3]
    have a2 : q * (q * (q * (q * T.f y y y y))) = m⁻¹ * (T.f y y y y * t ^ 2) := by
      calc _ = (q * q) * (q * q) * T.f y y y y := by ring
        _ = (Real.sqrt m * Real.sqrt m)⁻¹ * (T.f y y y y * t ^ 2) := by rw [e2, mul_inv]; ring
        _ = _ := by rw [e3]
    have a3 : p * (p * (q * (q * T.f x x y' y'))) = T.f x x y' y' * (s * t) := by
      calc _ = (p * p) * (q * q) * T.f x x y' y' := by ring
        _ = (Real.sqrt m * (Real.sqrt m)⁻¹) * (T.f x x y' y' * (s * t)) := by rw [e1, e2]; ring
        _ = _ := by rw [mul_inv_cancel₀ hq.ne', one_mul]
    rw [a1, a2, a3] at h1; linarith
  have k1 := key y rfl
  have k2 := key (Complex.I • y) (F_I h y)
  unfold b; linarith

lemma cv (hT : T.Conv) (h : Circ T) {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ι → ℂ) (y z : κ → ℝ) :
    0 ≤ ∑ a, ∑ c, (y a ^ 2 * z c ^ 2 + 2 * (y a * z a) * (y c * z c)) * (2 * b T (w a) (w c))
      - 4 * ∑ a, (y a * z a) ^ 2 * T.f (w a) (w a) (w a) (w a) := by
  have h1 := T.sign_avg hT (κ := κ ⊕ κ) (Sum.elim (fun a => y a • w a) (fun a => y a • Complex.I • w a))
    (Sum.elim (fun a => z a • w a) (fun a => z a • Complex.I • w a)) univ 0 0
  simp only [T.zero1, T.zero3, mul_zero, add_zero, sum_const_zero, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, T.smul1, T.smul2, T.smul3, T.smul4, ← sum_add_distrib, zero_add] at h1
  refine h1.trans_eq ?_
  congr 1
  · refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    unfold b
    rw [h.inv2 (w a) (w a) (w c) (w c), h.inv (w a) (w a) (w c) (w c),
      h.inv (w a) (w c) (w a) (w c), T.s23 (w a) (w c) (w a) (w c),
      T.s23 (Complex.I • w a) (w c) (Complex.I • w a) (w c), h.inv2 (w a) (w a) (w c) (w c),
      T.s23 (w a) (Complex.I • w c) (w a) (Complex.I • w c)]
    ring
  · rw [mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [h.inv]; ring
end core
end CircleTheory

end PartA1

section PartA2

open Finset RealTheory
namespace CircleTheory
open QT
variable {ι : Type*} {T : QT (ι → ℂ)}

lemma opp_bound (hT : T.Conv) (h : Circ T) {κ : Type*} [Fintype κ] [DecidableEq κ] (hn : Fintype.card κ ≤ 4)
    (w : κ → ι → ℂ) (v : κ → ℝ) :
    ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c| - v a * v c)
      ≤ 8 * ∑ a, T.f (w a) (w a) (w a) (w a) * v a ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F : κ → ℝ, ∀ a, F a = T.f (w a) (w a) (w a) (w a) * v a ^ 2 := ⟨_, fun _ => rfl⟩
  have hF0 : ∀ a, 0 ≤ F a := fun a => by rw [hF]; exact mul_nonneg (hT _ _) (sq_nonneg _)
  set S : Finset κ := univ.filter fun a => 0 ≤ v a with hS
  have hcard : S.card + Sᶜ.card ≤ 4 := by rw [card_add_card_compl]; exact hn
  have mS : ∀ a ∈ S, |v a| = v a := fun a ha => abs_of_nonneg (by simpa [hS] using ha)
  have mN : ∀ a ∈ Sᶜ, |v a| = -v a := fun a ha => abs_of_neg (by simpa [hS] using ha)
  obtain ⟨P, hP⟩ : ∃ P : κ → κ → ℝ, ∀ a c, P a c = b T (w a) (w c) * (|v a| * |v c|) := ⟨_, fun _ _ => rfl⟩
  have Ps : ∀ a c, P a c = P c a := fun a c => by rw [hP, hP, b_comm h]; ring
  have split : ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c| - v a * v c) = 4 * ∑ a ∈ S, ∑ c ∈ Sᶜ, P a c := by
    have g : ∀ a, ∑ c, b T (w a) (w c) * (|v a| * |v c| - v a * v c) =
        if a ∈ S then 2 * ∑ c ∈ Sᶜ, P a c else 2 * ∑ c ∈ S, P a c := by
      intro a
      rw [← sum_add_sum_compl S]
      split_ifs with ha
      · rw [sum_eq_zero fun c hc => by rw [mS a ha, mS c hc]; ring, zero_add, mul_sum]
        exact sum_congr rfl fun c hc => by rw [hP, mS a ha, mN c hc]; ring
      · have ha' : a ∈ Sᶜ := by simpa using ha
        rw [add_comm, sum_eq_zero fun c hc => by rw [mN a ha', mN c hc]; ring, zero_add, mul_sum]
        exact sum_congr rfl fun c hc => by rw [hP, mN a ha', mS c hc]; ring
    rw [sum_congr rfl fun a _ => g a, ← sum_add_sum_compl S,
      sum_congr rfl fun a ha => ite_eq_left ha, sum_congr (s₁ := Sᶜ) rfl fun a ha => ite_eq_right (by simpa using ha),
      ← mul_sum, ← mul_sum, sum_comm (s := Sᶜ), sum_congr rfl fun a _ => sum_congr rfl fun c _ => Ps c a]
    ring
  have hsum : ∑ a, T.f (w a) (w a) (w a) (w a) * v a ^ 2 = ∑ a ∈ S, F a + ∑ a ∈ Sᶜ, F a := by
    rw [sum_add_sum_compl]; exact sum_congr rfl fun a _ => (hF a).symm
  rw [split, hsum]
  have R1 : 0 ≤ ∑ a ∈ S, F a := sum_nonneg fun a _ => hF0 a
  have R2 : 0 ≤ ∑ a ∈ Sᶜ, F a := sum_nonneg fun a _ => hF0 a
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [card_eq_zero.mp h0, sum_empty]; simp only [compl_empty, sum_empty, zero_add, mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun a _ => hF0 a)
  · obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (S.card : ℝ) / 2 := ⟨_, rfl⟩
    have hp : (0:ℝ) < S.card := by exact_mod_cast h0
    have hm0 : 0 < m := by rw [hm]; linarith
    have q : ∀ a c, P a c ≤ m * F a + m⁻¹ * F c := by
      intro a c
      have := pair_bound hT h (w a) (w c) |v a| |v c| m (abs_nonneg _) (abs_nonneg _) hm0
      rwa [sq_abs, sq_abs, ← hF, ← hF, ← hP] at this
    have tot : ∑ a ∈ S, ∑ c ∈ Sᶜ, P a c ≤ (Sᶜ.card : ℝ) * m * ∑ a ∈ S, F a + (S.card : ℝ) * m⁻¹ * ∑ c ∈ Sᶜ, F c := by
      refine (sum_le_sum fun a _ => sum_le_sum fun c _ => q a c).trans_eq ?_
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    have e1 : (S.card : ℝ) * m⁻¹ = 2 := by rw [hm]; field_simp
    have e2 : (Sᶜ.card : ℝ) * m ≤ 2 := by
      have hc : (S.card : ℝ) + Sᶜ.card ≤ 4 := by exact_mod_cast hcard
      rw [hm]; nlinarith [sq_nonneg ((S.card : ℝ) - Sᶜ.card)]
    rw [e1] at tot
    have := mul_le_mul_of_nonneg_right e2 R1
    linarith

theorem core (hT : T.Conv) (h : Circ T) {κ : Type*} [Fintype κ] [DecidableEq κ] (hn : Fintype.card κ ≤ 4)
    (w : κ → ι → ℂ) (r : ℝ) (hr : ∀ a, ∑ c, b T (w a) (w c) = r) (v : κ → ℝ) :
    0 ≤ ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) + r / 3 * ∑ a, v a ^ 2 := by
  have c2 := opp_bound hT h hn w v
  have c1 := cv hT h w (fun a => Real.sqrt |v a|) (fun a => if 0 ≤ v a then Real.sqrt |v a| else -Real.sqrt |v a|)
  have e0 : ∀ a, Real.sqrt |v a| * (if 0 ≤ v a then Real.sqrt |v a| else -Real.sqrt |v a|) = v a := by
    intro a
    split_ifs with ha
    · rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg ha]
    · rw [mul_neg, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg (not_le.mp ha), neg_neg]
  have e1 : ∀ a, (if 0 ≤ v a then Real.sqrt |v a| else -Real.sqrt |v a|) ^ 2 = |v a| := by
    intro a; split_ifs
    · exact Real.sq_sqrt (abs_nonneg _)
    · rw [neg_sq]; exact Real.sq_sqrt (abs_nonneg _)
  have e2 : ∀ a, Real.sqrt |v a| ^ 2 = |v a| := fun a => Real.sq_sqrt (abs_nonneg _)
  simp only [e0, e1, e2] at c1
  have c3 : 0 ≤ ∑ a, ∑ c, b T (w a) (w c) * (|v a| - |v c|) ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun c _ => mul_nonneg (b_nonneg hT _ _) (sq_nonneg _)
  have g1 : ∑ a, ∑ c, b T (w a) (w c) * v a ^ 2 = r * ∑ a, v a ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [← sum_mul, hr]
  have g2 : ∑ a, ∑ c, b T (w a) (w c) * v c ^ 2 = r * ∑ a, v a ^ 2 := by
    rw [sum_comm, ← g1]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [b_comm h]
  have x1 : ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c| - v a * v c)
      = ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c|) - ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) := by
    simp only [mul_sub, sum_sub_distrib]
  have x2 : ∑ a, ∑ c, (|v a| * |v c| + 2 * v a * v c) * (2 * b T (w a) (w c))
      = 2 * ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c|) + 4 * ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  have x3 : ∑ a, ∑ c, b T (w a) (w c) * (|v a| - |v c|) ^ 2
      = 2 * (r * ∑ a, v a ^ 2) - 2 * ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c|) := by
    have : ∑ a, ∑ c, b T (w a) (w c) * (|v a| - |v c|) ^ 2 = ∑ a, ∑ c, b T (w a) (w c) * v a ^ 2
        + ∑ a, ∑ c, b T (w a) (w c) * v c ^ 2 - 2 * ∑ a, ∑ c, b T (w a) (w c) * (|v a| * |v c|) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by
        rw [← sq_abs (v a), ← sq_abs (v c)]; ring
    rw [this, g1, g2]; ring
  have x4 : ∑ a, v a ^ 2 * T.f (w a) (w a) (w a) (w a) = ∑ a, T.f (w a) (w a) (w a) (w a) * v a ^ 2 :=
    sum_congr rfl fun a _ => mul_comm _ _
  rw [x1] at c2; rw [x3] at c3
  rw [show (∑ a, ∑ c, (|v a| * |v c| + 2 * v a * v c) * (2 * b T (w a) (w c))) = _ from x2, x4] at c1
  linarith

theorem core_trace (hT : T.Conv) (h : Circ T) {κ : Type*} [Fintype κ] [DecidableEq κ] (hn : Fintype.card κ ≤ 4)
    (w : κ → ι → ℂ) (r : ℝ) (hr0 : 0 ≤ r) (hr : ∀ a, ∑ c, b T (w a) (w c) = r) (v : κ → ℝ) :
    r / 3 * ((∑ a, v a) ^ 2 - ∑ a, v a ^ 2) ≤ ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) := by
  rcases isEmpty_or_nonempty κ with he | he
  · simp
  · have hm : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hm4 : (Fintype.card κ : ℝ) ≤ 4 := by exact_mod_cast hn
    obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = Fintype.card κ := ⟨_, rfl⟩
    rw [← hmd] at hm hm4
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (∑ a, v a) / m := ⟨_, rfl⟩
    have hsm : ∑ a, v a = m * s := by rw [hs]; field_simp
    have k := core hT h hn w r hr fun a => v a - s
    have t1 : ∑ a, (v a - s) ^ 2 = ∑ a, v a ^ 2 - m * s ^ 2 := by
      have : ∑ a, (v a - s) ^ 2 = ∑ a, v a ^ 2 - 2 * s * ∑ a, v a + ∑ _a : κ, s ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
      rw [this, hsm, sum_const, card_univ, nsmul_eq_mul, ← hmd]; ring
    have r1 : ∑ a, ∑ c, b T (w a) (w c) * v a = r * ∑ a, v a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [← sum_mul, hr]
    have r2 : ∑ a, ∑ c, b T (w a) (w c) * v c = r * ∑ a, v a := by
      rw [sum_comm, ← r1]; exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [b_comm h]
    have r3 : ∑ a, ∑ c, b T (w a) (w c) = m * r := by
      rw [sum_congr rfl fun a _ => hr a, sum_const, card_univ, nsmul_eq_mul, ← hmd]
    have t2 : ∑ a, ∑ c, b T (w a) (w c) * ((v a - s) * (v c - s))
        = ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) - m * r * s ^ 2 := by
      have : ∑ a, ∑ c, b T (w a) (w c) * ((v a - s) * (v c - s)) = ∑ a, ∑ c, b T (w a) (w c) * (v a * v c)
          - s * ∑ a, ∑ c, b T (w a) (w c) * v a - s * ∑ a, ∑ c, b T (w a) (w c) * v c
          + s ^ 2 * ∑ a, ∑ c, b T (w a) (w c) := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
      rw [this, r1, r2, r3, hsm]; ring
    rw [t1, t2] at k
    rw [hsm]
    have k2 : 0 ≤ r * m * s ^ 2 * (4 - m) := mul_nonneg (by positivity) (by linarith)
    nlinarith
end CircleTheory

end PartA2

section PartA3

open Finset RealTheory
namespace CircleTheory
open QT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def ofV : (ι ⊕ ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := ⟨x (Sum.inl i), x (Sum.inr i)⟩
  map_add' x y := by ext i; apply Complex.ext <;> simp
  map_smul' c x := by ext i; apply Complex.ext <;> simp

noncomputable def toV : (ι → ℂ) →ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun z := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

omit [Fintype ι] [DecidableEq ι] in
lemma of_to (z : ι → ℂ) : ofV (toV z) = z := by ext i; apply Complex.ext <;> simp [ofV, toV]

omit [Fintype ι] [DecidableEq ι] in
lemma to_of (x : ι ⊕ ι → ℝ) : toV (ofV x) = x := by ext i; cases i <;> simp [ofV, toV]

omit [Fintype ι] [DecidableEq ι] in
lemma cont_toV : Continuous (toV : (ι → ℂ) → (ι ⊕ ι → ℝ)) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl i => exact Complex.continuous_re.comp (continuous_apply i)
  | inr i => exact Complex.continuous_im.comp (continuous_apply i)

omit [DecidableEq ι] in
lemma norm_le (z : ι → ℂ) : ‖z‖ ≤ 2 * ‖(toV z : ι ⊕ ι → ℝ)‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : |(z i).re| ≤ ‖(toV z : ι ⊕ ι → ℝ)‖ := norm_le_pi_norm (toV z : ι ⊕ ι → ℝ) (Sum.inl i)
  have h2 : |(z i).im| ≤ ‖(toV z : ι ⊕ ι → ℝ)‖ := norm_le_pi_norm (toV z : ι ⊕ ι → ℝ) (Sum.inr i)
  linarith [Complex.norm_le_abs_re_add_abs_im (z i)]

noncomputable def row (S : ι → ι → ℂ) : ι ⊕ ι → ι → ℂ := Sum.elim S fun k => Complex.I • S k

noncomputable def Ph (T : QT (ι → ℂ)) (S : ι → ι → ℂ) : ℝ :=
  ∑ l, ∑ k, T.f (row S k) (row S k) (row S l) (row S l)

lemma contC (T : QT (ι → ℂ)) : Continuous fun v : (ι → ℂ) × (ι → ℂ) => T.f v.1 v.1 v.2 v.2 := by
  have h : (fun v : (ι → ℂ) × (ι → ℂ) => T.f v.1 v.1 v.2 v.2) = fun v =>
      (T.comp ofV).f (toV v.1) (toV v.1) (toV v.2) (toV v.2) := by
    funext v; show _ = T.f (ofV (toV v.1)) (ofV (toV v.1)) (ofV (toV v.2)) (ofV (toV v.2))
    rw [of_to, of_to]
  rw [h]
  exact (T.comp ofV).cont.comp ((cont_toV.comp continuous_fst).prodMk (cont_toV.comp continuous_snd))

lemma lowerC (T : QT (ι → ℂ)) (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x, μ * ‖x‖ ^ 4 ≤ T.f x x x x := by
  obtain ⟨μ, hμ, h⟩ := (T.comp ofV).lower fun x hx => hpd _ fun h => hx (by rw [← to_of x, h, map_zero])
  refine ⟨μ / 16, by positivity, fun x => ?_⟩
  have h1 := h (toV x)
  have h2 : (T.comp ofV).f (toV x) (toV x) (toV x) (toV x) = T.f x x x x := by
    show T.f (ofV (toV x)) (ofV (toV x)) (ofV (toV x)) (ofV (toV x)) = _; rw [of_to]
  rw [h2] at h1
  have h3 : ‖x‖ ^ 4 ≤ (2 * ‖(toV x : ι ⊕ ι → ℝ)‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_le x) 4
  rw [mul_pow] at h3
  nlinarith

lemma exists_minC (T : QT (ι → ℂ)) (hT : T.Conv) (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) :
    ∃ S : Matrix ι ι ℂ, S.det = 1 ∧ ∀ M : Matrix ι ι ℂ, M.det = 1 → Ph T S ≤ Ph T M := by
  obtain ⟨μ, hμ, hlow⟩ := lowerC T hpd
  have hrc : ∀ k, Continuous fun M : ι → ι → ℂ => row M k := by
    intro k
    cases k with
    | inl k => exact continuous_apply k
    | inr k => exact (continuous_apply k).const_smul Complex.I
  have hcP : Continuous fun M : ι → ι → ℂ => Ph T M := by
    unfold Ph
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => ?_
    exact (contC T).comp ((hrc k).prodMk (hrc l))
  have hcd : Continuous fun M : ι → ι → ℂ => Matrix.det (Matrix.of M) :=
    Continuous.matrix_det (by exact continuous_id)
  set c := Ph T (1 : Matrix ι ι ℂ) with hc
  set K : Set (ι → ι → ℂ) := {M | Matrix.det (Matrix.of M) = 1 ∧ Ph T M ≤ c} with hK
  have hclosed : IsClosed K :=
    (isClosed_eq hcd continuous_const).inter (isClosed_le hcP continuous_const)
  have hrow : ∀ M : ι → ι → ℂ, ∀ i, T.f (M i) (M i) (M i) (M i) ≤ Ph T M := by
    intro M i
    calc T.f (M i) (M i) (M i) (M i)
        ≤ ∑ k, T.f (row M k) (row M k) (row M (Sum.inl i)) (row M (Sum.inl i)) :=
          single_le_sum (f := fun k => T.f (row M k) (row M k) (row M (Sum.inl i)) (row M (Sum.inl i)))
            (fun k _ => hT _ _) (mem_univ (Sum.inl i))
      _ ≤ Ph T M := single_le_sum (f := fun l => ∑ k, T.f (row M k) (row M k) (row M l) (row M l))
          (fun l _ => sum_nonneg fun k _ => hT _ _) (mem_univ (Sum.inl i))
  have hsub : K ⊆ Metric.closedBall 0 (1 + |c| / μ) := by
    rintro M ⟨-, hM⟩
    rw [mem_closedBall_zero_iff]
    have hR : 0 ≤ 1 + |c| / μ := by positivity
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    have h1 := (hlow (M i)).trans ((hrow M i).trans (hM.trans (le_abs_self c)))
    have h2 : ‖M i‖ ^ 4 ≤ |c| / μ := by rw [le_div_iff₀ hμ]; linarith
    by_cases h : ‖M i‖ ≤ 1
    · have : 0 ≤ |c| / μ := by positivity
      linarith
    · have h' : 1 ≤ ‖M i‖ := (not_le.mp h).le
      have := le_self_pow₀ h' (show (4:ℕ) ≠ 0 by norm_num)
      linarith
  have hcomp : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨(1 : Matrix ι ι ℂ), Matrix.det_one, le_rfl⟩
  obtain ⟨S, hS, hmin⟩ := hcomp.exists_isMinOn hne hcP.continuousOn
  refine ⟨Matrix.of S, hS.1, fun M hM => ?_⟩
  by_cases h : Ph T M ≤ c
  · exact hmin (show M ∈ K from ⟨hM, h⟩)
  · exact hS.2.trans (not_le.mp h).le

lemma line {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] (T : QT V) (A B : κ → V)
    (hmin : ∀ t : ℝ, ∑ l, ∑ k, T.f (A k) (A k) (A l) (A l)
      ≤ ∑ l, ∑ k, T.f (A k + t • B k) (A k + t • B k) (A l + t • B l) (A l + t • B l)) :
    ∑ l, ∑ k, T.f (A k) (A k) (A l) (B l) = 0 := by
  have sw : ∑ l, ∑ k, T.f (A k) (B k) (A l) (A l) = ∑ l, ∑ k, T.f (A k) (A k) (A l) (B l) := by
    rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => T.swap _ _ _ _
  have main : ∀ t : ℝ, -1 < t → 0 ≤ (4 * ∑ l, ∑ k, T.f (A k) (A k) (A l) (B l)) * t
      + (∑ l, ∑ k, (T.f (B k) (B k) (A l) (A l) + 4 * T.f (A k) (B k) (A l) (B l) + T.f (A k) (A k) (B l) (B l))) * t ^ 2
      + (∑ l, ∑ k, (2 * T.f (B k) (B k) (A l) (B l) + 2 * T.f (A k) (B k) (B l) (B l))) * t ^ 3
      + (∑ l, ∑ k, T.f (B k) (B k) (B l) (B l)) * t ^ 4 := by
    intro t _
    have h := hmin t
    have e : ∑ l, ∑ k, T.f (A k + t • B k) (A k + t • B k) (A l + t • B l) (A l + t • B l)
        = ∑ l, ∑ k, T.f (A k) (A k) (A l) (A l)
        + (2 * ∑ l, ∑ k, T.f (A k) (B k) (A l) (A l) + 2 * ∑ l, ∑ k, T.f (A k) (A k) (A l) (B l)) * t
        + (∑ l, ∑ k, (T.f (B k) (B k) (A l) (A l) + 4 * T.f (A k) (B k) (A l) (B l) + T.f (A k) (A k) (B l) (B l))) * t ^ 2
        + (∑ l, ∑ k, (2 * T.f (B k) (B k) (A l) (B l) + 2 * T.f (A k) (B k) (B l) (B l))) * t ^ 3
        + (∑ l, ∑ k, T.f (B k) (B k) (B l) (B l)) * t ^ 4 := by
      simp only [mul_sum, add_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      simp only [T.add1, T.add2, T.add3, T.add4, T.smul1, T.smul2, T.smul3, T.smul4]
      rw [T.s12 (B k) (A k) (A l) (A l), T.s12 (B k) (A k) (A l) (B l), T.s12 (B k) (A k) (B l) (A l),
        T.s12 (B k) (A k) (B l) (B l), T.s34 (A k) (A k) (B l) (A l), T.s34 (A k) (B k) (B l) (A l),
        T.s34 (B k) (B k) (B l) (A l)]
      ring
    rw [e, sw] at h; linarith
  have := first_order _ _ _ _ main
  linarith
end CircleTheory

end PartA3

section PartA4

open Finset RealTheory
namespace CircleTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Jr (x : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => -x (Sum.inr i)) fun i => x (Sum.inl i)

lemma specJ (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hA : A.IsSymm)
    (h1 : ∀ i j, A (Sum.inr i) (Sum.inr j) = A (Sum.inl i) (Sum.inl j))
    (h2 : ∀ i j, A (Sum.inl i) (Sum.inr j) = -A (Sum.inr i) (Sum.inl j)) :
    ∃ (l : ι → ℝ) (w : ι → ι ⊕ ι → ℝ), ∃ W : ι ⊕ ι → ι ⊕ ι → ℝ, W = Sum.elim w (fun a => Jr (w a)) ∧
      (∀ i j, A i j = ∑ a, Sum.elim l l a * (W a i * W a j)) ∧
      (∀ i j, ∑ a, W a i * W a j = if i = j then 1 else 0) ∧
      (∀ a c, ∑ i, W a i * W c i = if a = c then 1 else 0) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℂ, ∀ i j, M i j = ⟨A (Sum.inl i) (Sum.inl j), A (Sum.inr i) (Sum.inl j)⟩ :=
    ⟨Matrix.of fun i j => _, fun _ _ => rfl⟩
  have hH : M.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, hM, hM]
    apply Complex.ext
    · simp [hA.apply (Sum.inl i) (Sum.inl j)]
    · have := h2 j i
      rw [hA.apply (Sum.inr i) (Sum.inl j)] at this
      simp; linarith
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have u1 : (hH.eigenvectorUnitary : Matrix ι ι ℂ) * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  have u2 : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  generalize (hH.eigenvectorUnitary : Matrix ι ι ℂ) = U at hs u1 u2
  generalize hH.eigenvalues = l at hs
  have es : ∀ i j, M i j = ∑ a, (l a : ℂ) * (U i a * (starRingEnd ℂ) (U j a)) := by
    intro i j
    have := congrFun (congrFun hs i) j
    rw [this, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp; ring
  have e1 : ∀ i j, ∑ a, U i a * (starRingEnd ℂ) (U j a) = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun u1 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  have e2 : ∀ a c, ∑ i, (starRingEnd ℂ) (U i a) * U i c = if a = c then 1 else 0 := by
    intro a c
    have := congrFun (congrFun u2 a) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  have e1r : ∀ i j, ∑ a, ((U i a).re * (U j a).re + (U i a).im * (U j a).im) = if i = j then 1 else 0 := by
    intro i j
    have := congrArg Complex.re (e1 i j)
    rw [Complex.re_sum] at this
    rw [show (if i = j then (1:ℝ) else 0) = (if i = j then (1:ℂ) else 0).re by split_ifs <;> simp, ← this]
    exact sum_congr rfl fun a _ => by simp
  have e1i : ∀ i j, ∑ a, ((U i a).im * (U j a).re - (U i a).re * (U j a).im) = 0 := by
    intro i j
    have := congrArg Complex.im (e1 i j)
    rw [Complex.im_sum] at this
    rw [show (0:ℝ) = (if i = j then (1:ℂ) else 0).im by split_ifs <;> simp, ← this]
    exact sum_congr rfl fun a _ => by simp; ring
  have e2r : ∀ a c, ∑ i, ((U i a).re * (U i c).re + (U i a).im * (U i c).im) = if a = c then 1 else 0 := by
    intro a c
    have := congrArg Complex.re (e2 a c)
    rw [Complex.re_sum] at this
    rw [show (if a = c then (1:ℝ) else 0) = (if a = c then (1:ℂ) else 0).re by split_ifs <;> simp, ← this]
    exact sum_congr rfl fun i _ => by simp
  have e2i : ∀ a c, ∑ i, ((U i a).re * (U i c).im - (U i a).im * (U i c).re) = 0 := by
    intro a c
    have := congrArg Complex.im (e2 a c)
    rw [Complex.im_sum] at this
    rw [show (0:ℝ) = (if a = c then (1:ℂ) else 0).im by split_ifs <;> simp, ← this]
    exact sum_congr rfl fun i _ => by simp; ring
  have er : ∀ i j, A (Sum.inl i) (Sum.inl j) = ∑ a, l a * ((U i a).re * (U j a).re + (U i a).im * (U j a).im) := by
    intro i j
    have := congrArg Complex.re (es i j)
    rw [hM, Complex.re_sum] at this
    rw [show A (Sum.inl i) (Sum.inl j) = _ from this]
    exact sum_congr rfl fun a _ => by simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have ei : ∀ i j, A (Sum.inr i) (Sum.inl j) = ∑ a, l a * ((U i a).im * (U j a).re - (U i a).re * (U j a).im) := by
    intro i j
    have := congrArg Complex.im (es i j)
    rw [hM, Complex.im_sum] at this
    rw [show A (Sum.inr i) (Sum.inl j) = _ from this]
    exact sum_congr rfl fun a _ => by simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  refine ⟨l, fun a => Sum.elim (fun i => (U i a).re) fun i => (U i a).im, _, rfl, fun i j => ?_, fun i j => ?_, fun a c => ?_⟩
  · rw [Fintype.sum_sum_type, ← sum_add_distrib]
    rcases i with i | i <;> rcases j with j | j
    · rw [er]; exact sum_congr rfl fun a _ => by simp [Jr]; ring
    · rw [h2, ei, ← sum_neg_distrib]; exact sum_congr rfl fun a _ => by simp [Jr]; ring
    · rw [ei]; exact sum_congr rfl fun a _ => by simp [Jr]; ring
    · rw [h1, er]; exact sum_congr rfl fun a _ => by simp [Jr]; ring
  · rw [Fintype.sum_sum_type, ← sum_add_distrib]
    rcases i with i | i <;> rcases j with j | j
    · simp only [Sum.inl.injEq]; rw [← e1r]; exact sum_congr rfl fun a _ => by simp [Jr]
    · simp only [reduceCtorEq, ite_false]; rw [← neg_zero, ← e1i i j, ← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by simp [Jr]; ring
    · simp only [reduceCtorEq, ite_false]; rw [← e1i i j]
      exact sum_congr rfl fun a _ => by simp [Jr]; ring
    · simp only [Sum.inr.injEq]; rw [← e1r]; exact sum_congr rfl fun a _ => by simp [Jr]; ring
  · rw [Fintype.sum_sum_type, ← sum_add_distrib]
    rcases a with a | a <;> rcases c with c | c
    · simp only [Sum.inl.injEq]; rw [← e2r]; exact sum_congr rfl fun i _ => by simp
    · simp only [reduceCtorEq, ite_false]; rw [← neg_zero, ← e2i a c, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by simp [Jr]; ring
    · simp only [reduceCtorEq, ite_false]; rw [← e2i a c]
      exact sum_congr rfl fun i _ => by simp [Jr]; ring
    · simp only [Sum.inr.injEq]; rw [← e2r]; exact sum_congr rfl fun i _ => by simp [Jr]; ring
end CircleTheory

end PartA4

section PartA6

open Finset RealTheory
namespace CircleTheory
open QT

lemma ext_diag {V : Type*} [AddCommGroup V] [Module ℝ V] (T T' : QT V)
    (h : ∀ x, T.f x x x x = T'.f x x x x) : ∀ x y z w, T.f x y z w = T'.f x y z w := by
  have s1 : ∀ x y, T.f x x y y = T'.f x x y y := by
    intro x y
    have key : ∀ S : QT V, S.f (x + y) (x + y) (x + y) (x + y) + S.f (x - y) (x - y) (x - y) (x - y)
        = 2 * S.f x x x x + 2 * S.f y y y y + 12 * S.f x x y y := by
      intro S
      rw [S.two x y x y, S.swap y y x x, S.s23 x y x y]; ring
    have a := key T; have b := key T'
    rw [h, h, h, h, b] at a; linarith
  have s2 : ∀ x z y, T.f x z y y = T'.f x z y y := by
    intro x z y
    have a := s1 (x + z) y
    simp only [T.add1, T.add2, T'.add1, T'.add2] at a
    rw [T.s12 z x, T'.s12 z x, s1 x, s1 z] at a; linarith
  intro x y z w
  have a := s2 x y (z + w)
  simp only [T.add3, T.add4, T'.add3, T'.add4] at a
  rw [T.s34 x y w z, T'.s34 x y w z, s2 x y z, s2 x y w] at a; linarith

lemma circ_of_inv {ι : Type*} (T : QT (ι → ℂ))
    (h : ∀ c : ℂ, ‖c‖ = 1 → ∀ x, T.f (c • x) (c • x) (c • x) (c • x) = T.f x x x x) : Circ T := by
  have hI : ∀ x, T.f (Complex.I • x) (Complex.I • x) (Complex.I • x) (Complex.I • x) = T.f x x x x :=
    h Complex.I (by simp)
  refine ⟨?_, fun x => ?_⟩
  · let L : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) :=
      { toFun := fun x => Complex.I • x
        map_add' := fun x y => smul_add _ _ _
        map_smul' := fun c x => smul_comm _ _ _ }
    exact ext_diag (T.comp L) T hI
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s * s = 1 / 2 := ⟨Real.sqrt (1 / 2), Real.mul_self_sqrt (by norm_num)⟩
    have n1 : ‖(⟨s, s⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; linarith
    have n2 : ‖(⟨s, -s⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; linarith
    have e1 : (⟨s, s⟩ : ℂ) • x = s • (x + Complex.I • x) := by
      ext j
      apply Complex.ext
      · simp; ring
      · simp
    have e2 : (⟨s, -s⟩ : ℂ) • x = s • (x - Complex.I • x) := by
      ext j
      apply Complex.ext
      · simp; ring
      · simp; ring
    have k1 := h _ n1 x; have k2 := h _ n2 x
    rw [e1] at k1; rw [e2] at k2
    simp only [T.smul1, T.smul2, T.smul3, T.smul4] at k1 k2
    have t := T.two x (Complex.I • x) x (Complex.I • x)
    rw [T.swap (Complex.I • x) (Complex.I • x) x x, T.s23 x (Complex.I • x) x (Complex.I • x), hI] at t
    have q : s * (s * (s * s)) = 1 / 4 := by rw [hs, ← mul_assoc, hs]; norm_num
    have k1' : 1 / 4 * T.f (x + Complex.I • x) (x + Complex.I • x) (x + Complex.I • x) (x + Complex.I • x) = T.f x x x x := by
      rw [← k1, ← q]; ring
    have k2' : 1 / 4 * T.f (x - Complex.I • x) (x - Complex.I • x) (x - Complex.I • x) (x - Complex.I • x) = T.f x x x x := by
      rw [← k2, ← q]; ring
    linarith

theorem all_of_pdC
    (pd : ∀ n : ℕ, n ≤ 4 → ∀ T : QT (Fin n → ℂ), T.Conv → Circ T → (∀ x, x ≠ 0 → 0 < T.f x x x x) →
      IsSOS fun x => T.f x x x x) :
    ∀ n : ℕ, n ≤ 4 → ∀ T : QT (Fin n → ℂ), T.Conv → Circ T → IsSOS fun x => T.f x x x x := by
  intro n
  induction n with
  | zero =>
    intro _ T _ _
    refine ⟨0, fun a => a.elim0, fun x => ?_⟩
    have : x = 0 := Subsingleton.elim _ _
    subst this; simp only [T.zero1, univ_eq_empty, sum_empty]
  | succ m ih =>
    intro hn T hT hC
    by_cases hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x
    · exact pd _ hn T hT hC hpd
    · push Not at hpd
      obtain ⟨u, hu0, hu1⟩ := hpd
      have hu : T.f u u u u = 0 := le_antisymm hu1 (hT u u)
      have huI : T.f (Complex.I • u) (Complex.I • u) (Complex.I • u) (Complex.I • u) = 0 := by rw [F_I hC, hu]
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      let J : (Fin m → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) :=
        { toFun := fun y => k.insertNth 0 y
          map_add' := fun y y' => by
            ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp
          map_smul' := fun c y => by
            ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp }
      let P : (Fin (m + 1) → ℂ) →ₗ[ℝ] (Fin m → ℂ) :=
        { toFun := fun x j => x (k.succAbove j) - x k / u k * u (k.succAbove j)
          map_add' := fun y y' => by ext i; simp; ring
          map_smul' := fun c y => by ext i; simp; ring }
      have hJP : ∀ x, J (P x) = (x + (-(x k / u k).re) • u) + (-(x k / u k).im) • (Complex.I • u) := by
        intro x
        have hc : ∀ c z : ℂ, -(c * z) = ((-c.re : ℝ) : ℂ) * z + ((-c.im : ℝ) : ℂ) * (Complex.I * z) := by
          intro c z
          conv_lhs => rw [← Complex.re_add_im c]
          push_cast; ring
        ext i
        refine Fin.succAboveCases k ?_ (fun i => ?_) i
        · have h1 := hc (x k / u k) (u k)
          rw [div_mul_cancel₀ _ hk] at h1
          simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply,
            Complex.real_smul, smul_eq_mul, add_assoc, ← h1, add_neg_cancel]
        · have h1 := hc (x k / u k) (u (k.succAbove i))
          simp only [J, P, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_succAbove, Pi.add_apply,
            Pi.smul_apply, Complex.real_smul, smul_eq_mul, add_assoc, ← h1, sub_eq_add_neg]
      have hJI : ∀ x, J (Complex.I • x) = Complex.I • J x := by
        intro x; ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp [J]
      have hC' : Circ (T.comp J) := by
        constructor
        · intro x y z w
          show T.f (J (Complex.I • x)) (J (Complex.I • y)) (J (Complex.I • z)) (J (Complex.I • w)) = T.f (J x) (J y) (J z) (J w)
          rw [hJI, hJI, hJI, hJI, hC.inv]
        · intro x
          show 3 * T.f (J x) (J x) (J (Complex.I • x)) (J (Complex.I • x)) = T.f (J x) (J x) (J x) (J x)
          rw [hJI, hC.third]
      have h2 := (ih (by omega) (T.comp J) (fun x y => hT _ _) hC').pull P
      have e : (fun x => T.f x x x x) = fun x => (T.comp J).f (P x) (P x) (P x) (P x) := by
        funext x
        show _ = T.f (J (P x)) (J (P x)) (J (P x)) (J (P x))
        rw [hJP, T.shift hT _ huI, T.shift hT u hu]
      rw [e]; exact h2
end CircleTheory

end PartA6

section PartA5

open Finset RealTheory
namespace CircleTheory
open QT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma row_inl (S : Matrix ι ι ℂ) (k : ι) : row S (Sum.inl k) = S k := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma row_inr (S : Matrix ι ι ℂ) (k : ι) : row S (Sum.inr k) = Complex.I • S k := rfl

omit [Fintype ι] in
lemma of_single (p : ι ⊕ ι) : ofV (Pi.single p 1) = row (1 : Matrix ι ι ℂ) p := by
  ext i
  rcases p with k | k
  · rw [row_inl]
    by_cases h : k = i
    · subst h; apply Complex.ext <;> simp [ofV]
    · apply Complex.ext <;> simp [ofV, h, Ne.symm h]
  · rw [row_inr, Pi.smul_apply]
    by_cases h : k = i
    · subst h; apply Complex.ext <;> simp [ofV]
    · apply Complex.ext <;> simp [ofV, h, Ne.symm h]

omit [Fintype ι] [DecidableEq ι] in
lemma of_Jr (x : ι ⊕ ι → ℝ) : ofV (Jr x) = Complex.I • ofV x := by
  ext i; apply Complex.ext <;> simp [ofV, Jr]

noncomputable def Hh (T : QT (ι → ℂ)) (x y : ι → ℂ) : ℝ :=
  ∑ k, T.f (row (1 : Matrix ι ι ℂ) k) (row (1 : Matrix ι ι ℂ) k) x y

lemma Hh_I (T : QT (ι → ℂ)) (h : Circ T) (x y : ι → ℂ) : Hh T (Complex.I • x) (Complex.I • y) = Hh T x y := by
  unfold Hh
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [row_inr, row_inl]; exact h.inv _ _ _ _
  · refine sum_congr rfl fun k _ => ?_
    rw [row_inr, row_inl]; exact (h.inv2 _ _ _ _).symm

lemma Hh_add (T : QT (ι → ℂ)) (x y z : ι → ℂ) : Hh T x (y + z) = Hh T x y + Hh T x z := by
  unfold Hh; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => T.add4 _ _ _ _ _

lemma Hh_smul (T : QT (ι → ℂ)) (c : ℝ) (x y : ι → ℂ) : Hh T x (c • y) = c * Hh T x y := by
  unfold Hh; rw [mul_sum]; exact sum_congr rfl fun k _ => T.smul4 _ _ _ _ _

lemma Hh_comm (T : QT (ι → ℂ)) (x y : ι → ℂ) : Hh T x y = Hh T y x := by
  unfold Hh; exact sum_congr rfl fun k _ => T.s34 _ _ _ _

lemma first (T : QT (ι → ℂ)) (h : Circ T)
    (hmin : ∀ M : Matrix ι ι ℂ, M.det = 1 → Ph T (1 : Matrix ι ι ℂ) ≤ Ph T M) (u v : ι → ℂ)
    (huv : v ⬝ᵥ u = 0) : ∑ k, Hh T ((1 : Matrix ι ι ℂ) k) (u k • v) = 0 := by
  have k1 := line T (row (1 : Matrix ι ι ℂ)) (row fun k => u k • v) (by
    intro t
    have hd : (1 + Matrix.replicateCol Unit ((t : ℂ) • u) * Matrix.replicateRow Unit v).det = 1 := by
      rw [Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, huv, smul_zero, add_zero]
    refine (hmin _ hd).trans_eq ?_
    unfold Ph
    have hr : ∀ k, row (1 + Matrix.replicateCol Unit ((t : ℂ) • u) * Matrix.replicateRow Unit v : Matrix ι ι ℂ) k
        = row (1 : Matrix ι ι ℂ) k + t • row (fun k => u k • v) k := by
      intro k
      rcases k with k | k
      · rw [row_inl, row_inl, show row (fun k => u k • v) (Sum.inl k) = u k • v from rfl]
        ext j; simp [Matrix.add_apply, Matrix.mul_apply]
      · rw [row_inr, row_inr, show row (fun k => u k • v) (Sum.inr k) = Complex.I • u k • v from rfl]
        ext j; simp [Matrix.add_apply, Matrix.mul_apply]; ring
    simp only [hr])
  rw [Fintype.sum_sum_type] at k1
  have e : ∀ l : ι, ∑ k, T.f (row (1 : Matrix ι ι ℂ) k) (row (1 : Matrix ι ι ℂ) k) (row (1 : Matrix ι ι ℂ) (Sum.inr l))
      (row (fun k => u k • v) (Sum.inr l)) = Hh T ((1 : Matrix ι ι ℂ) l) (u l • v) := fun l => Hh_I T h _ _
  rw [sum_congr rfl fun l _ => e l] at k1
  have e' : ∑ l : ι, ∑ k, T.f (row (1 : Matrix ι ι ℂ) k) (row (1 : Matrix ι ι ℂ) k) (row (1 : Matrix ι ι ℂ) (Sum.inl l))
      (row (fun k => u k • v) (Sum.inl l)) = ∑ l, Hh T ((1 : Matrix ι ι ℂ) l) (u l • v) := rfl
  rw [e'] at k1; linarith

lemma normal_of_min (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T)
    (hmin : ∀ M : Matrix ι ι ℂ, M.det = 1 → Ph T (1 : Matrix ι ι ℂ) ≤ Ph T M) :
    ∃ r : ℝ, 0 ≤ r ∧ (T.comp ofV).Normal r := by
  have off : ∀ i j : ι, i ≠ j → ∀ c : ℂ, Hh T ((1 : Matrix ι ι ℂ) i) (c • (1 : Matrix ι ι ℂ) j) = 0 := by
    intro i j hij c
    have k := first T h hmin (Pi.single i 1) (c • (1 : Matrix ι ι ℂ) j) (by
      simp [hij.symm])
    rw [sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]; simpa using Hh_smul T 0 _ 0)
      (fun hi => absurd (mem_univ i) hi)] at k
    simpa using k
  have offd : ∀ i j : ι, i ≠ j → Hh T ((1 : Matrix ι ι ℂ) i) ((1 : Matrix ι ι ℂ) j) = 0 := by
    intro i j hij; simpa using off i j hij 1
  have dia : ∀ i j : ι, Hh T ((1 : Matrix ι ι ℂ) i) ((1 : Matrix ι ι ℂ) i) = Hh T ((1 : Matrix ι ι ℂ) j) ((1 : Matrix ι ι ℂ) j) := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · have hji : j ≠ i := Ne.symm hij
      have k := first T h hmin (Pi.single i 1 + Pi.single j 1)
        ((1 : Matrix ι ι ℂ) i + (-1 : ℝ) • (1 : Matrix ι ι ℂ) j) (by
          simp [dotProduct_add, hij, hji])
      rw [← sum_subset (subset_univ {i, j}) (fun b _ hb => by
        simp only [mem_insert, mem_singleton, not_or] at hb
        rw [Pi.add_apply, Pi.single_eq_of_ne hb.1, Pi.single_eq_of_ne hb.2, add_zero, zero_smul]
        simpa using Hh_smul T 0 _ 0), sum_pair hij] at k
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hji, add_zero, zero_add,
        one_smul, Hh_add, Hh_smul, offd i j hij, offd j i hji] at k
      linarith
  have self : ∀ x, Hh T x (Complex.I • x) = 0 := by
    intro x
    have k := Hh_I T h x (Complex.I • x)
    rw [II, Hh_smul, Hh_comm T _ x] at k; linarith
  have nn : ∀ x, 0 ≤ Hh T x x := fun x => sum_nonneg fun k _ => hT _ _
  have key : ∀ r : ℝ, (∀ i, Hh T ((1 : Matrix ι ι ℂ) i) ((1 : Matrix ι ι ℂ) i) = r) → (T.comp ofV).Normal r := by
    intro r hr p q
    have e : ∑ k, (T.comp ofV).f (Pi.single k 1) (Pi.single k 1) (Pi.single p 1) (Pi.single q 1)
        = Hh T (row (1 : Matrix ι ι ℂ) p) (row (1 : Matrix ι ι ℂ) q) := by
      unfold Hh
      refine sum_congr rfl fun k _ => ?_
      show T.f (ofV _) (ofV _) (ofV _) (ofV _) = _
      rw [of_single, of_single, of_single]
    rw [e]
    rcases p with i | i <;> rcases q with j | j
    · rw [row_inl, row_inl]
      by_cases hij : i = j
      · subst hij; rw [hr, ite_eq_left rfl]
      · rw [offd i j hij, ite_eq_right (by simpa using hij)]
    · rw [row_inl, row_inr, ite_eq_right (by simp)]
      by_cases hij : i = j
      · subst hij; exact self _
      · exact off i j hij Complex.I
    · rw [row_inl, row_inr, ite_eq_right (by simp), Hh_comm]
      by_cases hij : i = j
      · subst hij; exact self _
      · exact off j i (Ne.symm hij) Complex.I
    · rw [row_inr, row_inr, Hh_I T h]
      by_cases hij : i = j
      · subst hij; rw [hr, ite_eq_left rfl]
      · rw [offd i j hij, ite_eq_right (by simpa using hij)]
  rcases isEmpty_or_nonempty ι with he | ⟨⟨i0⟩⟩
  · exact ⟨0, le_rfl, key 0 fun i => (he.false i).elim⟩
  · exact ⟨_, nn _, key _ fun i => dia i i0⟩

def sg : ι ⊕ ι → ℝ := Sum.elim (fun _ => -1) fun _ => 1

omit [Fintype ι] [DecidableEq ι] in
lemma Jr_eq (x : ι ⊕ ι → ℝ) (p : ι ⊕ ι) : Jr x p = sg p * x p.swap := by rcases p with p | p <;> simp [Jr, sg]

noncomputable def Av : ((ι ⊕ ι) × (ι ⊕ ι) → ℝ) →ₗ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun v := Matrix.of fun p q => ((v (p, q) + v (q, p)) + sg p * sg q * (v (p.swap, q.swap) + v (q.swap, p.swap))) / 2
  map_add' v w := by ext p q; simp; ring
  map_smul' c v := by ext p q; simp; ring

omit [Fintype ι] [DecidableEq ι] in
lemma Av_apply (v : (ι ⊕ ι) × (ι ⊕ ι) → ℝ) (p q : ι ⊕ ι) : Av v p q =
    ((v (p, q) + v (q, p)) + sg p * sg q * (v (p.swap, q.swap) + v (q.swap, p.swap))) / 2 := rfl

noncomputable def beta (S : QT (ι ⊕ ι → ℝ)) (r : ℝ) :
    ((ι ⊕ ι) × (ι ⊕ ι) → ℝ) →ₗ[ℝ] ((ι ⊕ ι) × (ι ⊕ ι) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => S.T2 (Av v) (Av w) / 2 - r / 3 * ((Av v).trace * (Av w).trace / 4 - (Av v * Av w).trace / 2))
    (fun v v' w => by simp only [map_add, S.T2_add_left, Matrix.trace_add, Matrix.add_mul]; ring)
    (fun c v w => by simp only [map_smul, S.T2_smul_left, Matrix.trace_smul, Matrix.smul_mul, smul_eq_mul]; ring)
    (fun v w w' => by simp only [map_add, S.T2_add_right, Matrix.trace_add, Matrix.mul_add]; ring)
    (fun c v w => by simp only [map_smul, S.T2_smul_right, Matrix.trace_smul, Matrix.mul_smul, smul_eq_mul]; ring)

lemma beta_apply (S : QT (ι ⊕ ι → ℝ)) (r : ℝ) (v w) : beta S r v w =
    S.T2 (Av v) (Av w) / 2 - r / 3 * ((Av v).trace * (Av w).trace / 4 - (Av v * Av w).trace / 2) := rfl

lemma beta_nonneg (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T) (hn : Fintype.card ι ≤ 4) (r : ℝ) (hr : 0 ≤ r)
    (hU : (T.comp ofV).Normal r) (v) : 0 ≤ beta (T.comp ofV) r v v := by
  obtain ⟨l, w, W, hW, d1, d2, d3⟩ := specJ (Av v) (by ext p q; rw [Matrix.transpose_apply, Av_apply, Av_apply]; ring)
    (fun i j => by simp only [Av_apply, sg, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr]; ring)
    (fun i j => by simp only [Av_apply, sg, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr]; ring)
  have a1 := (T.comp ofV).T2_decomp (Av v) (Av v) _ _ W d1 d1
  have a2 : (Av v).trace = ∑ a, Sum.elim l l a := by
    simp only [Matrix.trace, Matrix.diag_apply, d1]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [← mul_sum, d3, ite_eq_left rfl, mul_one]
  have a3 : (Av v * Av v).trace = ∑ a, Sum.elim l l a ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq_decomp (Av v) _ W d1 d3]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [← mul_sum, d3, ite_eq_left rfl, mul_one]
  have Wl : ∀ a, W (Sum.inl a) = w a := fun a => by rw [hW]; rfl
  have Wr : ∀ a, W (Sum.inr a) = Jr (w a) := fun a => by rw [hW]; rfl
  have fT : ∀ x y : ι ⊕ ι → ℝ, (T.comp ofV).f x x y y = T.f (ofV x) (ofV x) (ofV y) (ofV y) := fun _ _ => rfl
  have rows : ∀ a, ∑ c, b T (ofV (w a)) (ofV (w c)) = r := by
    intro a
    have k1 := (T.comp ofV).T2_one r hU (Matrix.of fun i j => W (Sum.inl a) i * W (Sum.inl a) j)
    have k2 := (T.comp ofV).T2_decomp (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Matrix.of fun i j => W (Sum.inl a) i * W (Sum.inl a) j)
      (fun _ => 1) (fun c => if c = Sum.inl a then 1 else 0) W (fun i j => by simp only [one_mul, d2, Matrix.one_apply])
      (fun i j => by simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true])
    rw [k1] at k2
    have k3 : (Matrix.of fun i j => W (Sum.inl a) i * W (Sum.inl a) j).trace = 1 := by
      have := d3 (Sum.inl a) (Sum.inl a); simpa [Matrix.trace] using this
    rw [k3, mul_one] at k2
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      Fintype.sum_sum_type, fT, Wl, Wr, of_Jr, ← sum_add_distrib] at k2
    rw [k2]
    refine sum_congr rfl fun c _ => ?_
    unfold b
    rw [T.swap (ofV (w a)) (ofV (w a)) (ofV (w c)) (ofV (w c)), T.swap (ofV (w a)) (ofV (w a)) (Complex.I • ofV (w c))]
  have k := core_trace hT h hn (fun a => ofV (w a)) r hr rows l
  rw [beta_apply, a1, a2, a3]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fT, Wl, Wr, of_Jr]
  have k4 : (∑ a, (∑ c, l a * l c * T.f (ofV (w a)) (ofV (w a)) (ofV (w c)) (ofV (w c))
      + ∑ c, l a * l c * T.f (ofV (w a)) (ofV (w a)) (Complex.I • ofV (w c)) (Complex.I • ofV (w c)))
      + ∑ a, (∑ c, l a * l c * T.f (Complex.I • ofV (w a)) (Complex.I • ofV (w a)) (ofV (w c)) (ofV (w c))
      + ∑ c, l a * l c * T.f (Complex.I • ofV (w a)) (Complex.I • ofV (w a)) (Complex.I • ofV (w c)) (Complex.I • ofV (w c))))
      = 2 * ∑ a, ∑ c, b T (ofV (w a)) (ofV (w c)) * (l a * l c) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    unfold b; rw [h.inv, h.inv2]; ring
  rw [k4]; linarith

theorem sos_normal (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T) (hn : Fintype.card ι ≤ 4) (r : ℝ) (hr : 0 ≤ r)
    (hU : (T.comp ofV).Normal r) : IsSOS fun x => T.f x x x x := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix ((ι ⊕ ι) × (ι ⊕ ι)) ((ι ⊕ ι) × (ι ⊕ ι)) ℝ,
      ∀ p s, M p s = beta (T.comp ofV) r (Pi.single p 1) (Pi.single s 1) := ⟨Matrix.of fun p s => _, fun _ _ => rfl⟩
  have hMs : M.IsSymm := by
    ext p s; rw [Matrix.transpose_apply, hM, hM, beta_apply, beta_apply, QT.T2_comm, Matrix.trace_mul_comm]; ring
  have hMv : ∀ v, ∑ p, ∑ s, M p s * (v p * v s) = beta (T.comp ofV) r v v := by
    intro v; rw [bil_eval]; simp only [hM]
  obtain ⟨B, hB⟩ := psd_sq M hMs fun v => by rw [hMv]; exact beta_nonneg T hT h hn r hr hU v
  have hS : IsSOS fun x : ι ⊕ ι → ℝ => (T.comp ofV).f x x x x := by
    refine IsSOS.of_fintype (κ := (ι ⊕ ι) × (ι ⊕ ι))
      (fun a => Real.sqrt (3 / 4) • Matrix.toBilin' (Matrix.of fun i j => B a (i, j))) fun x => ?_
    have hx := hB fun p => x p.1 * x p.2
    rw [hMv, beta_apply] at hx
    have dA : ∀ i j, Av (fun p : (ι ⊕ ι) × (ι ⊕ ι) => x p.1 * x p.2) i j
        = ∑ a : Bool, (1 : ℝ) * ((if a then x else Jr x) i * (if a then x else Jr x) j) := by
      intro i j; rw [Av_apply]; simp only [Fintype.sum_bool, Jr_eq, ite_true, Bool.false_eq_true, ite_false]; ring
    have e1 := (T.comp ofV).T2_decomp _ _ _ _ _ dA dA
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul] at e1
    have fx : (T.comp ofV).f x x x x + (T.comp ofV).f x x (Jr x) (Jr x) + ((T.comp ofV).f (Jr x) (Jr x) x x
        + (T.comp ofV).f (Jr x) (Jr x) (Jr x) (Jr x)) = 8 / 3 * (T.comp ofV).f x x x x := by
      show T.f (ofV x) (ofV x) (ofV x) (ofV x) + T.f (ofV x) (ofV x) (ofV (Jr x)) (ofV (Jr x))
        + (T.f (ofV (Jr x)) (ofV (Jr x)) (ofV x) (ofV x) + T.f (ofV (Jr x)) (ofV (Jr x)) (ofV (Jr x)) (ofV (Jr x)))
        = 8 / 3 * T.f (ofV x) (ofV x) (ofV x) (ofV x)
      rw [of_Jr, h.inv, h.inv2]; have := h.third (ofV x); linarith
    rw [fx] at e1
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, x i * x i := ⟨_, rfl⟩
    have nJ : ∑ i, Jr x i * Jr x i = N := by
      rw [hN, Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
      · simp [Jr]
      · simp [Jr]
    have nxJ : ∑ i, x i * Jr x i = 0 := by
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      exact sum_eq_zero fun i _ => by simp [Jr]; ring
    have e2 : (Av fun p : (ι ⊕ ι) × (ι ⊕ ι) => x p.1 * x p.2).trace = 2 * N := by
      simp only [Matrix.trace, Matrix.diag_apply, dA, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul]
      rw [sum_add_distrib, nJ, ← hN]; ring
    have e3 : (Av (fun p : (ι ⊕ ι) × (ι ⊕ ι) => x p.1 * x p.2) * Av fun p : (ι ⊕ ι) × (ι ⊕ ι) => x p.1 * x p.2).trace
        = 2 * N ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dA, Fintype.sum_bool, ite_true, Bool.false_eq_true,
        ite_false, one_mul]
      have : ∀ i, ∑ j, (x i * x j + Jr x i * Jr x j) * (x j * x i + Jr x j * Jr x i)
          = x i * x i * N + 2 * (x i * Jr x i) * 0 + Jr x i * Jr x i * N := by
        intro i
        have q : ∑ j, (x i * x j + Jr x i * Jr x j) * (x j * x i + Jr x j * Jr x i)
            = x i * x i * (∑ j, x j * x j) + 2 * (x i * Jr x i) * (∑ j, x j * Jr x j)
              + Jr x i * Jr x i * ∑ j, Jr x j * Jr x j := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
        rw [q, nJ, nxJ, ← hN]
      rw [sum_congr rfl fun i _ => this i]
      simp only [mul_zero, add_zero, sum_add_distrib, ← sum_mul]
      rw [nJ, ← hN]; ring
    rw [e1, e2, e3] at hx
    have hx' : (T.comp ofV).f x x x x = 3 / 4 * ∑ a, (∑ p : (ι ⊕ ι) × (ι ⊕ ι), B a p * (x p.1 * x p.2)) ^ 2 := by
      rw [← hx]; ring
    rw [hx', mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num),
      Matrix.toBilin'_apply, Fintype.sum_prod_type]
    congr 2
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring
  have := hS.pull toV
  have e : (fun z : ι → ℂ => T.f z z z z) = fun z => (T.comp ofV).f (toV z) (toV z) (toV z) (toV z) := by
    funext z; show _ = T.f (ofV (toV z)) (ofV (toV z)) (ofV (toV z)) (ofV (toV z)); rw [of_to]
  rw [e]; exact this

theorem sos_pd (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T) (hn : Fintype.card ι ≤ 4)
    (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) : IsSOS fun x => T.f x x x x := by
  obtain ⟨S, hS, hmin⟩ := exists_minC T hT hpd
  let L : Matrix ι ι ℂ → (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := fun S => (Matrix.vecMulLinear S).restrictScalars ℝ
  have hL : ∀ S x, L S x = Matrix.vecMul x S := fun _ _ => rfl
  have hLI : ∀ x, L S (Complex.I • x) = Complex.I • L S x := fun x => by rw [hL, hL, Matrix.smul_vecMul]
  have hC : Circ (T.comp (L S)) := by
    constructor
    · intro x y z w
      show T.f (L S (Complex.I • x)) (L S (Complex.I • y)) (L S (Complex.I • z)) (L S (Complex.I • w)) = T.f (L S x) (L S y) (L S z) (L S w)
      rw [hLI, hLI, hLI, hLI, h.inv]
    · intro x
      show 3 * T.f (L S x) (L S x) (L S (Complex.I • x)) (L S (Complex.I • x)) = T.f (L S x) (L S x) (L S x) (L S x)
      rw [hLI, h.third]
  have hrow : ∀ (M : Matrix ι ι ℂ) k, L S (row M k) = row (M * S) k := by
    intro M k
    rcases k with k | k
    · show Matrix.vecMul (M k) S = (M * S) k
      rw [Matrix.mul_apply_eq_vecMul]
    · show L S (Complex.I • M k) = Complex.I • (M * S) k
      rw [hLI, hL, Matrix.mul_apply_eq_vecMul]
  have hPh : ∀ M : Matrix ι ι ℂ, Ph (T.comp (L S)) M = Ph T (M * S) := by
    intro M
    show ∑ l, ∑ k, T.f (L S (row M k)) (L S (row M k)) (L S (row M l)) (L S (row M l)) = _
    simp only [hrow]; rfl
  obtain ⟨r, hr, hU⟩ := normal_of_min (T.comp (L S)) (fun x y => hT _ _) hC fun M hM => by
    rw [hPh, hPh, one_mul]; exact hmin _ (by rw [Matrix.det_mul, hM, hS, one_mul])
  have k := (sos_normal (T.comp (L S)) (fun x y => hT _ _) hC hn r hr hU).pull (L S⁻¹)
  have e : (fun x => T.f x x x x) = fun x =>
      (T.comp (L S)).f (L S⁻¹ x) (L S⁻¹ x) (L S⁻¹ x) (L S⁻¹ x) := by
    funext x
    show _ = T.f (L S (L S⁻¹ x)) (L S (L S⁻¹ x)) (L S (L S⁻¹ x)) (L S (L S⁻¹ x))
    have : L S (L S⁻¹ x) = x := by
      rw [hL, hL, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul S (by rw [hS]; exact isUnit_one), Matrix.vecMul_one]
    rw [this]
  rw [e]; exact k
end CircleTheory

end PartA5

section PartA7

open Finset RealTheory MvPolynomial
namespace CircleTheory
open QT

theorem tensor_sos4 (n : ℕ) (hn : n ≤ 4) (T : QT (Fin n → ℂ)) (hT : T.Conv) (h : Circ T) :
    IsSOS fun x => T.f x x x x :=
  all_of_pdC (fun n hn T hT h hpd => sos_pd T hT h (by simpa using hn) hpd) n hn T hT h

noncomputable def rot {m : ℕ} (θ : ℝ) (x : Fin m ⊕ Fin m → ℝ) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim (fun j => Real.cos θ * x (Sum.inl j) - Real.sin θ * x (Sum.inr j))
    fun j => Real.sin θ * x (Sum.inl j) + Real.cos θ * x (Sum.inr j)

theorem convex_circle_quartic_sos {m : ℕ} (hm : m ≤ 4) (p : MvPolynomial (Fin m ⊕ Fin m) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin m ⊕ Fin m → ℝ => eval x p)
    (hr : ∀ (θ : ℝ) (x : Fin m ⊕ Fin m → ℝ), eval (rot θ x) p = eval x p) :
    ∃ (k : ℕ) (s : Fin k → MvPolynomial (Fin m ⊕ Fin m) ℝ), (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2 := by
  have hq : (rename finSumFinEquiv p).IsHomogeneous 4 := hp.rename_isHomogeneous
  obtain ⟨e, he⟩ : ∃ e : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin (m + m) → ℝ), ∀ x, e x = x ∘ finSumFinEquiv.symm :=
    ⟨LinearMap.funLeft ℝ ℝ finSumFinEquiv.symm, fun _ => rfl⟩
  have hev : ∀ x, (tens (rename finSumFinEquiv p)).f (e x) (e x) (e x) (e x) = eval x p := by
    intro x
    rw [tens_eval _ hq, eval_rename, he]; congr 2; funext i; simp
  obtain ⟨T, hTd⟩ : ∃ T : QT (Fin m → ℂ), T = (tens (rename finSumFinEquiv p)).comp (e ∘ₗ toV) := ⟨_, rfl⟩
  have hTx : ∀ z, T.f z z z z = eval (toV z) p := by intro z; rw [hTd]; exact hev _
  have hconv : T.Conv := by
    refine conv_of_convexOn T ?_
    simp only [hTx]
    exact hc.comp_linearMap toV
  have hcirc : Circ T := by
    refine circ_of_inv T fun c hc1 x => ?_
    have c1 : Real.cos c.arg = c.re := by have := Complex.norm_mul_cos_arg c; rwa [hc1, one_mul] at this
    have c2 : Real.sin c.arg = c.im := by have := Complex.norm_mul_sin_arg c; rwa [hc1, one_mul] at this
    have ex : toV (c • x) = rot c.arg (toV x) := by
      funext i
      rcases i with i | i
      · simp [toV, rot, c1, c2]
      · simp [toV, rot, c1, c2]; ring
    rw [hTx, hTx, ← hr c.arg (toV x), ex]
  have hsos := (tensor_sos4 m hm T hconv hcirc).pull (ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv)
  have hpoly : IsSOS fun x : Fin (m + m) → ℝ => eval x (rename finSumFinEquiv p) := by
    have : (fun x : Fin (m + m) → ℝ => eval x (rename finSumFinEquiv p)) = fun x =>
        T.f ((ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv) x) ((ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv) x)
          ((ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv) x) ((ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv) x) := by
      funext x
      rw [hTx, eval_rename, LinearMap.comp_apply, to_of]; rfl
    rw [this]; exact hsos
  obtain ⟨k, s, hs, hsum⟩ := sos_poly _ hpoly
  refine ⟨k, fun a => rename finSumFinEquiv.symm (s a), fun a => (hs a).rename_isHomogeneous, ?_⟩
  have := congrArg (rename (finSumFinEquiv (m := m) (n := m)).symm) hsum
  rw [rename_rename, map_sum] at this
  simp only [map_pow] at this
  rw [← this, Equiv.symm_comp_self, rename_id_apply]

theorem convex_circle_quartic_sos_six (p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin 3 ⊕ Fin 3 → ℝ => eval x p)
    (hr : ∀ (θ : ℝ) (x : Fin 3 ⊕ Fin 3 → ℝ), eval (rot θ x) p = eval x p) : IsSumSq p := by
  obtain ⟨k, s, -, rfl⟩ := convex_circle_quartic_sos (by norm_num) p hp hc hr
  exact IsSumSq.sum fun a _ => by rw [sq]; exact IsSumSq.mul_self _

theorem convex_circle_quartic_sos_eight (p : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin 4 ⊕ Fin 4 → ℝ => eval x p)
    (hr : ∀ (θ : ℝ) (x : Fin 4 ⊕ Fin 4 → ℝ), eval (rot θ x) p = eval x p) : IsSumSq p := by
  obtain ⟨k, s, -, rfl⟩ := convex_circle_quartic_sos le_rfl p hp hc hr
  exact IsSumSq.sum fun a _ => by rw [sq]; exact IsSumSq.mul_self _
end CircleTheory

end PartA7

section PartEnd
open Finset RealTheory MvPolynomial
namespace CircleTheory

theorem hypotheses_inhabited : ∃ p : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ, p ≠ 0 ∧ p.IsHomogeneous 4 ∧
    (ConvexOn ℝ Set.univ fun x : Fin 4 ⊕ Fin 4 → ℝ => eval x p) ∧
    ∀ (θ : ℝ) (x : Fin 4 ⊕ Fin 4 → ℝ), eval (rot θ x) p = eval x p := by
  have ev : ∀ x : Fin 4 ⊕ Fin 4 → ℝ, eval x ((∑ i, X i ^ 2 : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ) ^ 2) = (∑ i, x i ^ 2) ^ 2 := by
    intro x; simp only [map_pow, map_sum, eval_X]
  refine ⟨(∑ i, X i ^ 2) ^ 2, ?_, ?_, ?_, ?_⟩
  · intro h
    have := ev fun _ => 1
    rw [h] at this; norm_num at this
  · exact (IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).pow 2).pow 2
  · simp only [ev]
    have h1 : ConvexOn ℝ Set.univ fun x : Fin 4 ⊕ Fin 4 → ℝ => ∑ i, x i ^ 2 := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
      refine sum_le_sum fun i _ => ?_
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    exact h1.pow (fun x _ => sum_nonneg fun i _ => sq_nonneg _) 2
  · intro θ x
    simp only [ev]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [rot, Sum.elim_inl, Sum.elim_inr]
    linear_combination (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) * Real.sin_sq_add_cos_sq θ

end CircleTheory

end PartEnd

#print axioms CircleTheory.core
#print axioms CircleTheory.core_trace
#print axioms CircleTheory.exists_minC
#print axioms CircleTheory.normal_of_min
#print axioms CircleTheory.specJ
#print axioms CircleTheory.beta_nonneg
#print axioms CircleTheory.sos_normal
#print axioms CircleTheory.sos_pd
#print axioms CircleTheory.all_of_pdC
#print axioms CircleTheory.tensor_sos4
#print axioms CircleTheory.convex_circle_quartic_sos
#print axioms CircleTheory.convex_circle_quartic_sos_six
#print axioms CircleTheory.convex_circle_quartic_sos_eight
#print axioms CircleTheory.hypotheses_inhabited
