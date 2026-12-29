import CircleForms

section PartA1

open Finset RealTheory CircleTheory
namespace CircleTheoryFive
open QT

section core
variable {ι : Type*} {T : QT (ι → ℂ)} {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def mix (T : QT (ι → ℂ)) (w : κ → ι → ℂ) (s t : κ → ℝ) : ℝ :=
  ∑ a, ∑ c, b T (w a) (w c) * (s a * t c)

noncomputable def dg (T : QT (ι → ℂ)) (w : κ → ι → ℂ) (s : κ → ℝ) : ℝ :=
  ∑ a, T.f (w a) (w a) (w a) (w a) * s a ^ 2

omit [DecidableEq κ] in
lemma mix_comm (h : Circ T) (w : κ → ι → ℂ) (s t : κ → ℝ) : mix T w s t = mix T w t s := by
  unfold mix; rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [b_comm h]; ring

omit [DecidableEq κ] in
lemma mix_nonneg (hT : T.Conv) (w : κ → ι → ℂ) (s t : κ → ℝ) (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a) :
    0 ≤ mix T w s t :=
  sum_nonneg fun a _ => sum_nonneg fun c _ => mul_nonneg (b_nonneg hT _ _) (mul_nonneg (hs a) (ht c))

omit [DecidableEq κ] in
lemma dg_nonneg (hT : T.Conv) (w : κ → ι → ℂ) (s : κ → ℝ) : 0 ≤ dg T w s :=
  sum_nonneg fun _ _ => mul_nonneg (hT _ _) (sq_nonneg _)

lemma plane (hT : T.Conv) (h : Circ T) (w : κ → ι → ℂ) (s t : κ → ℝ) (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a)
    (hst : ∀ a, s a * t a = 0) :
    mix T w s t ≤ (3 / 2 * mix T w s s - dg T w s) + (3 / 2 * mix T w t t - dg T w t) := by
  have k := cv hT h w (fun a => Real.sqrt (s a) + Real.sqrt (t a)) (fun a => Real.sqrt (s a) - Real.sqrt (t a))
  have e0 : ∀ a, Real.sqrt (s a) * Real.sqrt (t a) = 0 := fun a => by
    rw [← Real.sqrt_mul (hs a), hst a, Real.sqrt_zero]
  have e1 : ∀ a, (Real.sqrt (s a) + Real.sqrt (t a)) ^ 2 = s a + t a := fun a => by
    have := e0 a; rw [add_sq, Real.sq_sqrt (hs a), Real.sq_sqrt (ht a)]; linarith
  have e2 : ∀ a, (Real.sqrt (s a) - Real.sqrt (t a)) ^ 2 = s a + t a := fun a => by
    have := e0 a; rw [sub_sq, Real.sq_sqrt (hs a), Real.sq_sqrt (ht a)]; linarith
  have e3 : ∀ a, (Real.sqrt (s a) + Real.sqrt (t a)) * (Real.sqrt (s a) - Real.sqrt (t a)) = s a - t a := fun a => by
    have h1 := Real.sq_sqrt (hs a); have h2 := Real.sq_sqrt (ht a); linear_combination h1 - h2
  have e4 : ∀ a, (s a - t a) ^ 2 = s a ^ 2 + t a ^ 2 := fun a => by linear_combination -2 * hst a
  simp only [e1, e2, e3, e4] at k
  have x1 : ∑ a, ∑ c, ((s a + t a) * (s c + t c) + 2 * (s a - t a) * (s c - t c)) * (2 * b T (w a) (w c))
      = 6 * mix T w s s + 6 * mix T w t t - 2 * mix T w s t - 2 * mix T w t s := by
    simp only [mix, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  have x2 : ∑ a, (s a ^ 2 + t a ^ 2) * T.f (w a) (w a) (w a) (w a) = dg T w s + dg T w t := by
    simp only [dg, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [x1, x2, mix_comm h w t s] at k
  linarith

omit [DecidableEq κ] in
lemma mix_smul (w : κ → ι → ℂ) (x y : ℝ) (s t : κ → ℝ) :
    mix T w (fun a => x * s a) (fun a => y * t a) = x * y * mix T w s t := by
  simp only [mix, mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

omit [DecidableEq κ] in
lemma dg_smul (w : κ → ι → ℂ) (x : ℝ) (s : κ → ℝ) : dg T w (fun a => x * s a) = x ^ 2 * dg T w s := by
  simp only [dg, mul_sum]; exact sum_congr rfl fun a _ => by ring

lemma plane_k (hT : T.Conv) (h : Circ T) (w : κ → ι → ℂ) (s t : κ → ℝ) (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a)
    (hst : ∀ a, s a * t a = 0) (k : ℝ) (hk : 0 < k) :
    mix T w s t ≤ k * (3 / 2 * mix T w s s - dg T w s) + k⁻¹ * (3 / 2 * mix T w t t - dg T w t) := by
  have hq : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have e : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have p := plane hT h w (fun a => Real.sqrt k * s a) (fun a => (Real.sqrt k)⁻¹ * t a)
    (fun a => mul_nonneg hq.le (hs a)) (fun a => mul_nonneg (inv_nonneg.mpr hq.le) (ht a))
    (fun a => by rw [mul_mul_mul_comm, hst, mul_zero])
  rw [mix_smul, mix_smul, mix_smul, dg_smul, dg_smul, mul_inv_cancel₀ hq.ne', one_mul, ← sq, ← sq, inv_pow, e] at p
  linarith

lemma single_mix (h : Circ T) (w : κ → ι → ℂ) (c : κ) (x : ℝ) :
    3 / 2 * mix T w (Pi.single c x) (Pi.single c x) - dg T w (Pi.single c x)
      = T.f (w c) (w c) (w c) (w c) * x ^ 2 := by
  have e1 : mix T w (Pi.single c x) (Pi.single c x) = b T (w c) (w c) * (x * x) := by
    unfold mix
    rw [sum_eq_single c (fun a _ ha => sum_eq_zero fun d _ => by rw [Pi.single_eq_of_ne ha]; ring)
      (fun hc => absurd (mem_univ c) hc),
      sum_eq_single c (fun a _ ha => by rw [Pi.single_eq_of_ne ha]; ring) (fun hc => absurd (mem_univ c) hc),
      Pi.single_eq_same]
  have e2 : dg T w (Pi.single c x) = T.f (w c) (w c) (w c) (w c) * x ^ 2 := by
    unfold dg
    rw [sum_eq_single c (fun a _ ha => by rw [Pi.single_eq_of_ne ha]; ring) (fun hc => absurd (mem_univ c) hc),
      Pi.single_eq_same]
  rw [e1, e2, b_self h]; ring

lemma plane_sum (hT : T.Conv) (h : Circ T) (w : κ → ι → ℂ) (s t : κ → ℝ) (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a)
    (hst : ∀ a, s a * t a = 0) (N : Finset κ) (hN : ∀ a, a ∉ N → t a = 0) (q : ℝ) (hq : 0 < q)
    (hc : (N.card : ℝ) ≤ q) (k : ℝ) (hk : 0 < k) :
    mix T w s t ≤ k * (3 / 2 * mix T w s s - dg T w s) + k⁻¹ * (q * dg T w t) := by
  have al0 : 0 ≤ 3 / 2 * mix T w s s - dg T w s := by
    have p := plane hT h w s (fun _ => 0) hs (fun _ => le_rfl) (fun _ => mul_zero _)
    simpa [mix, dg] using p
  have one : ∀ c ∈ N, mix T w s (Pi.single c (t c)) ≤ k / q * (3 / 2 * mix T w s s - dg T w s)
      + (k / q)⁻¹ * (T.f (w c) (w c) (w c) (w c) * t c ^ 2) := by
    intro c _
    have p := plane_k hT h w s (Pi.single c (t c)) hs
      (fun a => by
        by_cases ha : a = c
        · subst ha; rw [Pi.single_eq_same]; exact ht _
        · rw [Pi.single_eq_of_ne ha])
      (fun a => by
        by_cases ha : a = c
        · subst ha; rw [Pi.single_eq_same]; exact hst _
        · rw [Pi.single_eq_of_ne ha, mul_zero]) (k / q) (div_pos hk hq)
    rwa [single_mix h] at p
  have e1 : mix T w s t = ∑ c ∈ N, mix T w s (Pi.single c (t c)) := by
    have g : ∀ c, mix T w s (Pi.single c (t c)) = ∑ a, b T (w a) (w c) * (s a * t c) := by
      intro c; unfold mix
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single c (fun d _ hd => by rw [Pi.single_eq_of_ne hd]; ring) (fun hc => absurd (mem_univ c) hc),
        Pi.single_eq_same]
    simp only [g]
    unfold mix
    rw [sum_comm]
    exact (sum_subset (subset_univ N) fun c _ hc => sum_eq_zero fun a _ => by rw [hN c hc]; ring).symm
  have e2 : dg T w t = ∑ c ∈ N, T.f (w c) (w c) (w c) (w c) * t c ^ 2 := by
    unfold dg
    exact (sum_subset (subset_univ N) fun c _ hc => by rw [hN c hc]; ring).symm
  have s1 := sum_le_sum one
  rw [← e1, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← e2] at s1
  have h1 : (N.card : ℝ) * (k / q * (3 / 2 * mix T w s s - dg T w s)) ≤ k * (3 / 2 * mix T w s s - dg T w s) := by
    calc _ ≤ q * (k / q * (3 / 2 * mix T w s s - dg T w s)) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg (div_pos hk hq).le al0)
      _ = _ := by field_simp
  have h2 : (k / q)⁻¹ * dg T w t = k⁻¹ * (q * dg T w t) := by rw [inv_div]; ring
  rw [h2] at s1; linarith

lemma mix_bound (hT : T.Conv) (h : Circ T) (w : κ → ι → ℂ) (s t : κ → ℝ) (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a)
    (hst : ∀ a, s a * t a = 0) (P N : Finset κ) (hP : ∀ a, a ∉ P → s a = 0) (hN : ∀ a, a ∉ N → t a = 0)
    (hc : P.card + N.card ≤ 5) :
    2 * mix T w s t ≤ 17 / 8 * (mix T w s s + mix T w t t) := by
  have A0 := mix_nonneg hT w s s hs hs
  have B0 := mix_nonneg hT w t t ht ht
  have D0 := dg_nonneg hT w s
  have E0 := dg_nonneg hT w t
  have p1 := plane_k hT h w s t hs ht hst
  have p2 := plane_sum hT h w s t hs ht hst N hN
  have p3 := plane_sum hT h w t s ht hs (fun a => by rw [mul_comm]; exact hst a) P hP
  rw [mix_comm h w t s] at p3
  have cast : ∀ (S : Finset κ) (n : ℕ), S.card ≤ n → (S.card : ℝ) ≤ n := fun S n hn => by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos P.card with h0 | h0
  · have : mix T w s t = 0 := by
      have e : ∀ a, s a = 0 := fun a => hP a (by rw [card_eq_zero.mp h0]; simp)
      simp [mix, e]
    rw [this]; linarith
  rcases Nat.eq_zero_or_pos N.card with h1 | h1
  · have : mix T w s t = 0 := by
      have e : ∀ a, t a = 0 := fun a => hN a (by rw [card_eq_zero.mp h1]; simp)
      simp [mix, e]
    rw [this]; linarith
  by_cases c23 : P.card ≤ 2 ∧ N.card ≤ 3
  · have a1 := p1 (17 / 16) (by norm_num)
    have a2 := p2 3 (by norm_num) (by exact_mod_cast c23.2) (17 / 16) (by norm_num)
    have a3 := p3 2 (by norm_num) (by exact_mod_cast c23.1) (16 / 17) (by norm_num)
    norm_num at a1 a2 a3; linarith
  by_cases c32 : P.card ≤ 3 ∧ N.card ≤ 2
  · have a1 := p1 (16 / 17) (by norm_num)
    have a2 := p2 2 (by norm_num) (by exact_mod_cast c32.2) (16 / 17) (by norm_num)
    have a3 := p3 3 (by norm_num) (by exact_mod_cast c32.1) (17 / 16) (by norm_num)
    norm_num at a1 a2 a3; linarith
  by_cases c14 : P.card ≤ 1 ∧ N.card ≤ 4
  · have a1 := p1 (17 / 12) (by norm_num)
    have a2 := p2 4 (by norm_num) (by exact_mod_cast c14.2) (17 / 12) (by norm_num)
    have a3 := p3 1 (by norm_num) (by exact_mod_cast c14.1) (12 / 17) (by norm_num)
    norm_num at a1 a2 a3; linarith
  by_cases c41 : P.card ≤ 4 ∧ N.card ≤ 1
  · have a1 := p1 (12 / 17) (by norm_num)
    have a2 := p2 1 (by norm_num) (by exact_mod_cast c41.2) (12 / 17) (by norm_num)
    have a3 := p3 4 (by norm_num) (by exact_mod_cast c41.1) (17 / 12) (by norm_num)
    norm_num at a1 a2 a3; linarith
  omega

theorem core_five (hT : T.Conv) (h : Circ T) (hn : Fintype.card κ ≤ 5) (w : κ → ι → ℂ) (r : ℝ)
    (hr : ∀ a, ∑ c, b T (w a) (w c) = r) (v : κ → ℝ) :
    0 ≤ ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) + 9 / 25 * r * ∑ a, v a ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : κ → ℝ, ∀ a, s a = max (v a) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ, ∀ a, t a = max (-v a) 0 := ⟨_, fun _ => rfl⟩
  have s0 : ∀ a, 0 ≤ s a := fun a => by rw [hs]; exact le_max_right _ _
  have t0 : ∀ a, 0 ≤ t a := fun a => by rw [ht]; exact le_max_right _ _
  have vst : ∀ a, v a = s a - t a ∧ s a * t a = 0 := by
    intro a; rw [hs, ht]
    rcases le_total 0 (v a) with hv | hv
    · rw [max_eq_left hv, max_eq_right (by linarith)]; constructor <;> ring
    · rw [max_eq_right hv, max_eq_left (by linarith)]; constructor <;> ring
  have m := mix_bound hT h w s t s0 t0 (fun a => (vst a).2) (univ.filter fun a => 0 < v a) (univ.filter fun a => 0 < v a)ᶜ
    (fun a ha => by
      have : v a ≤ 0 := by simpa using ha
      rw [hs, max_eq_right this])
    (fun a ha => by
      have : 0 < v a := by simpa using ha
      rw [ht, max_eq_right (by linarith)])
    (by rw [card_add_card_compl]; exact hn)
  have x1 : ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) = mix T w s s + mix T w t t - 2 * mix T w s t := by
    have : ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) = mix T w s s + mix T w t t - mix T w s t - mix T w t s := by
      simp only [mix, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [(vst a).1, (vst c).1]; ring
    rw [this, mix_comm h w t s]; ring
  have g1 : ∑ a, ∑ c, b T (w a) (w c) * v a ^ 2 = r * ∑ a, v a ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [← sum_mul, hr]
  have g2 : ∑ a, ∑ c, b T (w a) (w c) * v c ^ 2 = r * ∑ a, v a ^ 2 := by
    rw [sum_comm, ← g1]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [b_comm h]
  have x2 : mix T w s s + mix T w t t + 2 * mix T w s t ≤ r * ∑ a, v a ^ 2 := by
    have c3 : 0 ≤ ∑ a, ∑ c, b T (w a) (w c) * ((s a + t a) - (s c + t c)) ^ 2 :=
      sum_nonneg fun a _ => sum_nonneg fun c _ => mul_nonneg (b_nonneg hT _ _) (sq_nonneg _)
    have e : ∑ a, ∑ c, b T (w a) (w c) * ((s a + t a) - (s c + t c)) ^ 2 = ∑ a, ∑ c, b T (w a) (w c) * v a ^ 2
        + ∑ a, ∑ c, b T (w a) (w c) * v c ^ 2
        - 2 * (mix T w s s + mix T w t t + mix T w s t + mix T w t s) := by
      simp only [mix, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by
        rw [(vst a).1, (vst c).1]
        linear_combination (4 * b T (w a) (w c)) * (vst a).2 + (4 * b T (w a) (w c)) * (vst c).2
    rw [e, g1, g2, mix_comm h w t s] at c3; linarith
  rw [x1]; linarith

theorem core_trace_five (hT : T.Conv) (h : Circ T) (hn : Fintype.card κ ≤ 5) (w : κ → ι → ℂ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ a, ∑ c, b T (w a) (w c) = r) (v : κ → ℝ) :
    r * (34 / 125 * (∑ a, v a) ^ 2 - 9 / 25 * ∑ a, v a ^ 2) ≤ ∑ a, ∑ c, b T (w a) (w c) * (v a * v c) := by
  rcases isEmpty_or_nonempty κ with he | he
  · simp
  · have hm : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hm5 : (Fintype.card κ : ℝ) ≤ 5 := by exact_mod_cast hn
    obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = Fintype.card κ := ⟨_, rfl⟩
    rw [← hmd] at hm hm5
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (∑ a, v a) / m := ⟨_, rfl⟩
    have hsm : ∑ a, v a = m * s := by rw [hs]; field_simp
    have k := core_five hT h hn w r hr fun a => v a - s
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
    have k2 : 0 ≤ r * m * s ^ 2 * (5 - m) := mul_nonneg (by positivity) (by linarith)
    nlinarith
end core
end CircleTheoryFive

end PartA1

section PartA2

open Finset RealTheory CircleTheory
namespace CircleTheoryFive
open QT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def beta5 (S : QT (ι ⊕ ι → ℝ)) (r : ℝ) :
    ((ι ⊕ ι) × (ι ⊕ ι) → ℝ) →ₗ[ℝ] ((ι ⊕ ι) × (ι ⊕ ι) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => S.T2 (Av v) (Av w) / 2
      - r * (34 / 125 * ((Av v).trace * (Av w).trace / 4) - 9 / 25 * ((Av v * Av w).trace / 2)))
    (fun v v' w => by simp only [map_add, S.T2_add_left, Matrix.trace_add, Matrix.add_mul]; ring)
    (fun c v w => by simp only [map_smul, S.T2_smul_left, Matrix.trace_smul, Matrix.smul_mul, smul_eq_mul]; ring)
    (fun v w w' => by simp only [map_add, S.T2_add_right, Matrix.trace_add, Matrix.mul_add]; ring)
    (fun c v w => by simp only [map_smul, S.T2_smul_right, Matrix.trace_smul, Matrix.mul_smul, smul_eq_mul]; ring)

lemma beta5_apply (S : QT (ι ⊕ ι → ℝ)) (r : ℝ) (v w) : beta5 S r v w = S.T2 (Av v) (Av w) / 2
      - r * (34 / 125 * ((Av v).trace * (Av w).trace / 4) - 9 / 25 * ((Av v * Av w).trace / 2)) := rfl

lemma beta5_nonneg (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T) (hn : Fintype.card ι ≤ 5) (r : ℝ) (hr : 0 ≤ r)
    (hU : (T.comp ofV).Normal r) (v) : 0 ≤ beta5 (T.comp ofV) r v v := by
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
  have k := core_trace_five hT h hn (fun a => ofV (w a)) r hr rows l
  rw [beta5_apply, a1, a2, a3]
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

noncomputable def nq (z : ι → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

theorem shift_normal (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T) (hn : Fintype.card ι ≤ 5) (r : ℝ) (hr : 0 ≤ r)
    (hU : (T.comp ofV).Normal r) : IsSOS fun x => T.f x x x x + 33 / 500 * r * nq x ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix ((ι ⊕ ι) × (ι ⊕ ι)) ((ι ⊕ ι) × (ι ⊕ ι)) ℝ,
      ∀ p s, M p s = beta5 (T.comp ofV) r (Pi.single p 1) (Pi.single s 1) := ⟨Matrix.of fun p s => _, fun _ _ => rfl⟩
  have hMs : M.IsSymm := by
    ext p s; rw [Matrix.transpose_apply, hM, hM, beta5_apply, beta5_apply, QT.T2_comm, Matrix.trace_mul_comm]; ring
  have hMv : ∀ v, ∑ p, ∑ s, M p s * (v p * v s) = beta5 (T.comp ofV) r v v := by
    intro v; rw [bil_eval]; simp only [hM]
  obtain ⟨B, hB⟩ := psd_sq M hMs fun v => by rw [hMv]; exact beta5_nonneg T hT h hn r hr hU v
  have hS : IsSOS fun x : ι ⊕ ι → ℝ => (T.comp ofV).f x x x x + 33 / 500 * r * (∑ i, x i * x i) ^ 2 := by
    refine IsSOS.of_fintype (κ := (ι ⊕ ι) × (ι ⊕ ι))
      (fun a => Real.sqrt (3 / 4) • Matrix.toBilin' (Matrix.of fun i j => B a (i, j))) fun x => ?_
    have hx := hB fun p => x p.1 * x p.2
    rw [hMv, beta5_apply] at hx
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
    have hx' : (T.comp ofV).f x x x x + 33 / 500 * r * N ^ 2
        = 3 / 4 * ∑ a, (∑ p : (ι ⊕ ι) × (ι ⊕ ι), B a p * (x p.1 * x p.2)) ^ 2 := by
      rw [← hx]; ring
    rw [← hN, hx', mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num),
      Matrix.toBilin'_apply, Fintype.sum_prod_type]
    congr 2
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring
  have := hS.pull toV
  have e : (fun z : ι → ℂ => T.f z z z z + 33 / 500 * r * nq z ^ 2) = fun z =>
      (T.comp ofV).f (toV z) (toV z) (toV z) (toV z) + 33 / 500 * r * (∑ i, toV z i * toV z i) ^ 2 := by
    funext z
    have e1 : (T.comp ofV).f (toV z) (toV z) (toV z) (toV z) = T.f z z z z := by
      show T.f (ofV (toV z)) (ofV (toV z)) (ofV (toV z)) (ofV (toV z)) = _; rw [of_to]
    have e2 : ∑ i, toV z i * toV z i = nq z := by
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp [toV, Complex.normSq_apply]
    rw [e1, e2]
  rw [e]; exact this

theorem sos_of_zero (m : ℕ) (hm : m ≤ 4) (T : QT (Fin (m + 1) → ℂ)) (hT : T.Conv) (hC : Circ T)
    (u : Fin (m + 1) → ℂ) (hu0 : u ≠ 0) (hu : T.f u u u u = 0) : IsSOS fun x => T.f x x x x := by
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
  have h2 := (tensor_sos4 m hm (T.comp J) (fun x y => hT _ _) hC').pull P
  have e : (fun x => T.f x x x x) = fun x => (T.comp J).f (P x) (P x) (P x) (P x) := by
    funext x
    show _ = T.f (J (P x)) (J (P x)) (J (P x)) (J (P x))
    rw [hJP, T.shift hT _ huI, T.shift hT u hu]
  rw [e]; exact h2

noncomputable def act (S : Matrix ι ι ℂ) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := (Matrix.vecMulLinear S).restrictScalars ℝ

omit [DecidableEq ι] in
lemma act_apply (S : Matrix ι ι ℂ) (z : ι → ℂ) : act S z = Matrix.vecMul z S := rfl

theorem shift_pd (T : QT (ι → ℂ)) (hT : T.Conv) (h : Circ T) (hn : Fintype.card ι ≤ 5) [Nonempty ι]
    (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) :
    ∃ (S : Matrix ι ι ℂ) (r : ℝ), S.det = 1 ∧ 0 < r ∧ ((T.comp (act S)).comp ofV).Normal r ∧
      IsSOS fun z => T.f (act S z) (act S z) (act S z) (act S z) + 33 / 500 * r * nq z ^ 2 := by
  obtain ⟨S, hS, hmin⟩ := exists_minC T hT hpd
  have hLI : ∀ x, act S (Complex.I • x) = Complex.I • act S x := fun x => by
    rw [act_apply, act_apply, Matrix.smul_vecMul]
  have hC : Circ (T.comp (act S)) := by
    constructor
    · intro x y z w
      show T.f (act S (Complex.I • x)) (act S (Complex.I • y)) (act S (Complex.I • z)) (act S (Complex.I • w))
        = T.f (act S x) (act S y) (act S z) (act S w)
      rw [hLI, hLI, hLI, hLI, h.inv]
    · intro x
      show 3 * T.f (act S x) (act S x) (act S (Complex.I • x)) (act S (Complex.I • x))
        = T.f (act S x) (act S x) (act S x) (act S x)
      rw [hLI, h.third]
  have hrow : ∀ (M : Matrix ι ι ℂ) k, act S (row M k) = row (M * S) k := by
    intro M k
    rcases k with k | k
    · show Matrix.vecMul (M k) S = (M * S) k
      rw [Matrix.mul_apply_eq_vecMul]
    · show act S (Complex.I • M k) = Complex.I • (M * S) k
      rw [hLI, act_apply, Matrix.mul_apply_eq_vecMul]
  have hPh : ∀ M : Matrix ι ι ℂ, Ph (T.comp (act S)) M = Ph T (M * S) := by
    intro M
    show ∑ l, ∑ k, T.f (act S (row M k)) (act S (row M k)) (act S (row M l)) (act S (row M l)) = _
    simp only [hrow]; rfl
  obtain ⟨r, hr, hU⟩ := normal_of_min (T.comp (act S)) (fun x y => hT _ _) hC fun M hM => by
    rw [hPh, hPh, one_mul]; exact hmin _ (by rw [Matrix.det_mul, hM, hS, one_mul])
  refine ⟨S, r, hS, ?_, hU, shift_normal (T.comp (act S)) (fun x y => hT _ _) hC hn r hr hU⟩
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hUi := hU (Sum.inl i0) (Sum.inl i0)
  rw [ite_eq_left rfl] at hUi
  have hpos : 0 < ((T.comp (act S)).comp ofV).f (Pi.single (Sum.inl i0) 1) (Pi.single (Sum.inl i0) 1)
      (Pi.single (Sum.inl i0) 1) (Pi.single (Sum.inl i0) 1) := by
    refine hpd _ fun h0 => ?_
    have h1 : ofV (Pi.single (Sum.inl i0 : ι ⊕ ι) (1:ℝ)) = 0 := by
      have h2 : act S⁻¹ (act S (ofV (Pi.single (Sum.inl i0 : ι ⊕ ι) (1:ℝ)))) = ofV (Pi.single (Sum.inl i0 : ι ⊕ ι) (1:ℝ)) := by
        rw [act_apply, act_apply, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv S (by rw [hS]; exact isUnit_one),
          Matrix.vecMul_one]
      rw [← h2, h0, map_zero]
    have h3 := congrArg Complex.re (congrFun h1 i0)
    simp [ofV] at h3
  rw [← hUi]
  exact hpos.trans_le (single_le_sum (f := fun k => ((T.comp (act S)).comp ofV).f (Pi.single k 1) (Pi.single k 1)
    (Pi.single (Sum.inl i0) 1) (Pi.single (Sum.inl i0) 1)) (fun k _ => hT _ _) (mem_univ (Sum.inl i0)))
end CircleTheoryFive

end PartA2

section PartA3

open Finset RealTheory CircleTheory MvPolynomial
namespace CircleTheoryFive
open QT

lemma poly_of_fun {m : ℕ} (p : MvPolynomial (Fin m ⊕ Fin m) ℝ) (h : IsSOS fun z : Fin m → ℂ => eval (toV z) p) :
    ∃ (k : ℕ) (s : Fin k → MvPolynomial (Fin m ⊕ Fin m) ℝ), (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2 := by
  have h1 := h.pull (ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv)
  have hpoly : IsSOS fun x : Fin (m + m) → ℝ => eval x (rename finSumFinEquiv p) := by
    have : (fun x : Fin (m + m) → ℝ => eval x (rename finSumFinEquiv p)) = fun x =>
        eval (toV ((ofV ∘ₗ LinearMap.funLeft ℝ ℝ finSumFinEquiv) x)) p := by
      funext x
      rw [eval_rename, LinearMap.comp_apply, to_of]; rfl
    rw [this]; exact h1
  obtain ⟨k, s, hs, hsum⟩ := sos_poly _ hpoly
  refine ⟨k, fun a => rename finSumFinEquiv.symm (s a), fun a => (hs a).rename_isHomogeneous, ?_⟩
  have := congrArg (rename (finSumFinEquiv (m := m) (n := m)).symm) hsum
  rw [rename_rename, map_sum] at this
  simp only [map_pow] at this
  rw [← this, Equiv.symm_comp_self, rename_id_apply]

lemma tensor_of_poly {m : ℕ} (p : MvPolynomial (Fin m ⊕ Fin m) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin m ⊕ Fin m → ℝ => eval x p)
    (hr : ∀ (θ : ℝ) (x : Fin m ⊕ Fin m → ℝ), eval (rot θ x) p = eval x p) :
    ∃ T : QT (Fin m → ℂ), T.Conv ∧ Circ T ∧ ∀ z, T.f z z z z = eval (toV z) p := by
  have hq : (rename finSumFinEquiv p).IsHomogeneous 4 := hp.rename_isHomogeneous
  obtain ⟨e, he⟩ : ∃ e : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin (m + m) → ℝ), ∀ x, e x = x ∘ finSumFinEquiv.symm :=
    ⟨LinearMap.funLeft ℝ ℝ finSumFinEquiv.symm, fun _ => rfl⟩
  have hev : ∀ x, (tens (rename finSumFinEquiv p)).f (e x) (e x) (e x) (e x) = eval x p := by
    intro x
    rw [tens_eval _ hq, eval_rename, he]; congr 2; funext i; simp
  obtain ⟨T, hTd⟩ : ∃ T : QT (Fin m → ℂ), T = (tens (rename finSumFinEquiv p)).comp (e ∘ₗ toV) := ⟨_, rfl⟩
  have hTx : ∀ z, T.f z z z z = eval (toV z) p := by intro z; rw [hTd]; exact hev _
  refine ⟨T, ?_, ?_, hTx⟩
  · refine conv_of_convexOn T ?_
    simp only [hTx]
    exact hc.comp_linearMap toV
  · refine circ_of_inv T fun c hc1 x => ?_
    have c1 : Real.cos c.arg = c.re := by have := Complex.norm_mul_cos_arg c; rwa [hc1, one_mul] at this
    have c2 : Real.sin c.arg = c.im := by have := Complex.norm_mul_sin_arg c; rwa [hc1, one_mul] at this
    have ex : toV (c • x) = rot c.arg (toV x) := by
      funext i
      rcases i with i | i
      · simp [toV, rot, c1, c2]
      · simp [toV, rot, c1, c2]; ring
    rw [hTx, hTx, ← hr c.arg (toV x), ex]

lemma balance {ι : Type*} [Fintype ι] [DecidableEq ι] (T : QT (ι → ℂ)) (r : ℝ) (hU : (T.comp ofV).Normal r) (z : ι → ℂ) :
    ∑ e : ι ⊕ ι, (T.f (z + ofV (Pi.single e 1)) (z + ofV (Pi.single e 1)) (z + ofV (Pi.single e 1)) (z + ofV (Pi.single e 1))
      + T.f (z - ofV (Pi.single e 1)) (z - ofV (Pi.single e 1)) (z - ofV (Pi.single e 1)) (z - ofV (Pi.single e 1))
      - 2 * T.f z z z z - 2 * T.f (ofV (Pi.single e 1)) (ofV (Pi.single e 1)) (ofV (Pi.single e 1)) (ofV (Pi.single e 1)))
      = 12 * r * nq z := by
  have s1 : ∀ v : ι → ℂ, T.f (z + v) (z + v) (z + v) (z + v) + T.f (z - v) (z - v) (z - v) (z - v)
      - 2 * T.f z z z z - 2 * T.f v v v v = 12 * T.f z z v v := by
    intro v
    rw [T.two z v z v, T.swap v v z z, T.s23 z v z v]; ring
  simp only [s1, ← mul_sum]
  have s2 : ∑ e : ι ⊕ ι, T.f z z (ofV (Pi.single e 1)) (ofV (Pi.single e 1)) = r * nq z := by
    have k := (T.comp ofV).T2_one r hU (Matrix.of fun i j => toV z i * toV z j)
    have k2 := (T.comp ofV).T2_decomp (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Matrix.of fun i j => toV z i * toV z j)
      (κ := (ι ⊕ ι) ⊕ Unit) (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim (fun e => Pi.single e 1) fun _ => toV z)
      (fun i j => by
        simp [Fintype.sum_sum_type, Matrix.one_apply, Pi.single_apply])
      (fun i j => by simp [Fintype.sum_sum_type])
    rw [k] at k2
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton, one_mul, mul_one, zero_mul, mul_zero,
      sum_const_zero, add_zero, zero_add] at k2
    have k3 : (Matrix.of fun i j => toV z i * toV z j).trace = nq z := by
      rw [Matrix.trace, Fintype.sum_sum_type, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp [toV, Complex.normSq_apply]
    rw [k3] at k2
    rw [k2, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun e _ => ?_)
    · rw [T.swap]; show _ = T.f _ _ (ofV (toV z)) (ofV (toV z)); rw [of_to]
    · rw [T.swap]; show _ = T.f _ _ (ofV (toV z)) (ofV (toV z)); rw [of_to]
  rw [s2]; ring

theorem convex_circle_quartic_five (p : MvPolynomial (Fin 5 ⊕ Fin 5) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin 5 ⊕ Fin 5 → ℝ => eval x p)
    (hr : ∀ (θ : ℝ) (x : Fin 5 ⊕ Fin 5 → ℝ), eval (rot θ x) p = eval x p) :
    (∃ (k : ℕ) (s : Fin k → MvPolynomial (Fin 5 ⊕ Fin 5) ℝ), (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2) ∨
    ∃ (S : Matrix (Fin 5) (Fin 5) ℂ) (ρ : ℝ), S.det = 1 ∧ 0 < ρ ∧
      (∀ z : Fin 5 → ℂ, ∑ e : Fin 5 ⊕ Fin 5, (eval (toV (act S (z + ofV (Pi.single e 1)))) p
        + eval (toV (act S (z - ofV (Pi.single e 1)))) p - 2 * eval (toV (act S z)) p
        - 2 * eval (toV (act S (ofV (Pi.single e 1)))) p) = 16 * ρ * nq z) ∧
      IsSOS fun x : Fin 5 → ℂ => eval (toV x) p + 11 / 125 * ρ * nq (act S⁻¹ x) ^ 2 := by
  obtain ⟨T, hT, hC, hTx⟩ := tensor_of_poly p hp hc hr
  by_cases hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x
  · right
    obtain ⟨S, r, hS, hr0, hU, hsos⟩ := shift_pd T hT hC (by simp) hpd
    refine ⟨S, 3 / 4 * r, hS, by positivity, fun z => ?_, ?_⟩
    · have k := balance (T.comp (act S)) r hU z
      simp only [← hTx]
      refine Eq.trans ?_ (k.trans (by ring))
      rfl
    · have k := hsos.pull (act S⁻¹)
      have e : ∀ x, act S (act S⁻¹ x) = x := fun x => by
        rw [act_apply, act_apply, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul S (by rw [hS]; exact isUnit_one), Matrix.vecMul_one]
      have e2 : (fun x : Fin 5 → ℂ => eval (toV x) p + 11 / 125 * (3 / 4 * r) * nq (act S⁻¹ x) ^ 2)
          = fun x => T.f (act S (act S⁻¹ x)) (act S (act S⁻¹ x)) (act S (act S⁻¹ x)) (act S (act S⁻¹ x))
            + 33 / 500 * r * nq (act S⁻¹ x) ^ 2 := by
        funext x; rw [e, hTx]; ring
      rw [e2]; exact k
  · left
    push Not at hpd
    obtain ⟨u, hu0, hu1⟩ := hpd
    refine poly_of_fun p ?_
    simp only [← hTx]
    exact sos_of_zero 4 le_rfl T hT hC u hu0 (le_antisymm hu1 (hT u u))
end CircleTheoryFive

end PartA3

#print axioms CircleTheoryFive.mix_bound
#print axioms CircleTheoryFive.core_five
#print axioms CircleTheoryFive.core_trace_five
#print axioms CircleTheoryFive.shift_normal
#print axioms CircleTheoryFive.sos_of_zero
#print axioms CircleTheoryFive.shift_pd
#print axioms CircleTheoryFive.balance
#print axioms CircleTheoryFive.convex_circle_quartic_five
