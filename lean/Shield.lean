namespace Shielding

abbrev P := Int × Int

def nsq (p : P) : Int := p.1 * p.1 + p.2 * p.2

def re (p q : P) : Int := p.1 * q.1 + p.2 * q.2

def im (p q : P) : Int := p.1 * q.2 - p.2 * q.1

def re2 (p q : P) : Int := re p q * re p q - im p q * im p q

def rem (p q r : P) : Int := re p q * re p r - im p q * im p r

def Q3 (a b1 b2 g1 g2 d c : Int) (z0 z1 z2 z3 z4 : P) : Int :=
  a * (nsq z0 * nsq z0 + nsq z1 * nsq z1 + nsq z2 * nsq z2 + nsq z3 * nsq z3 + nsq z4 * nsq z4)
  + b1 * (2 * (nsq z0 * nsq z1 + nsq z1 * nsq z2 + nsq z2 * nsq z3 + nsq z3 * nsq z4 + nsq z4 * nsq z0))
  + b2 * (2 * (nsq z0 * nsq z2 + nsq z1 * nsq z3 + nsq z2 * nsq z4 + nsq z3 * nsq z0 + nsq z4 * nsq z1))
  + g1 * (2 * (re2 z0 z1 + re2 z1 z2 + re2 z2 z3 + re2 z3 z4 + re2 z4 z0))
  + g2 * (2 * (re2 z0 z2 + re2 z1 z3 + re2 z2 z4 + re2 z3 z0 + re2 z4 z1))
  + d * (2 * (nsq z0 * re z4 z1 + nsq z1 * re z0 z2 + nsq z2 * re z1 z3 + nsq z3 * re z2 z4 + nsq z4 * re z3 z0))
  + c * (2 * (rem z0 z4 z1 + rem z1 z0 z2 + rem z2 z1 z3 + rem z3 z2 z4 + rem z4 z3 z0))

def ad (p q : P) : P := (p.1 + q.1, p.2 + q.2)

def sb (p q : P) : P := (p.1 - q.1, p.2 - q.2)

def Hess (a b1 b2 g1 g2 d c : Int) : Prop :=
  ∀ z0 z1 z2 z3 z4 w0 w1 w2 w3 w4 : P,
    0 ≤ Q3 a b1 b2 g1 g2 d c (ad z0 w0) (ad z1 w1) (ad z2 w2) (ad z3 w3) (ad z4 w4)
      + Q3 a b1 b2 g1 g2 d c (sb z0 w0) (sb z1 w1) (sb z2 w2) (sb z3 w3) (sb z4 w4)
      - 2 * Q3 a b1 b2 g1 g2 d c z0 z1 z2 z3 z4 - 2 * Q3 a b1 b2 g1 g2 d c w0 w1 w2 w3 w4

section cuts
variable {a b1 b2 g1 g2 : Int}

theorem cutD_gradeC (h : Hess a b1 b2 g1 g2 0 0) : 0 ≤ b1 + g1 := by
  have := h (1,0) (0,0) (0,0) (0,0) (0,0) (0,0) (1,0) (0,0) (0,0) (0,0)
  simp [Q3, nsq, re, im, re2, rem, ad, sb] at this; omega

theorem cutC_gradeC (h : Hess a b1 b2 g1 g2 0 0) : 0 ≤ a + b1 + 3 * g1 := by
  have := h (1,0) (0,-1) (0,0) (0,0) (0,0) (0,-1) (1,0) (0,0) (0,0) (0,0)
  simp [Q3, nsq, re, im, re2, rem, ad, sb] at this; omega

theorem cutA_gradeC (h : Hess a b1 b2 g1 g2 0 0) : 0 ≤ 2643 * a + 2144 * b1 - 1425 * b2 + 2144 * g1 - 1425 * g2 := by
  have := h (5,0) (4,0) (4,0) (5,0) (0,0) (5,0) (4,0) (-4,0) (-5,0) (0,0)
  simp [Q3, nsq, re, im, re2, rem, ad, sb] at this; omega

theorem cutB_gradeC (h : Hess a b1 b2 g1 g2 0 0) : 0 ≤ 49683 * a + 42039 * b1 - 26200 * b2 + 55161 * g1 + 26200 * g2 := by
  have := h (10,0) (-9,0) (0,9) (0,-10) (0,0) (10,0) (-9,0) (0,-9) (0,10) (0,0)
  simp [Q3, nsq, re, im, re2, rem, ad, sb] at this; omega

theorem r1_farkas_gradeC (h : Hess a b1 b2 g1 g2 0 0) : 2986800 * (a + b1 + b2) ≤ 9708018 * a + 8749358 * (b1 + g1) := by
  have hA := cutA_gradeC h; have hB := cutB_gradeC h; have hC := cutC_gradeC h; omega

end cuts

theorem nonvacuous_gradeC : Hess 1 0 0 0 0 0 0 := by
  have key : ∀ p q : P, 0 ≤ nsq (ad p q) * nsq (ad p q) + nsq (sb p q) * nsq (sb p q) - 2 * (nsq p * nsq p) - 2 * (nsq q * nsq q) := by
    intro p q
    have e : nsq (ad p q) * nsq (ad p q) + nsq (sb p q) * nsq (sb p q) - 2 * (nsq p * nsq p) - 2 * (nsq q * nsq q)
        = 12 * (re p q * re p q) + 4 * (im p q * im p q) := by
      simp only [nsq, ad, sb, re, im]; grind
    have h1 : 0 ≤ re p q * re p q := by cases Int.le_total 0 (re p q) with
      | inl h => exact Int.mul_nonneg h h
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have h2 : 0 ≤ im p q * im p q := by cases Int.le_total 0 (im p q) with
      | inl h => exact Int.mul_nonneg h h
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    omega
  intro z0 z1 z2 z3 z4 w0 w1 w2 w3 w4
  have h0 := key z0 w0; have h1 := key z1 w1; have h2 := key z2 w2; have h3 := key z3 w3; have h4 := key z4 w4
  simp only [Q3, Int.zero_mul, Int.one_mul, Int.add_zero]; omega

theorem shield_gradeC {a b1 b2 g1 g2 d c : Int} (h : Hess a b1 b2 g1 g2 d c) : d + c ≤ 2 * (b1 + g1) ∧ -(d + c) ≤ 2 * (b1 + g1) := by
  have h1 := h (0,0) (1,0) (0,0) (0,0) (1,0) (1,0) (0,0) (0,0) (0,0) (0,0)
  have h2 := h (0,0) (1,0) (0,0) (0,0) (-1,0) (1,0) (0,0) (0,0) (0,0) (0,0)
  simp [Q3, nsq, re, im, re2, rem, ad, sb] at h1 h2; omega

def ng (p : P) : P := (-p.1, -p.2)

theorem nsq_ng_gradeC (p : P) : nsq (ng p) = nsq p := by simp [nsq, ng, Int.neg_mul_neg]
theorem re_ngl_gradeC (p q : P) : re (ng p) q = -re p q := by simp only [re, ng, Int.neg_mul]; omega
theorem re_ngr_gradeC (p q : P) : re p (ng q) = -re p q := by simp only [re, ng, Int.mul_neg]; omega
theorem im_ngl_gradeC (p q : P) : im (ng p) q = -im p q := by simp only [im, ng, Int.neg_mul]; omega
theorem im_ngr_gradeC (p q : P) : im p (ng q) = -im p q := by simp only [im, ng, Int.mul_neg]; omega
theorem ad_ng_gradeC (p q : P) : ad (ng p) (ng q) = ng (ad p q) := by
  apply Prod.ext <;> simp only [ad, ng] <;> omega
theorem sb_ng_gradeC (p q : P) : sb (ng p) (ng q) = ng (sb p q) := by
  apply Prod.ext <;> simp only [sb, ng] <;> omega

theorem q3_avg_gradeC (a b1 b2 g1 g2 d c : Int) (z0 z1 z2 z3 z4 : P) :
    Q3 a b1 b2 g1 g2 d c z0 z1 z2 z3 z4 + Q3 a b1 b2 g1 g2 d c z0 (ng z1) (ng z2) z3 z4
      + Q3 a b1 b2 g1 g2 d c z0 z1 z2 (ng z3) z4 + Q3 a b1 b2 g1 g2 d c z0 (ng z1) (ng z2) (ng z3) z4
      = 4 * Q3 a b1 b2 g1 g2 0 0 z0 z1 z2 z3 z4 := by
  simp only [Q3, re2, rem, nsq_ng_gradeC, re_ngl_gradeC, re_ngr_gradeC, im_ngl_gradeC, im_ngr_gradeC, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  grind

theorem hess_avg_gradeC {a b1 b2 g1 g2 d c : Int} (h : Hess a b1 b2 g1 g2 d c) : Hess a b1 b2 g1 g2 0 0 := by
  intro z0 z1 z2 z3 z4 w0 w1 w2 w3 w4
  have h1 := h z0 z1 z2 z3 z4 w0 w1 w2 w3 w4
  have h2 := h z0 (ng z1) (ng z2) z3 z4 w0 (ng w1) (ng w2) w3 w4
  have h3 := h z0 z1 z2 (ng z3) z4 w0 w1 w2 (ng w3) w4
  have h4 := h z0 (ng z1) (ng z2) (ng z3) z4 w0 (ng w1) (ng w2) (ng w3) w4
  simp only [ad_ng_gradeC, sb_ng_gradeC] at h2 h3 h4
  have e1 := q3_avg_gradeC a b1 b2 g1 g2 d c (ad z0 w0) (ad z1 w1) (ad z2 w2) (ad z3 w3) (ad z4 w4)
  have e2 := q3_avg_gradeC a b1 b2 g1 g2 d c (sb z0 w0) (sb z1 w1) (sb z2 w2) (sb z3 w3) (sb z4 w4)
  have e3 := q3_avg_gradeC a b1 b2 g1 g2 d c z0 z1 z2 z3 z4
  have e4 := q3_avg_gradeC a b1 b2 g1 g2 d c w0 w1 w2 w3 w4
  omega

theorem cutE_gradeC {a b1 b2 g1 g2 : Int} (h : Hess a b1 b2 g1 g2 0 0) : 0 ≤ b2 + g2 := by
  have := h (1,0) (0,0) (0,0) (0,0) (0,0) (0,0) (0,0) (1,0) (0,0) (0,0)
  simp [Q3, nsq, re, im, re2, rem, ad, sb] at this; omega

theorem sigma1_bound_gradeC {a b1 b2 g1 g2 d c : Int} (h : Hess a b1 b2 g1 g2 d c) :
    18 * 2986800 * (a + b1 + b2) ≤ 9708018 * (18 * a + 22 * (b1 + g1) + 2 * (b2 + g2) + (d + c)) := by
  have hs := (shield_gradeC h).2; have h0 := hess_avg_gradeC h
  have hD := cutD_gradeC h0; have hE := cutE_gradeC h0; have hR := r1_farkas_gradeC h0
  omega

theorem sigma2_chain_gradeC (a m n t1 t2 s : Int) (ha : 0 ≤ a) (h1 : -t1 ≤ 2 * m) (h2 : -t2 ≤ 2 * n)
    (hf : 2986800 * s ≤ 9708018 * a + 8749358 * m) : 31 * 2986800 * s ≤ 8749358 * (35 * a + 41 * m + 4 * n + 5 * t1 + 2 * t2) := by omega

theorem closed_form_digits_gradeC : ∀ p q p' q' : Int, p = 223606797749 → p' = p + 1 → q = 264575131106 → q' = q + 1 →
    p * p < 5 * 10 ^ 22 ∧ 5 * 10 ^ 22 < p' * p' ∧ q * q < 7 * 10 ^ 22 ∧ 7 * 10 ^ 22 < q' * q' ∧
    12 * p' * 10 ^ 8 < (10 ^ 8 - 58717813) * (5 * (3 * p + 2 * q + 10 ^ 11)) ∧
    (10 ^ 8 - 58717814) * (5 * (3 * p' + 2 * q' + 10 ^ 11)) < 12 * p * 10 ^ 8 := by
  intro p q p' q' h1 h2 h3 h4; subst h1 h2 h3 h4; decide

theorem zonal_quadratic_gradeC (m R : Int) :
    9 * (1 - R) * (m * (m - 1) - 2 * R) * (m - 1) - m * ((m - 1 + 2 * R) * (m - 1 + 2 * R))
      = 2 * (7 * m - 9) * (R * R) - (m - 1) * (9 * (m * m) - 5 * m + 18) * R + 8 * m * ((m - 1) * (m - 1)) := by grind

theorem zonal_factor_gradeC (R : Int) :
    2 * (7 * 2 - 9) * (R * R) - (2 - 1) * (9 * (2 * 2) - 5 * 2 + 18) * R + 8 * 2 * ((2 - 1) * (2 - 1)) = 2 * ((2 - 5 * R) * (4 - R)) ∧
    2 * (7 * 5 - 9) * (R * R) - (5 - 1) * (9 * (5 * 5) - 5 * 5 + 18) * R + 8 * 5 * ((5 - 1) * (5 - 1)) = 4 * ((13 * R - 10) * (R - 16)) := by
  constructor <;> grind

theorem quintic_gradeC (n : Int) : n^5 + 12 * n^4 + 37 * n^3 - 18 * n^2 - 128 * n + 96 = (n - 1)^2 * (n + 4)^2 * (n + 6) := by grind

theorem transition_gradeC (k : Nat) : 9 * (k + 4) < (k + 2) * (k + 2) * (k + 10) := by
  have e : (k + 2) * (k + 2) * (k + 10) = k * k * k + 14 * (k * k) + 44 * k + 40 := by grind
  omega

theorem transition_small_gradeC : (3 - 2) * (3 - 2) * (3 + 6) < 9 * 3 ∧ (2 - 2) * (2 - 2) * (2 + 6) < 9 * 2 := by decide

end Shielding

#print axioms Shielding.r1_farkas_gradeC
#print axioms Shielding.nonvacuous_gradeC
#print axioms Shielding.shield_gradeC
#print axioms Shielding.hess_avg_gradeC
#print axioms Shielding.sigma1_bound_gradeC
#print axioms Shielding.sigma2_chain_gradeC
#print axioms Shielding.closed_form_digits_gradeC
#print axioms Shielding.zonal_quadratic_gradeC
#print axioms Shielding.zonal_factor_gradeC
#print axioms Shielding.quintic_gradeC
#print axioms Shielding.transition_gradeC
#print axioms Shielding.transition_small_gradeC
