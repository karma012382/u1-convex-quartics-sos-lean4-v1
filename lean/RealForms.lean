import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix

section PartA1

open Finset

namespace RealTheory

structure QT (V : Type*) [AddCommGroup V] [Module ℝ V] where
  f : V → V → V → V → ℝ
  add1 : ∀ x x' y z w, f (x + x') y z w = f x y z w + f x' y z w
  smul1 : ∀ (c : ℝ) x y z w, f (c • x) y z w = c * f x y z w
  s12 : ∀ x y z w, f x y z w = f y x z w
  s23 : ∀ x y z w, f x y z w = f x z y w
  s34 : ∀ x y z w, f x y z w = f x y w z

namespace QT

section basic
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (T : QT V)

lemma add2 (x y y' z w) : T.f x (y + y') z w = T.f x y z w + T.f x y' z w := by
  rw [T.s12, T.add1, T.s12 y, T.s12 y']
lemma add3 (x y z z' w) : T.f x y (z + z') w = T.f x y z w + T.f x y z' w := by
  rw [T.s23, T.add2, T.s23 x z, T.s23 x z']
lemma add4 (x y z w w') : T.f x y z (w + w') = T.f x y z w + T.f x y z w' := by
  rw [T.s34, T.add3, T.s34 x y w, T.s34 x y w']
lemma smul2 (c : ℝ) (x y z w) : T.f x (c • y) z w = c * T.f x y z w := by
  rw [T.s12, T.smul1, T.s12 y]
lemma smul3 (c : ℝ) (x y z w) : T.f x y (c • z) w = c * T.f x y z w := by
  rw [T.s23, T.smul2, T.s23 x z]
lemma smul4 (c : ℝ) (x y z w) : T.f x y z (c • w) = c * T.f x y z w := by
  rw [T.s34, T.smul3, T.s34 x y w]
lemma sub1 (x x' y z w) : T.f (x - x') y z w = T.f x y z w - T.f x' y z w := by
  have h := T.smul1 (-1) x' y z w
  rw [neg_one_smul] at h
  rw [sub_eq_add_neg, T.add1, h]; ring
lemma sub2 (x y y' z w) : T.f x (y - y') z w = T.f x y z w - T.f x y' z w := by
  rw [T.s12, T.sub1, T.s12 y, T.s12 y']
lemma sub3 (x y z z' w) : T.f x y (z - z') w = T.f x y z w - T.f x y z' w := by
  rw [T.s23, T.sub2, T.s23 x z, T.s23 x z']
lemma sub4 (x y z w w') : T.f x y z (w - w') = T.f x y z w - T.f x y z w' := by
  rw [T.s34, T.sub3, T.s34 x y w, T.s34 x y w']
lemma zero1 (y z w) : T.f 0 y z w = 0 := by
  have h := T.smul1 0 0 y z w
  simpa using h
lemma zero2 (x z w) : T.f x 0 z w = 0 := by rw [T.s12, T.zero1]
lemma zero3 (x y w) : T.f x y 0 w = 0 := by rw [T.s23, T.zero2]
lemma zero4 (x y z) : T.f x y z 0 = 0 := by rw [T.s34, T.zero3]
lemma sum1 {κ : Type*} (s : Finset κ) (g : κ → V) (y z w) :
    T.f (∑ a ∈ s, g a) y z w = ∑ a ∈ s, T.f (g a) y z w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.zero1]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, T.add1, ih]
lemma sum2 {κ : Type*} (s : Finset κ) (g : κ → V) (x z w) :
    T.f x (∑ a ∈ s, g a) z w = ∑ a ∈ s, T.f x (g a) z w := by
  rw [T.s12, T.sum1]; exact sum_congr rfl fun a _ => T.s12 _ _ _ _
lemma sum3 {κ : Type*} (s : Finset κ) (g : κ → V) (x y w) :
    T.f x y (∑ a ∈ s, g a) w = ∑ a ∈ s, T.f x y (g a) w := by
  rw [T.s23, T.sum2]; exact sum_congr rfl fun a _ => T.s23 _ _ _ _
lemma sum4 {κ : Type*} (s : Finset κ) (g : κ → V) (x y z) :
    T.f x y z (∑ a ∈ s, g a) = ∑ a ∈ s, T.f x y z (g a) := by
  rw [T.s34, T.sum3]; exact sum_congr rfl fun a _ => T.s34 _ _ _ _

def Conv : Prop := ∀ x y, 0 ≤ T.f x x y y

def comp {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (L : V' →ₗ[ℝ] V) : QT V' where
  f x y z w := T.f (L x) (L y) (L z) (L w)
  add1 := by intros; simp [T.add1]
  smul1 := by intros; simp [T.smul1]
  s12 := by intros; exact T.s12 _ _ _ _
  s23 := by intros; exact T.s23 _ _ _ _
  s34 := by intros; exact T.s34 _ _ _ _

lemma swap (a b c d : V) : T.f a b c d = T.f c d a b := by
  rw [T.s23, T.s12, T.s34, T.s23]

lemma two (X p Y q : V) :
    T.f (X + p) (X + p) (Y + q) (Y + q) + T.f (X - p) (X - p) (Y - q) (Y - q) =
      2 * (T.f X X Y Y + T.f p p Y Y + T.f X X q q + T.f p p q q + 4 * T.f X p Y q) := by
  simp only [T.add1, T.add2, T.add3, T.add4, T.sub1, T.sub2, T.sub3, T.sub4]
  rw [T.s12 p X Y Y, T.s12 p X Y q, T.s12 p X q Y, T.s12 p X q q, T.s34 X X q Y, T.s34 X p q Y,
    T.s34 p p q Y]
  ring

lemma pair_id (v w : V) :
    T.f (v + w) (v + w) (v - w) (v - w) = T.f v v v v + T.f w w w w - 2 * T.f v v w w := by
  simp only [T.add1, T.add2, T.sub3, T.sub4]
  rw [T.s12 w v v v, T.s12 w v v w, T.s12 w v w v, T.s12 w v w w, T.s34 v v w v, T.s34 v w w v,
    T.s34 w w w v, T.s23 v w v v, T.s34 v v w v, T.s23 v w v w, T.swap w w v v, T.s34 w w v w,
    show T.f w w w v = T.f v w w w by rw [T.swap w w w v, T.s12 w v w w]]
  ring

lemma sign_avg (hT : T.Conv) {κ : Type*} [DecidableEq κ] (p q : κ → V) (s : Finset κ) :
    ∀ X Y : V, 0 ≤ T.f X X Y Y
      + ∑ a ∈ s, (T.f (p a) (p a) Y Y + T.f X X (q a) (q a) + 4 * T.f X (p a) Y (q a))
      + ∑ a ∈ s, ∑ b ∈ s, (T.f (p a) (p a) (q b) (q b) + 2 * T.f (p a) (p b) (q a) (q b))
      - 2 * ∑ a ∈ s, T.f (p a) (p a) (q a) (q a) := by
  induction s using Finset.induction_on with
  | empty => intro X Y; simpa using hT X Y
  | insert c s hc ih =>
    intro X Y
    have h1 := ih (X + p c) (Y + q c)
    have h2 := ih (X - p c) (Y - q c)
    have e0 := T.two X (p c) Y (q c)
    have e1 : ∑ a ∈ s, (T.f (p a) (p a) (Y + q c) (Y + q c)
          + T.f (X + p c) (X + p c) (q a) (q a) + 4 * T.f (X + p c) (p a) (Y + q c) (q a))
        + ∑ a ∈ s, (T.f (p a) (p a) (Y - q c) (Y - q c)
          + T.f (X - p c) (X - p c) (q a) (q a) + 4 * T.f (X - p c) (p a) (Y - q c) (q a))
        = 2 * ∑ a ∈ s, (T.f (p a) (p a) Y Y + T.f X X (q a) (q a) + 4 * T.f X (p a) Y (q a))
        + 2 * ∑ a ∈ s, (T.f (p c) (p c) (q a) (q a) + 2 * T.f (p c) (p a) (q c) (q a))
        + 2 * ∑ a ∈ s, (T.f (p a) (p a) (q c) (q c) + 2 * T.f (p a) (p c) (q a) (q c)) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [T.add1, T.add2, T.add3, T.add4, T.sub1, T.sub2, T.sub3, T.sub4]
      rw [T.s12 (p a) (p c) (q a) (q c), T.s34 (p c) (p a) (q a) (q c)]
      rw [T.s34 (p a) (p a) (q c) Y, T.s12 (p c) X (q a) (q a)]
      ring
    have e2 : ∑ a ∈ insert c s, ∑ b ∈ insert c s,
          (T.f (p a) (p a) (q b) (q b) + 2 * T.f (p a) (p b) (q a) (q b))
        = 3 * T.f (p c) (p c) (q c) (q c)
        + ∑ a ∈ s, (T.f (p c) (p c) (q a) (q a) + 2 * T.f (p c) (p a) (q c) (q a))
        + ∑ a ∈ s, (T.f (p a) (p a) (q c) (q c) + 2 * T.f (p a) (p c) (q a) (q c))
        + ∑ a ∈ s, ∑ b ∈ s,
          (T.f (p a) (p a) (q b) (q b) + 2 * T.f (p a) (p b) (q a) (q b)) := by
      rw [sum_insert hc, sum_insert hc]
      have : ∀ a ∈ s, ∑ b ∈ insert c s,
          (T.f (p a) (p a) (q b) (q b) + 2 * T.f (p a) (p b) (q a) (q b))
          = (T.f (p a) (p a) (q c) (q c) + 2 * T.f (p a) (p c) (q a) (q c)) + ∑ b ∈ s,
          (T.f (p a) (p a) (q b) (q b) + 2 * T.f (p a) (p b) (q a) (q b)) :=
        fun a _ => sum_insert hc
      rw [(sum_congr rfl this).trans sum_add_distrib]
      ring
    rw [e2, sum_insert hc, sum_insert hc]
    linarith
end basic

end QT

end RealTheory

end PartA1

section PartA2

open Finset

namespace RealTheory

lemma vec_core {κ : Type*} [Fintype κ] (hn : Fintype.card κ ≤ 5) (b : κ → κ → ℝ)
    (hb0 : ∀ a c, 0 ≤ b a c) (hsym : ∀ a c, b a c = b c a) (l : κ → ℝ)
    (h1 : 0 ≤ ∑ a, ∑ c, (|l a| * |l c| * b a c + 2 * (l a * l c * b a c))
      - 2 * ∑ a, l a ^ 2 * b a a)
    (h2 : ∀ a c X Y, 0 ≤ X → 0 ≤ Y → 2 * b a c * X * Y ≤ b a a * X ^ 2 + b c c * Y ^ 2) :
    0 ≤ 118 * ∑ a, ∑ c, l a * l c * b a c + 29 * ∑ a, ∑ c, l c ^ 2 * b a c := by
  classical
  set p : κ → ℝ := fun a => if 0 ≤ l a then 1 else 0 with hp
  set m : κ → ℝ := fun a => if 0 ≤ l a then 0 else 1 with hm
  have hpm : ∑ a, p a = ((univ.filter fun a => 0 ≤ l a).card : ℝ) := by simp [hp]
  have hmm : ∑ a, m a = ((univ.filter fun a => ¬ 0 ≤ l a).card : ℝ) := by
    simp [hm, Finset.sum_ite]
  have hcard : (univ.filter fun a => 0 ≤ l a).card + (univ.filter fun a => ¬ 0 ≤ l a).card ≤ 5 := by
    rw [Finset.card_filter_add_card_filter_not]; simpa using hn
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ 20 * r * ∑ a, m a ≤ 49 ∧ 20 * ∑ a, p a ≤ 49 * r := by
    rw [hpm, hmm]
    generalize (univ.filter fun a => 0 ≤ l a).card = s at hcard
    generalize (univ.filter fun a => ¬ 0 ≤ l a).card = t at hcard
    have ht : t ≤ 5 := by omega
    interval_cases t
    · have : (s : ℝ) ≤ 5 := by exact_mod_cast (by omega : s ≤ 5)
      exact ⟨5, by norm_num, by norm_num, by linarith⟩
    · have : (s : ℝ) ≤ 4 := by exact_mod_cast (by omega : s ≤ 4)
      exact ⟨2, by norm_num, by norm_num, by linarith⟩
    · have : (s : ℝ) ≤ 3 := by exact_mod_cast (by omega : s ≤ 3)
      exact ⟨49 / 40, by norm_num, by norm_num, by linarith⟩
    · have : (s : ℝ) ≤ 2 := by exact_mod_cast (by omega : s ≤ 2)
      exact ⟨49 / 60, by norm_num, by norm_num, by linarith⟩
    · have : (s : ℝ) ≤ 1 := by exact_mod_cast (by omega : s ≤ 1)
      exact ⟨1 / 2, by norm_num, by norm_num, by linarith⟩
    · have : (s : ℝ) ≤ 0 := by exact_mod_cast (by omega : s ≤ 0)
      exact ⟨1 / 4, by norm_num, by norm_num, by linarith⟩
  set d : κ → ℝ := fun a => l a ^ 2 * b a a with hd
  have hd0 : ∀ a, 0 ≤ d a := fun a => mul_nonneg (sq_nonneg _) (hb0 a a)
  
  have hcross : ∑ a, ∑ c, (|l a| * |l c| * b a c - l a * l c * b a c)
      ≤ 2 * (r * ((∑ a, p a * d a) * ∑ c, m c) + r⁻¹ * ((∑ a, p a) * ∑ c, m c * d c)) := by
    have hpt : ∀ a c, |l a| * |l c| * b a c - l a * l c * b a c
        ≤ (r * (p a * d a * m c) + r⁻¹ * (p a * (m c * d c)))
          + (r * (p c * d c * m a) + r⁻¹ * (p c * (m a * d a))) := by
      intro a c
      have k1 := h2 a c (r * |l a|) |l c| (by positivity) (abs_nonneg _)
      have k2 := h2 c a (r * |l c|) |l a| (by positivity) (abs_nonneg _)
      have k1' : 2 * (|l a| * |l c| * b a c) ≤ r * d a + r⁻¹ * d c := by
        have : r * (2 * (|l a| * |l c| * b a c)) ≤ r * (r * d a + r⁻¹ * d c) := by
          have e : r * (r * d a + r⁻¹ * d c) = r ^ 2 * d a + d c := by field_simp
          rw [e]; simp only [hd]
          rw [mul_pow, sq_abs, sq_abs] at k1
          linarith
        exact le_of_mul_le_mul_left this hr
      have k2' : 2 * (|l a| * |l c| * b a c) ≤ r * d c + r⁻¹ * d a := by
        have : r * (2 * (|l a| * |l c| * b a c)) ≤ r * (r * d c + r⁻¹ * d a) := by
          have e : r * (r * d c + r⁻¹ * d a) = r ^ 2 * d c + d a := by field_simp
          rw [e]; simp only [hd]
          rw [hsym c a, mul_pow, sq_abs, sq_abs] at k2
          linarith
        exact le_of_mul_le_mul_left this hr
      by_cases ha : 0 ≤ l a <;> by_cases hc : 0 ≤ l c
      · simp [hp, hm, ha, hc, abs_of_nonneg]
      · have hc' : l c < 0 := not_le.mp hc
        simp only [hp, hm, ha, hc, ite_true, ite_false]
        rw [abs_of_nonneg ha, abs_of_neg hc'] at *
        linarith
      · have ha' : l a < 0 := not_le.mp ha
        simp only [hp, hm, ha, hc, ite_true, ite_false]
        rw [abs_of_nonneg hc, abs_of_neg ha'] at *
        linarith
      · have hc' : l c < 0 := not_le.mp hc
        have ha' : l a < 0 := not_le.mp ha
        simp [hp, hm, ha, hc, abs_of_neg, ha', hc']
    refine (sum_le_sum fun a _ => sum_le_sum fun c _ => hpt a c).trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    have g1 : ∑ a, ∑ c, r * (p a * d a * m c) = r * ((∑ a, p a * d a) * ∑ c, m c) := by
      rw [sum_mul_sum, mul_sum]; simp only [mul_sum]
    have g2 : ∑ a, ∑ c, r⁻¹ * (p a * (m c * d c)) = r⁻¹ * ((∑ a, p a) * ∑ c, m c * d c) := by
      rw [sum_mul_sum, mul_sum]; simp only [mul_sum]
    have g3 : ∑ a, ∑ c, r * (p c * d c * m a) = r * ((∑ a, p a * d a) * ∑ c, m c) := by
      rw [sum_comm, g1]
    have g4 : ∑ a, ∑ c, r⁻¹ * (p c * (m a * d a)) = r⁻¹ * ((∑ a, p a) * ∑ c, m c * d c) := by
      rw [sum_comm, g2]
    rw [g1, g2, g3, g4]; ring
  have hPd : 0 ≤ ∑ a, p a * d a := sum_nonneg fun a _ => mul_nonneg (by simp only [hp]; split_ifs <;> norm_num) (hd0 a)
  have hMd : 0 ≤ ∑ a, m a * d a := sum_nonneg fun a _ => mul_nonneg (by simp only [hm]; split_ifs <;> norm_num) (hd0 a)
  have hsplit : ∑ a, d a = ∑ a, p a * d a + ∑ a, m a * d a := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
    simp only [hp, hm]; split_ifs <;> ring
  have hD : 10 * ∑ a, ∑ c, (|l a| * |l c| * b a c - l a * l c * b a c) ≤ 49 * ∑ a, d a := by
    have q1 : 20 * (r * ((∑ a, p a * d a) * ∑ c, m c)) ≤ 49 * ∑ a, p a * d a := by
      nlinarith [mul_le_mul_of_nonneg_left hr1 hPd]
    have q2 : 20 * (r⁻¹ * ((∑ a, p a) * ∑ c, m c * d c)) ≤ 49 * ∑ a, m a * d a := by
      have h3 : 20 * (r⁻¹ * ∑ a, p a) ≤ 49 := by
        have := mul_le_mul_of_nonneg_left hr2 (inv_pos.mpr hr).le
        rw [show r⁻¹ * (49 * r) = 49 by field_simp] at this
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hMd]
    linarith
  
  have hW : ∑ a, ∑ c, |l a| * |l c| * b a c ≤ ∑ a, ∑ c, l c ^ 2 * b a c := by
    have hs : ∑ a, ∑ c, l c ^ 2 * b a c = ∑ a, ∑ c, l a ^ 2 * b a c := by
      rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hsym]
    have : 2 * ∑ a, ∑ c, |l a| * |l c| * b a c
        ≤ ∑ a, ∑ c, l c ^ 2 * b a c + ∑ a, ∑ c, l a ^ 2 * b a c := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun c _ => ?_
      have hq := mul_nonneg (sq_nonneg (|l a| - |l c|)) (hb0 a c)
      rw [sub_sq, sq_abs, sq_abs] at hq
      linarith
    linarith
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h1 hD
  simp only [hd] at hD
  linarith

end RealTheory

end PartA2

section PartA3

open Finset

namespace RealTheory

lemma spec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    ∃ (l : ι → ℝ) (w : ι → ι → ℝ), (∀ i j, A i j = ∑ a, l a * (w a i * w a j)) ∧
      (∀ i j, ∑ a, w a i * w a j = if i = j then 1 else 0) ∧
      (∀ a c, ∑ i, w a i * w c i = if a = c then 1 else 0) := by
  have hH : A.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have h1 : (hH.eigenvectorUnitary : Matrix ι ι ℝ) * star (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have h2 : star (hH.eigenvectorUnitary : Matrix ι ι ℝ) * (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  generalize (hH.eigenvectorUnitary : Matrix ι ι ℝ) = U at hs h1 h2
  generalize hH.eigenvalues = l at hs
  refine ⟨l, fun a i => U i a, fun i j => ?_, fun i j => ?_, fun a c => ?_⟩
  · have := congrFun (congrFun hs i) j
    rw [this, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp; ring
  · have := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · have := congrFun (congrFun h2 a) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this

lemma first_order (A B C D : ℝ) (h : ∀ s : ℝ, -1 < s → 0 ≤ A * s + B * s ^ 2 + C * s ^ 3 + D * s ^ 4) :
    A = 0 := by
  have hd : HasDerivAt (fun s : ℝ => A * s + B * s ^ 2 + C * s ^ 3 + D * s ^ 4) A 0 := by
    have h1 := (((hasDerivAt_id (0:ℝ)).const_mul A).add ((hasDerivAt_pow 2 (0:ℝ)).const_mul B)).add
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul C) |>.add ((hasDerivAt_pow 4 (0:ℝ)).const_mul D)
    have e : A * 1 + B * (((2:ℕ):ℝ) * 0 ^ (2 - 1)) + C * (((3:ℕ):ℝ) * 0 ^ (3 - 1))
        + D * (((4:ℕ):ℝ) * 0 ^ (4 - 1)) = A := by norm_num
    rw [e] at h1
    exact h1
  refine IsLocalMin.hasDerivAt_eq_zero (f := fun s : ℝ => A * s + B * s ^ 2 + C * s ^ 3 + D * s ^ 4) ?_ hd
  filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with s hs
  simpa using h s hs

lemma slope_nonneg (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  have h1 := h ((|a| + 1) / (-b)) (by have := abs_nonneg a; have : 0 < -b := by linarith
                                      positivity)
  have h2 : (|a| + 1) / (-b) * b = -(|a| + 1) := by
    have hb' : b ≠ 0 := hb.ne
    field_simp
  rw [h2] at h1
  linarith [le_abs_self a]

lemma slope_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a + t * b) : b = 0 := by
  have h1 := slope_nonneg a b fun t _ => h t
  have h2 := slope_nonneg a (-b) fun t _ => by have := h (-t); linarith
  linarith

end RealTheory

end PartA3

section PartB1

open Finset

namespace RealTheory
namespace QT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma vec_sum (x : ι → ℝ) : ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma expand12 (T : QT (ι → ℝ)) (x y z w : ι → ℝ) :
    T.f x y z w = ∑ i, ∑ j, x i * y j * T.f (Pi.single i 1) (Pi.single j 1) z w := by
  conv_lhs => rw [← vec_sum x, ← vec_sum y]
  rw [T.sum1]
  refine sum_congr rfl fun i _ => ?_
  rw [T.sum2]
  refine sum_congr rfl fun j _ => ?_
  rw [T.smul1, T.smul2]; ring

lemma expand34 (T : QT (ι → ℝ)) (x y z w : ι → ℝ) :
    T.f x y z w = ∑ k, ∑ l, z k * w l * T.f x y (Pi.single k 1) (Pi.single l 1) := by
  rw [T.swap, T.expand12]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [T.swap]

def T2 (T : QT (ι → ℝ)) (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * ∑ k, ∑ l, B k l *
    T.f (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)

omit [DecidableEq ι] in
lemma lin_decomp {κ : Type*} [Fintype κ] (A t : ι → ι → ℝ) (α : κ → ℝ) (w : κ → ι → ℝ)
    (hA : ∀ i j, A i j = ∑ a, α a * (w a i * w a j)) :
    ∑ i, ∑ j, A i j * t i j = ∑ a, α a * ∑ i, ∑ j, w a i * w a j * t i j := by
  calc ∑ i, ∑ j, A i j * t i j = ∑ i, ∑ a, ∑ j, α a * (w a i * w a j * t i j) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [hA, sum_mul]
        exact sum_congr rfl fun a _ => by ring
    _ = ∑ a, α a * ∑ i, ∑ j, w a i * w a j * t i j := by
        rw [sum_comm]
        simp only [mul_sum]

lemma T2_decomp {κ : Type*} [Fintype κ] (T : QT (ι → ℝ)) (A B : Matrix ι ι ℝ) (α β : κ → ℝ)
    (w : κ → ι → ℝ) (hA : ∀ i j, A i j = ∑ a, α a * (w a i * w a j))
    (hB : ∀ i j, B i j = ∑ a, β a * (w a i * w a j)) :
    T.T2 A B = ∑ a, ∑ c, α a * β c * T.f (w a) (w a) (w c) (w c) := by
  unfold T2
  have h1 : ∀ i j, ∑ k, ∑ l, B k l *
      T.f (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
      = ∑ c, β c * T.f (Pi.single i 1) (Pi.single j 1) (w c) (w c) := by
    intro i j
    rw [lin_decomp B _ β w hB]
    exact sum_congr rfl fun c _ => by rw [← T.expand34]
  simp only [h1]
  rw [lin_decomp A _ α w hA]
  refine sum_congr rfl fun a _ => ?_
  calc α a * ∑ i, ∑ j, w a i * w a j *
        ∑ c, β c * T.f (Pi.single i 1) (Pi.single j 1) (w c) (w c)
      = α a * ∑ c, β c * T.f (w a) (w a) (w c) (w c) := by
        congr 1
        calc _ = ∑ i, ∑ c, ∑ j, β c * (w a i * w a j *
              T.f (Pi.single i 1) (Pi.single j 1) (w c) (w c)) := by
              refine sum_congr rfl fun i _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun j _ => ?_
              rw [mul_sum]
              exact sum_congr rfl fun c _ => by ring
          _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun c _ => ?_
              rw [T.expand12 (w a) (w a)]
              simp only [mul_sum]
    _ = _ := by
        rw [mul_sum]; exact sum_congr rfl fun c _ => by ring

omit [DecidableEq ι] in

lemma sq_decomp [DecidableEq ι] (A : Matrix ι ι ℝ) (l : ι → ℝ) (w : ι → ι → ℝ)
    (h1 : ∀ i j, A i j = ∑ a, l a * (w a i * w a j))
    (h3 : ∀ a c, ∑ i, w a i * w c i = if a = c then 1 else 0) (i j : ι) :
    (A * A) i j = ∑ a, l a ^ 2 * (w a i * w a j) := by
  have eig : ∀ c, ∑ k, A i k * w c k = l c * w c i := by
    intro c
    calc ∑ k, A i k * w c k = ∑ k, ∑ a, l a * w a i * (w a k * w c k) := by
          refine sum_congr rfl fun k _ => ?_
          rw [h1, sum_mul]; exact sum_congr rfl fun a _ => by ring
      _ = ∑ a, l a * w a i * ∑ k, w a k * w c k := by rw [sum_comm]; simp only [mul_sum]
      _ = _ := by simp [h3]
  calc (A * A) i j = ∑ k, ∑ c, l c * w c j * (A i k * w c k) := by
        rw [Matrix.mul_apply]
        refine sum_congr rfl fun k _ => ?_
        rw [h1 k j, mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ = ∑ c, l c * w c j * ∑ k, A i k * w c k := by rw [sum_comm]; simp only [mul_sum]
    _ = _ := sum_congr rfl fun c _ => by rw [eig]; ring

theorem core (T : QT (ι → ℝ)) (hT : T.Conv) (hn : Fintype.card ι ≤ 5) (A : Matrix ι ι ℝ)
    (hA : A.IsSymm) : 0 ≤ 118 * T.T2 A A + 29 * T.T2 1 (A * A) := by
  obtain ⟨l, w, h1, h2, h3⟩ := spec A hA
  have hone : ∀ i j, (1 : Matrix ι ι ℝ) i j = ∑ a, (1:ℝ) * (w a i * w a j) := by
    intro i j; rw [Matrix.one_apply, ← h2]; simp
  rw [T.T2_decomp A A l l w h1 h1,
    T.T2_decomp 1 (A * A) (fun _ => 1) (fun a => l a ^ 2) w hone (sq_decomp A l w h1 h3)]
  simp only [one_mul]
  refine vec_core hn (fun a c => T.f (w a) (w a) (w c) (w c)) (fun a c => hT _ _)
    (fun a c => T.swap _ _ _ _) l ?_ ?_
  · set r : ι → ℝ := fun a => Real.sqrt |l a| with hr
    set g : ι → ℝ := fun a => if 0 ≤ l a then 1 else -1 with hg
    have r2 : ∀ a, r a * r a = |l a| := fun a => Real.mul_self_sqrt (abs_nonneg _)
    have g2 : ∀ a, g a * g a = 1 := fun a => by simp only [hg]; split_ifs <;> norm_num
    have gl : ∀ a, g a * |l a| = l a := fun a => by
      simp only [hg]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    have h := T.sign_avg hT (fun a => r a • w a) (fun a => (g a * r a) • w a) univ 0 0
    simp only [T.zero1, T.zero3, mul_zero, add_zero, sum_const_zero, zero_add] at h
    have k1 : ∀ a c, T.f (r a • w a) (r a • w a) ((g c * r c) • w c) ((g c * r c) • w c)
        = |l a| * |l c| * T.f (w a) (w a) (w c) (w c) := by
      intro a c
      rw [T.smul1, T.smul2, T.smul3, T.smul4]
      calc _ = (r a * r a) * ((g c * g c) * (r c * r c)) * T.f (w a) (w a) (w c) (w c) := by ring
        _ = _ := by rw [r2, r2, g2, one_mul]
    have k2 : ∀ a c, T.f (r a • w a) (r c • w c) ((g a * r a) • w a) ((g c * r c) • w c)
        = l a * l c * T.f (w a) (w a) (w c) (w c) := by
      intro a c
      rw [T.smul1, T.smul2, T.smul3, T.smul4, T.s23 (w a) (w c)]
      calc _ = (g a * (r a * r a)) * (g c * (r c * r c)) * T.f (w a) (w a) (w c) (w c) := by ring
        _ = _ := by rw [r2, r2, gl, gl]
    simp only [k1, k2] at h
    have k3 : ∀ a, |l a| * |l a| * T.f (w a) (w a) (w a) (w a)
        = l a ^ 2 * T.f (w a) (w a) (w a) (w a) := fun a => by rw [← sq, sq_abs]
    simp only [k3] at h
    exact h
  · intro a c X Y hX hY
    have h := hT (Real.sqrt X • w a + Real.sqrt Y • w c) (Real.sqrt X • w a - Real.sqrt Y • w c)
    rw [T.pair_id] at h
    simp only [T.smul1, T.smul2, T.smul3, T.smul4] at h
    have hx := Real.mul_self_sqrt hX
    have hy := Real.mul_self_sqrt hY
    generalize Real.sqrt X = x at h hx
    generalize Real.sqrt Y = y at h hy
    subst hx hy
    linarith

end QT
end RealTheory

end PartB1

section PartB2

open Finset

namespace RealTheory
namespace QT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cont (T : QT (ι → ℝ)) :
    Continuous fun v : (ι → ℝ) × (ι → ℝ) => T.f v.1 v.1 v.2 v.2 := by
  have h : ∀ x y z w : ι → ℝ, T.f x y z w = ∑ i, ∑ j, x i * (y j * ∑ k, ∑ l, z k * (w l *
      T.f (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1))) := by
    have vs : ∀ x : ι → ℝ, ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by
      intro x; ext j; simp [Finset.sum_apply, Pi.single_apply]
    intro x y z w
    conv_lhs => rw [← vs x, ← vs y, ← vs z, ← vs w]
    rw [T.sum1]; refine sum_congr rfl fun i _ => ?_
    rw [T.sum2]; refine sum_congr rfl fun j _ => ?_
    rw [T.smul1, T.smul2]; congr 2
    rw [T.sum3]; refine sum_congr rfl fun k _ => ?_
    rw [T.sum4]; refine sum_congr rfl fun l _ => ?_
    rw [T.smul3, T.smul4]
  rw [show (fun v : (ι → ℝ) × (ι → ℝ) => T.f v.1 v.1 v.2 v.2) = _ from
    funext fun v => h v.1 v.1 v.2 v.2]
  fun_prop

lemma lower (T : QT (ι → ℝ)) (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x, μ * ‖x‖ ^ 4 ≤ T.f x x x x := by
  have hc : Continuous fun x : ι → ℝ => T.f x x x x := by
    have := T.cont.comp (continuous_id.prodMk continuous_id : Continuous fun x : ι → ℝ => (x, x))
    exact this
  rcases (Metric.sphere (0 : ι → ℝ) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      rw [h] at this; exact this
    subst hx; simp [T.zero1]
  · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn h hc.continuousOn
    have hx0' : x0 ≠ 0 := by
      rintro rfl; simp at hx0
    refine ⟨_, hpd x0 hx0', fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [T.zero1]
    · have hN : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hm : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN]
      have h1 : T.f x0 x0 x0 x0 ≤ T.f (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := hmin hm
      rw [T.smul1, T.smul2, T.smul3, T.smul4] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖x‖ ^ 4)
      have h3 : ‖x‖⁻¹ * (‖x‖⁻¹ * (‖x‖⁻¹ * (‖x‖⁻¹ * T.f x x x x))) * ‖x‖ ^ 4 = T.f x x x x := by
        field_simp
      linarith

def Phi (T : QT (ι → ℝ)) (M : ι → ι → ℝ) : ℝ := ∑ l, ∑ k, T.f (M k) (M k) (M l) (M l)

lemma exists_min (T : QT (ι → ℝ)) (hT : T.Conv) (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) :
    ∃ S : Matrix ι ι ℝ, S.det = 1 ∧ ∀ M : Matrix ι ι ℝ, M.det = 1 → T.Phi S ≤ T.Phi M := by
  obtain ⟨μ, hμ, hlow⟩ := T.lower hpd
  have hcP : Continuous fun M : ι → ι → ℝ => T.Phi M := by
    unfold Phi
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => ?_
    have hk : Continuous fun M : ι → ι → ℝ => (M k, M l) :=
      (continuous_apply k).prodMk (continuous_apply l)
    exact T.cont.comp hk
  have hcd : Continuous fun M : ι → ι → ℝ => Matrix.det (Matrix.of M) :=
    Continuous.matrix_det (by exact continuous_id)
  set c := T.Phi (1 : Matrix ι ι ℝ) with hc
  set K : Set (ι → ι → ℝ) := {M | Matrix.det (Matrix.of M) = 1 ∧ T.Phi M ≤ c} with hK
  have hclosed : IsClosed K :=
    (isClosed_eq hcd continuous_const).inter (isClosed_le hcP continuous_const)
  have hrow : ∀ M : ι → ι → ℝ, ∀ i, T.f (M i) (M i) (M i) (M i) ≤ T.Phi M := by
    intro M i
    calc T.f (M i) (M i) (M i) (M i) ≤ ∑ k, T.f (M k) (M k) (M i) (M i) :=
          single_le_sum (f := fun k => T.f (M k) (M k) (M i) (M i)) (fun k _ => hT _ _) (mem_univ i)
      _ ≤ T.Phi M := single_le_sum (f := fun l => ∑ k, T.f (M k) (M k) (M l) (M l))
          (fun l _ => sum_nonneg fun k _ => hT _ _) (mem_univ i)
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
  have hne : K.Nonempty := ⟨(1 : Matrix ι ι ℝ), Matrix.det_one, le_rfl⟩
  obtain ⟨S, hS, hmin⟩ := hcomp.exists_isMinOn hne hcP.continuousOn
  refine ⟨Matrix.of S, hS.1, fun M hM => ?_⟩
  by_cases h : T.Phi M ≤ c
  · exact hmin (show M ∈ K from ⟨hM, h⟩)
  · exact hS.2.trans (not_le.mp h).le

end QT
end RealTheory

end PartB2

section PartB3

open Finset

namespace RealTheory
namespace QT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma offdiag (T : QT (ι → ℝ)) (S : Matrix ι ι ℝ) (hS : S.det = 1)
    (hmin : ∀ M : Matrix ι ι ℝ, M.det = 1 →
      ∑ l, ∑ k, T.f (S k) (S k) (S l) (S l) ≤ ∑ l, ∑ k, T.f (M k) (M k) (M l) (M l))
    {i j : ι} (hij : i ≠ j) : ∑ k, T.f (S k) (S k) (S i) (S j) = 0 := by
  have main : ∀ t : ℝ, 0 ≤ (4 * ∑ k, T.f (S k) (S k) (S i) (S j)) * t
      + (2 * ∑ k, T.f (S k) (S k) (S j) (S j) + 4 * T.f (S i) (S j) (S i) (S j)) * t ^ 2
      + (2 * T.f (S i) (S j) (S j) (S j) + 2 * T.f (S j) (S j) (S i) (S j)) * t ^ 3
      + T.f (S j) (S j) (S j) (S j) * t ^ 4 := by
    intro t
    obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℝ, M = S.updateRow i (S i + t • S j) := ⟨_, rfl⟩
    have hMi : M i = S i + t • S j := by rw [hM]; exact Matrix.updateRow_self
    have hMk : ∀ k, k ≠ i → M k = S k := fun k hk => by rw [hM]; exact Matrix.updateRow_ne hk
    have hdet : M.det = 1 := by rw [hM, Matrix.det_updateRow_add_smul_self S hij t, hS]
    have row : ∀ Y Y', ∑ k, T.f (M k) (M k) Y Y' = ∑ k, T.f (S k) (S k) Y Y'
        + 2 * t * T.f (S i) (S j) Y Y' + t ^ 2 * T.f (S j) (S j) Y Y' := by
      intro Y Y'
      have h : ∑ k, (T.f (M k) (M k) Y Y' - T.f (S k) (S k) Y Y')
          = 2 * t * T.f (S i) (S j) Y Y' + t ^ 2 * T.f (S j) (S j) Y Y' := by
        rw [sum_eq_single i]
        · rw [hMi]; simp only [T.add1, T.add2, T.smul1, T.smul2]; rw [T.s12 (S j) (S i)]; ring
        · intro k _ hk; rw [hMk k hk, sub_self]
        · intro h; exact absurd (mem_univ i) h
      rw [sum_sub_distrib] at h; linarith
    have col : ∀ X X', ∑ l, T.f X X' (M l) (M l) = ∑ l, T.f (S l) (S l) X X'
        + 2 * t * T.f X X' (S i) (S j) + t ^ 2 * T.f X X' (S j) (S j) := by
      intro X X'
      rw [sum_congr rfl fun l _ => T.swap X X' (M l) (M l), row, T.swap (S i) (S j) X X',
        T.swap (S j) (S j) X X']
    have key := hmin M hdet
    have c1 : ∑ l, ∑ k, T.f (S k) (S k) (M l) (M l) = ∑ k, ∑ l, T.f (S k) (S k) (M l) (M l) :=
      sum_comm
    have c2 : ∑ l, ∑ k, T.f (S k) (S k) (S l) (S l) = ∑ k, ∑ l, T.f (S l) (S l) (S k) (S k) := rfl
    rw [c2, sum_congr rfl fun l _ => row (M l) (M l), sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, c1, col, col, sum_congr rfl fun k _ => col (S k) (S k), sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum] at key
    linarith
  have := first_order _ _ _ _ fun s _ => main s
  linarith

lemma diag (T : QT (ι → ℝ)) (S : Matrix ι ι ℝ) (hS : S.det = 1)
    (hmin : ∀ M : Matrix ι ι ℝ, M.det = 1 →
      ∑ l, ∑ k, T.f (S k) (S k) (S l) (S l) ≤ ∑ l, ∑ k, T.f (M k) (M k) (M l) (M l))
    {i j : ι} (hij : i ≠ j) :
    ∑ k, T.f (S k) (S k) (S i) (S i) = ∑ k, T.f (S k) (S k) (S j) (S j) := by
  obtain ⟨b, hb⟩ : ∃ b : ι → ι → ℝ, ∀ k l, b k l = T.f (S k) (S k) (S l) (S l) := ⟨_, fun _ _ => rfl⟩
  have hbs : ∀ k l, b k l = b l k := fun k l => by rw [hb, hb, T.swap]
  have main : ∀ s : ℝ, -1 < s → 0 ≤ (2 * (∑ k, b k i - ∑ k, b k j)) * s
      + (4 * ∑ k, b k i - 2 * ∑ k, b k j + b i i - 2 * b i j + b j j) * s ^ 2
      + (2 * ∑ k, b k i + 2 * b i i - 2 * b i j) * s ^ 3 + b i i * s ^ 4 := by
    intro s hs
    have hs' : 0 < 1 + s := by linarith
    have ha2 : Real.sqrt (1 + s) * Real.sqrt (1 + s) = 1 + s := Real.mul_self_sqrt hs'.le
    have ha0 : Real.sqrt (1 + s) ≠ 0 := (Real.sqrt_pos.mpr hs').ne'
    generalize Real.sqrt (1 + s) = a at ha2 ha0
    obtain ⟨be, hbe⟩ : ∃ be : ℝ, be = (1 + s)⁻¹ - 1 := ⟨_, rfl⟩
    have hbe' : (1 + s) * be = -s := by rw [hbe]; field_simp; ring
    obtain ⟨d, hd⟩ : ∃ d : ι → ℝ, d = fun k => (if k = i then a else 1) * (if k = j then a⁻¹ else 1) :=
      ⟨_, rfl⟩
    have hd2 : ∀ k, d k * d k = 1 + (if k = i then s else 0) + (if k = j then be else 0) := by
      intro k
      rw [hd]
      by_cases h1 : k = i
      · have h2 : k ≠ j := fun h => hij (h1.symm.trans h)
        simp only [h1, hij, ite_true, ite_false]; linarith
      · by_cases h2 : k = j
        · simp only [h2, Ne.symm hij, ite_true, ite_false]
          have : a⁻¹ * a⁻¹ = (1 + s)⁻¹ := by rw [← ha2, mul_inv]
          linarith
        · simp [h1, h2]
    have wsum : ∀ g : ι → ℝ, ∑ k, d k * d k * g k = ∑ k, g k + s * g i + be * g j := by
      intro g
      simp only [hd2, add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        ite_true]
    have hdet : (Matrix.diagonal d * S).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, hS, hd, prod_mul_distrib]
      simp [ha0]
    have hrow : ∀ k, (Matrix.diagonal d * S) k = d k • S k := by
      intro k; ext m; simp [Matrix.diagonal_mul]
    have key := hmin _ hdet
    simp only [hrow, T.smul1, T.smul2, T.smul3, T.smul4, ← hb] at key
    have e : ∑ l, ∑ k, d k * (d k * (d l * (d l * b k l)))
        = ∑ l, d l * d l * (∑ k, b k l + s * b i l + be * b j l) := by
      refine sum_congr rfl fun l _ => ?_
      rw [← wsum fun k => b k l, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e, wsum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_congr rfl fun l _ => hbs i l, sum_congr rfl fun l _ => hbs j l, hbs j i] at key
    have k2 : 0 ≤ 2 * s * ∑ k, b k i + 2 * be * ∑ k, b k j + s ^ 2 * b i i + 2 * s * be * b i j
        + be ^ 2 * b j j := by linarith
    have k3 := mul_nonneg (sq_nonneg (1 + s)) k2
    have k4 : (1 + s) ^ 2 * (2 * s * ∑ k, b k i + 2 * be * ∑ k, b k j + s ^ 2 * b i i
        + 2 * s * be * b i j + be ^ 2 * b j j)
        = (1 + s) ^ 2 * (2 * s * ∑ k, b k i) + 2 * (1 + s) * ((1 + s) * be) * ∑ k, b k j
          + (1 + s) ^ 2 * s ^ 2 * b i i + 2 * s * (1 + s) * ((1 + s) * be) * b i j
          + ((1 + s) * be) ^ 2 * b j j := by ring
    rw [k4, hbe'] at k3
    linarith
  have := first_order _ _ _ _ main
  simp only [hb] at this
  linarith

lemma stationary (T : QT (ι → ℝ)) (hT : T.Conv) (S : Matrix ι ι ℝ) (hS : S.det = 1)
    (hmin : ∀ M : Matrix ι ι ℝ, M.det = 1 →
      ∑ l, ∑ k, T.f (S k) (S k) (S l) (S l) ≤ ∑ l, ∑ k, T.f (M k) (M k) (M l) (M l)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i j, ∑ k, T.f (S k) (S k) (S i) (S j) = if i = j then r else 0 := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i0⟩⟩
  · exact ⟨0, le_rfl, fun i => (h.false i).elim⟩
  · refine ⟨∑ k, T.f (S k) (S k) (S i0) (S i0), sum_nonneg fun k _ => hT _ _, fun i j => ?_⟩
    split_ifs with hij
    · subst hij
      by_cases h : i = i0
      · rw [h]
      · exact T.diag S hS hmin h
    · exact T.offdiag S hS hmin hij

end QT
end RealTheory

end PartB3

section PartC1

open Finset

namespace RealTheory
namespace QT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma T2_eq (T : QT (ι → ℝ)) (A B : Matrix ι ι ℝ) :
    T.T2 A B = ∑ p : ι × ι, ∑ q : ι × ι, A p.1 p.2 * B q.1 q.2 *
      T.f (Pi.single p.1 1) (Pi.single p.2 1) (Pi.single q.1 1) (Pi.single q.2 1) := by
  simp only [T2, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma T2_comm (T : QT (ι → ℝ)) (A B : Matrix ι ι ℝ) : T.T2 A B = T.T2 B A := by
  rw [T2_eq, T2_eq, sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [T.swap]; ring

lemma T2_add_left (T : QT (ι → ℝ)) (A A' B : Matrix ι ι ℝ) :
    T.T2 (A + A') B = T.T2 A B + T.T2 A' B := by
  simp only [T2_eq, Matrix.add_apply, add_mul, sum_add_distrib]

lemma T2_smul_left (T : QT (ι → ℝ)) (c : ℝ) (A B : Matrix ι ι ℝ) :
    T.T2 (c • A) B = c * T.T2 A B := by
  simp only [T2_eq, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma T2_add_right (T : QT (ι → ℝ)) (A B B' : Matrix ι ι ℝ) :
    T.T2 A (B + B') = T.T2 A B + T.T2 A B' := by
  rw [T2_comm, T2_add_left, T.T2_comm B, T.T2_comm B']

lemma T2_smul_right (T : QT (ι → ℝ)) (c : ℝ) (A B : Matrix ι ι ℝ) :
    T.T2 A (c • B) = c * T.T2 A B := by
  rw [T2_comm, T2_smul_left, T.T2_comm B]

lemma T2_transpose_left (T : QT (ι → ℝ)) (A B : Matrix ι ι ℝ) : T.T2 A.transpose B = T.T2 A B := by
  simp only [T2, Matrix.transpose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [T.s12]

lemma T2_transpose_right (T : QT (ι → ℝ)) (A B : Matrix ι ι ℝ) : T.T2 A B.transpose = T.T2 A B := by
  rw [T2_comm, T2_transpose_left, T2_comm]

def Normal (T : QT (ι → ℝ)) (r : ℝ) : Prop :=
  ∀ i j, ∑ k, T.f (Pi.single k 1) (Pi.single k 1) (Pi.single i 1) (Pi.single j 1)
    = if i = j then r else 0

lemma T2_one (T : QT (ι → ℝ)) (r : ℝ) (hU : T.Normal r) (X : Matrix ι ι ℝ) :
    T.T2 1 X = r * X.trace := by
  rw [T2_comm]
  have h : ∀ i j, ∑ k, ∑ l, (1 : Matrix ι ι ℝ) k l *
      T.f (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
      = if i = j then r else 0 := by
    intro i j
    rw [← hU i j]
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [T.swap]
  simp only [T2, h, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, Matrix.trace,
    Matrix.diag_apply, mul_sum]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq ι] in
lemma sq_trace (H : Matrix ι ι ℝ) (hH : H.IsSymm) : ∑ i, ∑ j, H i j ^ 2 = (H * H).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hH.apply i j, sq]

lemma gram_sym (T : QT (ι → ℝ)) (hT : T.Conv) (hn : Fintype.card ι ≤ 5) (r : ℝ) (hr : 0 ≤ r)
    (hU : T.Normal r) (H : Matrix ι ι ℝ) (hH : H.IsSymm) :
    r / 295 * ∑ i, ∑ j, H i j ^ 2
      ≤ T.T2 H H + 147 / 590 * r * (∑ i, ∑ j, H i j ^ 2 - H.trace ^ 2) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [T2, Matrix.trace]
  · obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
    have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    have hN5 : N ≤ 5 := by rw [hN]; exact_mod_cast hn
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = H.trace / N := ⟨_, rfl⟩
    have hsN : H.trace = N * s := by rw [hs]; field_simp
    obtain ⟨Z, hZ⟩ : ∃ Z : Matrix ι ι ℝ, Z = H - s • (1 : Matrix ι ι ℝ) := ⟨_, rfl⟩
    have hHZ : H = Z + s • (1 : Matrix ι ι ℝ) := by rw [hZ]; abel
    have hZs : Z.IsSymm := by
      rw [hZ]; unfold Matrix.IsSymm
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hH]
    have htr1 : (1 : Matrix ι ι ℝ).trace = N := by rw [Matrix.trace_one, hN]
    have htZ : Z.trace = 0 := by
      rw [hZ, Matrix.trace_sub, Matrix.trace_smul, htr1, hsN, smul_eq_mul]; ring
    have hc := T.core hT hn Z hZs
    rw [T.T2_one r hU] at hc
    have e1 : T.T2 H H = T.T2 Z Z + s ^ 2 * (r * N) := by
      rw [hHZ]
      simp only [T2_add_left, T2_add_right, T2_smul_left, T2_smul_right]
      rw [T.T2_comm Z 1, T.T2_one r hU, T.T2_one r hU, htZ, htr1]; ring
    have e2 : ∑ i, ∑ j, H i j ^ 2 = (Z * Z).trace + s ^ 2 * N := by
      rw [sq_trace H hH, hHZ]
      simp only [add_mul, mul_add, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, one_mul, mul_one, htZ, htr1, smul_eq_mul]
      ring
    rw [e1, e2, hsN]
    have h5 := mul_nonneg (mul_nonneg (sq_nonneg s) hr) (mul_nonneg hN0.le (sub_nonneg.mpr hN5))
    linarith

lemma gram_all (T : QT (ι → ℝ)) (hT : T.Conv) (hn : Fintype.card ι ≤ 5) (r : ℝ) (hr : 0 ≤ r)
    (hU : T.Normal r) (A : Matrix ι ι ℝ) :
    r / 295 * ∑ i, ∑ j, A i j ^ 2
      ≤ T.T2 A A + 147 / 590 * r * (∑ i, ∑ j, A i j ^ 2 - A.trace ^ 2) := by
  obtain ⟨H, hH⟩ : ∃ H : Matrix ι ι ℝ, H = (1 / 2 : ℝ) • (A + A.transpose) := ⟨_, rfl⟩
  have hHs : H.IsSymm := by
    rw [hH]; unfold Matrix.IsSymm
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have g := T.gram_sym hT hn r hr hU H hHs
  have e1 : T.T2 H H = T.T2 A A := by
    rw [hH]
    simp only [T2_smul_left, T2_smul_right, T2_add_left, T2_add_right, T2_transpose_left,
      T2_transpose_right]
    ring
  have e2 : H.trace = A.trace := by
    rw [hH, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]; ring
  have e3 : ∑ i, ∑ j, H i j ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
    have hsw : ∑ i, ∑ j, A j i ^ 2 = ∑ i, ∑ j, A i j ^ 2 := sum_comm
    have : 2 * ∑ i, ∑ j, H i j ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 + ∑ i, ∑ j, A j i ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [hH]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      nlinarith [sq_nonneg (A i j - A j i)]
    linarith
  rw [e1, e2] at g
  have h6 := mul_nonneg hr (sub_nonneg.mpr e3)
  linarith

omit [DecidableEq ι] in
lemma rank_one (x y : ι → ℝ) : ∑ i, ∑ j, x i * x j * (y i * y j) = (∑ i, x i * y i) ^ 2 := by
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma psd_sq (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (h0 : ∀ v : ι → ℝ, 0 ≤ ∑ p, ∑ q, M p q * (v p * v q)) :
    ∃ B : ι → ι → ℝ, ∀ v : ι → ℝ, ∑ p, ∑ q, M p q * (v p * v q) = ∑ a, (∑ p, B a p * v p) ^ 2 := by
  obtain ⟨l, w, h1, h2, h3⟩ := spec M hM
  have e : ∀ v : ι → ℝ, ∑ p, ∑ q, M p q * (v p * v q) = ∑ a, l a * (∑ p, w a p * v p) ^ 2 := by
    intro v
    rw [lin_decomp M (fun p q => v p * v q) l w h1]
    exact sum_congr rfl fun a _ => by rw [rank_one]
  have hl : ∀ a, 0 ≤ l a := by
    intro a
    have := h0 (w a)
    rw [e] at this
    simpa [h3] using this
  refine ⟨fun a p => Real.sqrt (l a) * w a p, fun v => ?_⟩
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  rw [show ∑ p, Real.sqrt (l a) * w a p * v p = Real.sqrt (l a) * ∑ p, w a p * v p by
    rw [mul_sum]; exact sum_congr rfl fun p _ => by ring, mul_pow, Real.sq_sqrt (hl a)]

lemma quad_bound (T : QT (ι → ℝ)) (hT : T.Conv) (r : ℝ) (hU : T.Normal r)
    (Q : Matrix ι ι ℝ) (hQ : Q.IsSymm)
    (hle : ∀ x : ι → ℝ, (∑ i, ∑ j, Q i j * (x i * x j)) ^ 2 ≤ T.f x x x x) (A : Matrix ι ι ℝ) :
    (Q * A * Q * A.transpose).trace ≤ r * ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨l, z, h1, h2, h3⟩ := spec Q hQ
  have hone : ∀ i j, (1 : Matrix ι ι ℝ) i j = ∑ a, (1:ℝ) * (z a i * z a j) := by
    intro i j; rw [Matrix.one_apply, ← h2]; simp
  have hF : ∀ a, T.f (z a) (z a) (z a) (z a) ≤ r := by
    intro a
    have k1 := T.T2_decomp 1 (Matrix.of fun i j => z a i * z a j) (fun _ => 1)
      (fun c => if c = a then 1 else 0) z hone (fun i j => by simp)
    rw [T.T2_one r hU] at k1
    have k2 : (Matrix.of fun i j => z a i * z a j).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      rw [h3]; simp
    rw [k2] at k1
    simp only [one_mul, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_one] at k1
    rw [k1]
    exact single_le_sum (f := fun c => T.f (z c) (z c) (z a) (z a)) (fun c _ => hT _ _) (mem_univ a)
  have hl : ∀ a, l a ^ 2 ≤ r := by
    intro a
    have k := hle (z a)
    rw [lin_decomp Q (fun i j => z a i * z a j) l z h1] at k
    simp only [rank_one, h3] at k
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at k
    exact k.trans (hF a)
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix ι ι ℝ, Z = Matrix.of z := ⟨_, rfl⟩
  have hZZ : Z.transpose * Z = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, ← h2, hZ]; rfl
  have hQZ : Q = Z.transpose * Matrix.diagonal l * Z := by
    ext i j
    rw [Matrix.mul_apply, h1, hZ]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [Matrix.transpose_apply, Matrix.of_apply]; ring
  obtain ⟨m, hm⟩ : ∃ m : Matrix ι ι ℝ, m = Z * A * Z.transpose := ⟨_, rfl⟩
  have hmt : m.transpose = Z * A.transpose * Z.transpose := by
    rw [hm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
  have t1 : (Q * A * Q * A.transpose).trace
      = (Matrix.diagonal l * m * (Matrix.diagonal l * m.transpose)).trace := by
    rw [hmt, hm, hQZ]
    calc _ = (Z.transpose * (Matrix.diagonal l * Z * A * Z.transpose * Matrix.diagonal l * Z
          * A.transpose)).trace := by simp only [mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
  have t2 : ∑ i, ∑ j, A i j ^ 2 = ∑ i, ∑ j, m i j ^ 2 := by
    have g : ∀ X : Matrix ι ι ℝ, ∑ i, ∑ j, X i j ^ 2 = (X * X.transpose).trace := by
      intro X
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [g, g, hmt, hm]
    calc (A * A.transpose).trace = (Z.transpose * (Z * (A * A.transpose))).trace := by
          rw [← mul_assoc, hZZ, one_mul]
      _ = (Z * (A * A.transpose) * Z.transpose).trace := by rw [Matrix.trace_mul_comm]
      _ = (Z * A * (Z.transpose * Z) * A.transpose * Z.transpose).trace := by
          rw [hZZ]; simp only [mul_assoc, one_mul]
      _ = _ := by simp only [mul_assoc]
  rw [t1, t2, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.transpose_apply]
  have k1 := hl a
  have k2 := hl c
  have k3 : l a * l c ≤ r := by nlinarith [sq_nonneg (l a - l c)]
  have k4 := mul_le_mul_of_nonneg_right k3 (sq_nonneg (m a c))
  linarith

end QT
end RealTheory

end PartC1

section PartD1

open Finset

namespace RealTheory

def IsSOS {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → ℝ) : Prop :=
  ∃ (m : ℕ) (q : Fin m → V →ₗ[ℝ] V →ₗ[ℝ] ℝ), ∀ x, F x = ∑ a, (q a x x) ^ 2

lemma IsSOS.pull {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {F : V → ℝ} (h : IsSOS F) (L : V' →ₗ[ℝ] V) : IsSOS fun x => F (L x) := by
  obtain ⟨m, q, hq⟩ := h
  exact ⟨m, fun a => (q a).compl₁₂ L L, fun x => by simp [hq]⟩

namespace QT
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma kill (T : QT V) (hT : T.Conv) (u : V) (hu : T.f u u u u = 0) : ∀ x y z, T.f u x y z = 0 := by
  have s1 : ∀ x, T.f x x u u = 0 := by
    intro x
    have h : ∀ t : ℝ, 0 ≤ t → 0 ≤ T.f x x x x + t * (-2 * T.f x x u u) := by
      intro t ht
      have h := hT (x + Real.sqrt t • u) (x - Real.sqrt t • u)
      rw [T.pair_id] at h
      simp only [T.smul1, T.smul2, T.smul3, T.smul4, hu, mul_zero, add_zero] at h
      have h2 := Real.mul_self_sqrt ht
      generalize Real.sqrt t = r at h h2
      subst h2; linarith
    have := slope_nonneg _ _ h
    linarith [hT x u]
  have s2 : ∀ x y, T.f u u x y = 0 := by
    intro x y
    have h := s1 (x + y)
    simp only [T.add1, T.add2] at h
    rw [s1 x, s1 y, T.s12 y x] at h
    rw [T.swap]; linarith
  have s3 : ∀ x y, T.f u x y y = 0 := by
    intro x y
    have h : ∀ t : ℝ, 0 ≤ T.f x x y y + t * (2 * T.f u x y y) := by
      intro t
      have h := hT (x + t • u) y
      simp only [T.add1, T.add2, T.smul1, T.smul2] at h
      rw [s2 y y, T.s12 x u] at h
      linarith
    have := slope_zero _ _ h
    linarith
  intro x y z
  have h := s3 x (y + z)
  simp only [T.add3, T.add4] at h
  rw [s3 x y, s3 x z, T.s34 u x z y] at h
  linarith

lemma shift (T : QT V) (hT : T.Conv) (u : V) (hu : T.f u u u u = 0) (x : V) (t : ℝ) :
    T.f (x + t • u) (x + t • u) (x + t • u) (x + t • u) = T.f x x x x := by
  have h1 := T.kill hT u hu
  have h2 : ∀ x y z, T.f x u y z = 0 := fun x y z => by rw [T.s12]; exact h1 _ _ _
  have h3 : ∀ x y z, T.f x y u z = 0 := fun x y z => by rw [T.s23]; exact h2 _ _ _
  have h4 : ∀ x y z, T.f x y z u = 0 := fun x y z => by rw [T.s34]; exact h3 _ _ _
  simp only [T.add1, T.add2, T.add3, T.add4, T.smul1, T.smul2, T.smul3, T.smul4, h1, h2, h3, h4,
    mul_zero, add_zero]

lemma kill_q (T : QT V) (hT : T.Conv) (u : V) (hu : T.f u u u u = 0) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hq : ∀ x y, q x y = q y x) (hle : ∀ x, (q x x) ^ 2 ≤ T.f x x x x) (x : V) : q x u = 0 := by
  have h0 : q u u = 0 := by
    have := hle u; rw [hu] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  have ex : ∀ t : ℝ, q (x + t • u) (x + t • u) = q x x + t * (2 * q x u) := by
    intro t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0]
    rw [hq u x]; ring
  have h : ∀ t : ℝ, 0 ≤ t → 0 ≤ (T.f x x x x - (q x x) ^ 2) + t * (-(2 * q x u) ^ 2) := by
    intro t ht
    have a1 := hle (x + Real.sqrt t • u)
    have a2 := hle (x + (-Real.sqrt t) • u)
    rw [T.shift hT u hu, ex] at a1 a2
    have h2 := Real.mul_self_sqrt ht
    generalize Real.sqrt t = r at a1 a2 h2
    subst h2; nlinarith
  have := slope_nonneg _ _ h
  have h3 : (2 * q x u) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
  linarith

end QT

theorem all_of_pd
    (pd : ∀ (n : ℕ), n ≤ 5 → ∀ T : QT (Fin n → ℝ), T.Conv → (∀ x, x ≠ 0 → 0 < T.f x x x x) →
      ∀ q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x y, q x y = q y x) →
      (∀ x, (q x x) ^ 2 ≤ T.f x x x x) →
      IsSOS fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2) :
    ∀ (n : ℕ), n ≤ 5 → ∀ T : QT (Fin n → ℝ), T.Conv →
      ∀ q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x y, q x y = q y x) →
      (∀ x, (q x x) ^ 2 ≤ T.f x x x x) →
      IsSOS fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro _ T _ q _ _
    refine ⟨0, fun a => a.elim0, fun x => ?_⟩
    have : x = 0 := Subsingleton.elim _ _
    subst this
    have h0 : q 0 0 = 0 := by rw [map_zero]
    simp only [T.zero1, h0, univ_eq_empty, sum_empty]
    norm_num
  | succ m ih =>
    intro hn T hT q hq hle
    by_cases hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x
    · exact pd _ hn T hT hpd q hq hle
    · push Not at hpd
      obtain ⟨u, hu0, hu1⟩ := hpd
      have hu : T.f u u u u = 0 := le_antisymm hu1 (hT u u)
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      let J : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun y => k.insertNth 0 y
          map_add' := fun y y' => by
            ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp
          map_smul' := fun c y => by
            ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp }
      let P : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun x j => x (k.succAbove j) - x k / u k * u (k.succAbove j)
          map_add' := fun y y' => by ext i; simp; ring
          map_smul' := fun c y => by ext i; simp; ring }
      have hJP : ∀ x, J (P x) = x + (-(x k / u k)) • u := by
        intro x
        ext i
        refine Fin.succAboveCases k ?_ (fun i => ?_) i
        · simp [J, hk]
        · simp [J, P]; ring
      have h := ih (by omega) (T.comp J) (fun x y => hT _ _) (q.compl₁₂ J J)
        (fun x y => hq (J x) (J y)) (fun x => hle (J x))
      have h2 := h.pull P
      have e : (fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2) = fun x =>
          (T.comp J).f (P x) (P x) (P x) (P x)
            - 1 / 295 * ((q.compl₁₂ J J) (P x) (P x)) ^ 2 := by
        funext x
        have a1 : (T.comp J).f (P x) (P x) (P x) (P x) = T.f x x x x := by
          show T.f (J (P x)) (J (P x)) (J (P x)) (J (P x)) = _
          rw [hJP, T.shift hT u hu]
        have a2 : (q.compl₁₂ J J) (P x) (P x) = q x x := by
          rw [LinearMap.compl₁₂_apply, hJP]
          have kq := T.kill_q hT u hu q hq hle
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, kq,
            hq u x, mul_zero, add_zero]
        rw [a1, a2]
      rw [e]; exact h2

end RealTheory

end PartD1

section PartC2

open Finset

namespace RealTheory

lemma IsSOS.of_fintype {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] {F : V → ℝ}
    (q : κ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ∀ x, F x = ∑ a, (q a x x) ^ 2) : IsSOS F :=
  ⟨Fintype.card κ, fun a => q ((Fintype.equivFin κ).symm a), fun x => by
    rw [h]; exact (Equiv.sum_comp (Fintype.equivFin κ).symm (fun a => (q a x x) ^ 2)).symm⟩

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lin_eval (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : φ x = ∑ j, x j * φ (Pi.single j 1) := by
  conv_lhs => rw [← QT.vec_sum x]
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

lemma bil_eval (q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    q x x = ∑ i, ∑ j, q (Pi.single i 1) (Pi.single j 1) * (x i * x j) := by
  have h : q x x = q.flip x x := rfl
  rw [h, lin_eval (q.flip x) x]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.flip_apply, lin_eval (q (Pi.single i 1)) x, mul_sum]
  exact sum_congr rfl fun j _ => by ring

namespace QT

omit [DecidableEq ι] in
lemma trace_pairs (Q : Matrix ι ι ℝ) (hQ : Q.IsSymm) (v : ι × ι → ℝ) :
    (Q * (Matrix.of fun i j => v (i, j)) * Q * (Matrix.of fun i j => v (i, j)).transpose).trace
      = ∑ p : ι × ι, ∑ q : ι × ι, Q p.1 q.1 * Q p.2 q.2 * (v p * v q) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hQ.apply j l]; ring

theorem pd_normal (T : QT (ι → ℝ)) (hT : T.Conv) (hn : Fintype.card ι ≤ 5) (r : ℝ) (hr : 0 ≤ r)
    (hU : T.Normal r) (q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (hq : ∀ x y, q x y = q y x)
    (hle : ∀ x, (q x x) ^ 2 ≤ T.f x x x x) :
    IsSOS fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix ι ι ℝ, ∀ i j, Q i j = q (Pi.single i 1) (Pi.single j 1) :=
    ⟨Matrix.of fun i j => q (Pi.single i 1) (Pi.single j 1), fun _ _ => rfl⟩
  have hQs : Q.IsSymm := by
    ext i j; rw [Matrix.transpose_apply, hQ, hQ, hq]
  have hqx : ∀ x, q x x = ∑ i, ∑ j, Q i j * (x i * x j) := by
    intro x; rw [bil_eval]; simp only [hQ]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (ι × ι) (ι × ι) ℝ, ∀ p s, M p s =
      T.f (Pi.single p.1 1) (Pi.single p.2 1) (Pi.single s.1 1) (Pi.single s.2 1)
      + 147 / 590 * r * ((if p = s then 1 else 0)
        - (if p.1 = p.2 then 1 else 0) * (if s.1 = s.2 then 1 else 0))
      - 1 / 295 * (Q p.1 s.1 * Q p.2 s.2) := ⟨Matrix.of fun p s => _, fun _ _ => rfl⟩
  have hMs : M.IsSymm := by
    ext p s
    rw [Matrix.transpose_apply, hM, hM, T.swap, hQs.apply p.1 s.1, hQs.apply p.2 s.2]
    simp only [eq_comm (a := s) (b := p)]
    ring
  have hMv : ∀ v : ι × ι → ℝ, ∑ p, ∑ s, M p s * (v p * v s)
      = T.T2 (Matrix.of fun i j => v (i, j)) (Matrix.of fun i j => v (i, j))
        + 147 / 590 * r * (∑ i, ∑ j, (Matrix.of fun i j => v (i, j)) i j ^ 2
          - (Matrix.of fun i j => v (i, j)).trace ^ 2)
        - 1 / 295 * (Q * (Matrix.of fun i j => v (i, j)) * Q
          * (Matrix.of fun i j => v (i, j)).transpose).trace := by
    intro v
    have P2 : ∑ i, ∑ j, (Matrix.of fun i j => v (i, j)) i j ^ 2
        = ∑ p : ι × ι, ∑ s : ι × ι, (if p = s then 1 else 0) * (v p * v s) := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sq _
    have P3 : (Matrix.of fun i j => v (i, j)).trace ^ 2
        = ∑ p : ι × ι, ∑ s : ι × ι,
          (if p.1 = p.2 then 1 else 0) * (if s.1 = s.2 then 1 else 0) * (v p * v s) := by
      have h : (Matrix.of fun i j => v (i, j)).trace
          = ∑ p : ι × ι, (if p.1 = p.2 then 1 else 0) * v p := by
        rw [Fintype.sum_prod_type]
        simp [Matrix.trace]
      rw [h, sq, sum_mul_sum]
      exact sum_congr rfl fun p _ => sum_congr rfl fun s _ => by ring
    rw [T2_eq, P2, P3, trace_pairs Q hQs, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [hM]
    simp only [Matrix.of_apply]
    ring
  have hM0 : ∀ v : ι × ι → ℝ, 0 ≤ ∑ p, ∑ s, M p s * (v p * v s) := by
    intro v
    rw [hMv]
    have g1 := T.gram_all hT hn r hr hU (Matrix.of fun i j => v (i, j))
    have g2 := T.quad_bound hT r hU Q hQs (fun x => by rw [← hqx]; exact hle x)
      (Matrix.of fun i j => v (i, j))
    linarith
  obtain ⟨B, hB⟩ := psd_sq M hMs hM0
  refine IsSOS.of_fintype (κ := ι × ι)
    (fun a => Matrix.toBilin' (Matrix.of fun i j => B a (i, j))) fun x => ?_
  have hx := hMv fun p => x p.1 * x p.2
  have tp := trace_pairs Q hQs fun p => x p.1 * x p.2
  rw [hB] at hx
  dsimp only at hx tp
  rw [tp] at hx
  have e1 : T.T2 (Matrix.of fun i j => x i * x j) (Matrix.of fun i j => x i * x j) = T.f x x x x := by
    rw [T.T2_decomp (κ := Unit) _ _ (fun _ => 1) (fun _ => 1) (fun _ => x) (by simp) (by simp)]
    simp
  have e2 : ∑ i, ∑ j, (Matrix.of fun i j => x i * x j) i j ^ 2
      = (Matrix.of fun i j => x i * x j).trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [← rank_one]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e3 : ∑ p : ι × ι, ∑ s : ι × ι, Q p.1 s.1 * Q p.2 s.2 * (x p.1 * x p.2 * (x s.1 * x s.2))
      = (q x x) ^ 2 := by
    rw [hqx, sq, sum_mul_sum]
    simp only [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  rw [e1, e2, e3, sub_self, mul_zero, add_zero] at hx
  rw [← hx]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.toBilin'_apply, Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring

theorem pd (T : QT (ι → ℝ)) (hT : T.Conv) (hn : Fintype.card ι ≤ 5)
    (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) (q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ)
    (hq : ∀ x y, q x y = q y x) (hle : ∀ x, (q x x) ^ 2 ≤ T.f x x x x) :
    IsSOS fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2 := by
  obtain ⟨S, hS, hmin⟩ := T.exists_min hT hpd
  obtain ⟨r, hr, hU⟩ := T.stationary hT S hS fun M hM => hmin M hM
  have hL : ∀ k, Matrix.vecMulLinear S (Pi.single k 1) = S k := by
    intro k; ext m; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hinv : ∀ x, Matrix.vecMulLinear S (Matrix.vecMulLinear S⁻¹ x) = x := by
    intro x
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul S (by rw [hS]; exact isUnit_one), Matrix.vecMul_one]
  have h := (T.comp (Matrix.vecMulLinear S)).pd_normal (fun x y => hT _ _) hn r hr
    (fun i j => by
      show ∑ k, T.f (Matrix.vecMulLinear S (Pi.single k 1)) (Matrix.vecMulLinear S (Pi.single k 1))
        (Matrix.vecMulLinear S (Pi.single i 1)) (Matrix.vecMulLinear S (Pi.single j 1)) = _
      simp only [hL]; exact hU i j)
    (q.compl₁₂ (Matrix.vecMulLinear S) (Matrix.vecMulLinear S)) (fun x y => hq _ _)
    (fun x => hle _)
  have h2 := h.pull (Matrix.vecMulLinear S⁻¹)
  have e : (fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2) = fun x =>
      (T.comp (Matrix.vecMulLinear S)).f (Matrix.vecMulLinear S⁻¹ x) (Matrix.vecMulLinear S⁻¹ x)
        (Matrix.vecMulLinear S⁻¹ x) (Matrix.vecMulLinear S⁻¹ x)
      - 1 / 295 * ((q.compl₁₂ (Matrix.vecMulLinear S) (Matrix.vecMulLinear S))
        (Matrix.vecMulLinear S⁻¹ x) (Matrix.vecMulLinear S⁻¹ x)) ^ 2 := by
    funext x
    show _ = T.f (Matrix.vecMulLinear S (Matrix.vecMulLinear S⁻¹ x)) _ _ _
      - 1 / 295 * (q (Matrix.vecMulLinear S (Matrix.vecMulLinear S⁻¹ x))
        (Matrix.vecMulLinear S (Matrix.vecMulLinear S⁻¹ x))) ^ 2
    rw [hinv]
  rw [e]; exact h2

end QT
end

end RealTheory

end PartC2

section PartE1

open Finset MvPolynomial

namespace RealTheory

variable {n : ℕ}

noncomputable def ofCoeff (c : Fin n → Fin n → Fin n → Fin n → ℝ) (h1 : ∀ i j k l, c i j k l = c j i k l)
    (h2 : ∀ i j k l, c i j k l = c i k j l) (h3 : ∀ i j k l, c i j k l = c i j l k) :
    QT (Fin n → ℝ) where
  f x y z w := ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * x i * y j * z k * w l
  add1 := by
    intro x x' y z w
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by simp only [Pi.add_apply]; ring
  smul1 := by
    intro a x y z w
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  s12 := by
    intro x y z w
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by rw [h1]; ring
  s23 := by
    intro x y z w
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by rw [h2]; ring
  s34 := by
    intro x y z w
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [h3]; ring

lemma euler_eval (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.IsHomogeneous d) (x : Fin n → ℝ) :
    (d : ℝ) * eval x p = ∑ i, x i * eval x (pderiv i p) := by
  have h := congrArg (eval x) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  exact h.symm

lemma hom_zero_eval (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 0) (x : Fin n → ℝ) :
    eval x p = constantCoeff p := by
  have h := (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp hp.totalDegree_le)
  rw [h]; simp [constantCoeff_eq]

noncomputable def tens (p : MvPolynomial (Fin n) ℝ) : QT (Fin n → ℝ) :=
  ofCoeff (fun i j k l => constantCoeff (pderiv l (pderiv k (pderiv j (pderiv i p)))) / 24)
    (fun i j k l => by rw [pderiv_comm j i])
    (fun i j k l => by rw [pderiv_comm k j])
    (fun i j k l => by rw [pderiv_comm l k])

lemma tens_eval (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 4) (x : Fin n → ℝ) :
    (tens p).f x x x x = eval x p := by
  have e1 := euler_eval p 4 hp x
  have e2 := fun i => euler_eval (pderiv i p) 3 (hp.pderiv) x
  have e3 := fun i j => euler_eval (pderiv j (pderiv i p)) 2 (hp.pderiv.pderiv) x
  have e4 := fun i j k => euler_eval (pderiv k (pderiv j (pderiv i p))) 1 (hp.pderiv.pderiv.pderiv) x
  have e5 := fun i j k l => hom_zero_eval (pderiv l (pderiv k (pderiv j (pderiv i p))))
    (hp.pderiv.pderiv.pderiv.pderiv) x
  have f4 : ∀ i j k, eval x (pderiv k (pderiv j (pderiv i p)))
      = ∑ l, x l * constantCoeff (pderiv l (pderiv k (pderiv j (pderiv i p)))) := by
    intro i j k; have := e4 i j k; simp only [e5] at this; rw [← this]; norm_num
  have f3 : ∀ i j, eval x (pderiv j (pderiv i p)) = ∑ k, x k * ∑ l, x l * (constantCoeff
      (pderiv l (pderiv k (pderiv j (pderiv i p)))) / 2) := by
    intro i j; have := e3 i j; simp only [f4] at this
    have h2 : eval x (pderiv j (pderiv i p)) = (∑ k, x k * ∑ l, x l * (constantCoeff
      (pderiv l (pderiv k (pderiv j (pderiv i p)))))) / 2 := by rw [← this]; norm_num
    rw [h2]; simp only [sum_div, mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have f2 : ∀ i, eval x (pderiv i p) = ∑ j, x j * ∑ k, x k * ∑ l, x l * (constantCoeff
      (pderiv l (pderiv k (pderiv j (pderiv i p)))) / 6) := by
    intro i; have := e2 i; simp only [f3] at this
    have h2 : eval x (pderiv i p) = (∑ j, x j * ∑ k, x k * ∑ l, x l * (constantCoeff
      (pderiv l (pderiv k (pderiv j (pderiv i p)))) / 2)) / 3 := by rw [← this]; norm_num
    rw [h2]; simp only [sum_div, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h2 : eval x p = (∑ i, x i * ∑ j, x j * ∑ k, x k * ∑ l, x l * (constantCoeff
      (pderiv l (pderiv k (pderiv j (pderiv i p)))) / 6)) / 4 := by
    simp only [f2] at e1; rw [← e1]; norm_num
  rw [h2]
  simp only [tens, ofCoeff, sum_div, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by ring

lemma quad_eval (q : MvPolynomial (Fin n) ℝ) (hq : q.IsHomogeneous 2) :
    ∃ b : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x y, b x y = b y x) ∧
      ∀ x, b x x = eval x q := by
  refine ⟨Matrix.toBilin' (Matrix.of fun i j => constantCoeff (pderiv j (pderiv i q)) / 2),
    fun x y => ?_, fun x => ?_⟩
  · rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    rw [pderiv_comm i j]; ring
  · rw [Matrix.toBilin'_apply]
    have e1 := euler_eval q 2 hq x
    have e2 := fun i => euler_eval (pderiv i q) 1 (hq.pderiv) x
    have e3 := fun i j => hom_zero_eval (pderiv j (pderiv i q)) (hq.pderiv.pderiv) x
    have f2 : ∀ i, eval x (pderiv i q) = ∑ j, x j * constantCoeff (pderiv j (pderiv i q)) := by
      intro i; have := e2 i; simp only [e3] at this; rw [← this]; norm_num
    have h2 : eval x q = (∑ i, x i * ∑ j, x j * constantCoeff (pderiv j (pderiv i q))) / 2 := by
      simp only [f2] at e1; rw [← e1]; norm_num
    rw [h2]; simp only [sum_div, mul_sum, Matrix.of_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma conv_of_convexOn {V : Type*} [AddCommGroup V] [Module ℝ V] (T : QT V)
    (h : ConvexOn ℝ Set.univ fun x => T.f x x x x) : T.Conv := by
  intro x y
  have h1 : ∀ t : ℝ, 0 ≤ t ^ 2 * (6 * T.f x x y y + t ^ 2 * T.f y y y y) := by
    intro t
    have h2 := h.2 (Set.mem_univ (x + t • y)) (Set.mem_univ (x - t • y))
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • (x + t • y) + (1 / 2 : ℝ) • (x - t • y) = x := by module
    simp only [e] at h2
    have e2 := T.two x (t • y) x (t • y)
    simp only [smul_eq_mul] at h2
    simp only [T.smul1, T.smul2, T.smul3, T.smul4] at e2
    rw [T.swap y y x x, T.s23 x y x y] at e2
    nlinarith
  by_contra hneg
  push Not at hneg
  have hK : 0 < |T.f y y y y| + 1 := by positivity
  have hτ : 0 < -T.f x x y y / (|T.f y y y y| + 1) := div_pos (by linarith) hK
  have h3 := h1 (Real.sqrt (-T.f x x y y / (|T.f y y y y| + 1)))
  rw [Real.sq_sqrt hτ.le] at h3
  have h4 : 0 ≤ 6 * T.f x x y y + -T.f x x y y / (|T.f y y y y| + 1) * T.f y y y y :=
    nonneg_of_mul_nonneg_right h3 hτ
  have h5 : -T.f x x y y / (|T.f y y y y| + 1) * T.f y y y y ≤ -T.f x x y y := by
    calc _ ≤ -T.f x x y y / (|T.f y y y y| + 1) * (|T.f y y y y| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (T.f y y y y)]) hτ.le
      _ = _ := by field_simp
  linarith

end RealTheory

end PartE1

section PartF1

open Finset MvPolynomial

namespace RealTheory

theorem tensor_sos (n : ℕ) (hn : n ≤ 5) (T : QT (Fin n → ℝ)) (hT : T.Conv)
    (q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (hq : ∀ x y, q x y = q y x)
    (hle : ∀ x, (q x x) ^ 2 ≤ T.f x x x x) :
    IsSOS fun x => T.f x x x x - 1 / 295 * (q x x) ^ 2 :=
  all_of_pd (fun n hn T hT hpd q hq hle => T.pd hT (by simpa using hn) hpd q hq hle) n hn T hT q hq hle

lemma sos_poly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (h : IsSOS fun x : Fin n → ℝ => eval x P) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ P = ∑ a, s a ^ 2 := by
  obtain ⟨m, q, hq⟩ := h
  refine ⟨m, fun a => ∑ i, ∑ j, C (q a (Pi.single i 1) (Pi.single j 1)) * (X i * X j),
    fun a => ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (isHomogeneous_C (Fin n) (q a (Pi.single i 1) (Pi.single j 1))).mul
      ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j))
    simpa using this
  · refine MvPolynomial.funext fun x => ?_
    rw [show eval x P = _ from hq x, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_pow, bil_eval]
    simp only [map_sum, map_mul, eval_C, eval_X]

theorem convex_quartic_sub_sq_sos {n : ℕ} (hn : n ≤ 5) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin n → ℝ => eval x p)
    (q : MvPolynomial (Fin n) ℝ) (hq : q.IsHomogeneous 2)
    (hle : ∀ x : Fin n → ℝ, (eval x q) ^ 2 ≤ eval x p) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ p - C (1 / 295) * q ^ 2 = ∑ a, s a ^ 2 := by
  obtain ⟨b, hb1, hb2⟩ := quad_eval q hq
  have hT : (tens p).Conv := conv_of_convexOn _ (by simpa only [tens_eval p hp] using hc)
  have h := tensor_sos n hn (tens p) hT b hb1 (fun x => by rw [hb2, tens_eval p hp]; exact hle x)
  apply sos_poly
  have e : (fun x : Fin n → ℝ => eval x (p - C (1 / 295) * q ^ 2))
      = fun x => (tens p).f x x x x - 1 / 295 * (b x x) ^ 2 := by
    funext x; rw [hb2, tens_eval p hp]; simp only [map_sub, map_mul, map_pow, eval_C]
  rw [e]; exact h

theorem convex_quartic_sos {n : ℕ} (hn : n ≤ 5) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin n → ℝ => eval x p) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2 := by
  have h0 : ∀ x : Fin n → ℝ, 0 ≤ eval x p := by
    intro x
    rw [← tens_eval p hp]
    exact conv_of_convexOn (tens p) (by simpa only [tens_eval p hp] using hc) x x
  have h := convex_quartic_sub_sq_sos hn p hp hc 0 (isHomogeneous_zero _ _ _)
    (fun x => by simpa using h0 x)
  simpa using h

theorem convex_quartic_isSumSq {n : ℕ} (hn : n ≤ 5) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin n → ℝ => eval x p) :
    IsSumSq p := by
  obtain ⟨m, s, -, rfl⟩ := convex_quartic_sos hn p hp hc
  exact IsSumSq.sum fun a _ => by rw [sq]; exact IsSumSq.mul_self _

theorem core_fin5 (c : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (h1 : ∀ i j k l, c i j k l = c j i k l)
    (h2 : ∀ i j k l, c i j k l = c i k j l) (h3 : ∀ i j k l, c i j k l = c i j l k)
    (hconv : ∀ x y : Fin 5 → ℝ, 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * x i * x j * y k * y l)
    (A : Matrix (Fin 5) (Fin 5) ℝ) (hA : A.IsSymm) :
    0 ≤ 118 * ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * A i j * A k l
      + 29 * ∑ i, ∑ k, ∑ l, c i i k l * (A * A) k l := by
  have h := (ofCoeff c h1 h2 h3).core hconv (by simp) A hA
  have e : ∀ i j k l, (ofCoeff c h1 h2 h3).f (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      (Pi.single l 1) = c i j k l := by
    intro i j k l
    simp only [ofCoeff, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true]
  simp only [QT.T2, e, mul_sum, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, sum_ite_irrel,
    sum_const_zero, mem_univ, ite_true] at h
  simp only [mul_sum]
  convert h using 2
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

end RealTheory

end PartF1

section PartG1

open Finset MvPolynomial

namespace RealTheory

theorem hypotheses_inhabited : ∃ p : MvPolynomial (Fin 5) ℝ, p ≠ 0 ∧ p.IsHomogeneous 4 ∧
    ConvexOn ℝ Set.univ fun x : Fin 5 → ℝ => eval x p := by
  refine ⟨X 0 ^ 4, pow_ne_zero _ (X_ne_zero _), by simpa using (isHomogeneous_X ℝ (0 : Fin 5)).pow 4, ?_⟩
  have h : ConvexOn ℝ Set.univ fun t : ℝ => t ^ 4 := Even.convexOn_pow (by decide)
  have h2 := h.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0)
  simpa [Function.comp_def] using h2

noncomputable def six : QT (Fin 6 → ℝ) where
  f x y z w :=
    ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2)
      + (x 0 * z 0 + x 1 * z 1 + x 2 * z 2) * (y 0 * w 0 + y 1 * w 1 + y 2 * w 2)
      + (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2)) / 3
    + ((x 3 * y 3 + x 4 * y 4 + x 5 * y 5) * (z 3 * w 3 + z 4 * w 4 + z 5 * w 5)
      + (x 3 * z 3 + x 4 * z 4 + x 5 * z 5) * (y 3 * w 3 + y 4 * w 4 + y 5 * w 5)
      + (x 3 * w 3 + x 4 * w 4 + x 5 * w 5) * (y 3 * z 3 + y 4 * z 4 + y 5 * z 5)) / 3
    + ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (z 3 * w 3 + z 4 * w 4 + z 5 * w 5)
      + (z 0 * w 0 + z 1 * w 1 + z 2 * w 2) * (x 3 * y 3 + x 4 * y 4 + x 5 * y 5)
      + (x 0 * z 0 + x 1 * z 1 + x 2 * z 2) * (y 3 * w 3 + y 4 * w 4 + y 5 * w 5)
      + (y 0 * w 0 + y 1 * w 1 + y 2 * w 2) * (x 3 * z 3 + x 4 * z 4 + x 5 * z 5)
      + (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) * (y 3 * z 3 + y 4 * z 4 + y 5 * z 5)
      + (y 0 * z 0 + y 1 * z 1 + y 2 * z 2) * (x 3 * w 3 + x 4 * w 4 + x 5 * w 5))
  add1 := by intros; simp only [Pi.add_apply]; ring
  smul1 := by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring
  s12 := by intros; ring
  s23 := by intros; ring
  s34 := by intros; ring

lemma cs3 (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a * a + b * b + c * c) * (x * x + y * y + z * z) := by
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

lemma six_conv : six.Conv := by
  intro x y
  have h1 := cs3 (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
  have h2 := cs3 (x 3) (x 4) (x 5) (y 3) (y 4) (y 5)
  have n1 : 0 ≤ x 0 * x 0 + x 1 * x 1 + x 2 * x 2 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have n2 : 0 ≤ x 3 * x 3 + x 4 * x 4 + x 5 * x 5 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have n3 : 0 ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have n4 : 0 ≤ y 3 * y 3 + y 4 * y 4 + y 5 * y 5 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  simp only [six]
  generalize x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = a at *
  generalize x 3 * x 3 + x 4 * x 4 + x 5 * x 5 = b at *
  generalize y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = c at *
  generalize y 3 * y 3 + y 4 * y 4 + y 5 * y 5 = d at *
  generalize x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = g at *
  generalize x 3 * y 3 + x 4 * y 4 + x 5 * y 5 = h at *
  have k1 : (2 * (g * h)) ^ 2 ≤ (a * d + c * b) ^ 2 := by
    have : g ^ 2 * h ^ 2 ≤ (a * c) * (b * d) :=
      mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg n1 n3)
    nlinarith [sq_nonneg (a * d - c * b)]
  have k2 := abs_le_of_sq_le_sq' k1 (add_nonneg (mul_nonneg n1 n4) (mul_nonneg n3 n2))
  nlinarith [k2.1, sq_nonneg (g + h)]

theorem core_fails_six : ∃ (T : QT (Fin 6 → ℝ)) (A : Matrix (Fin 6) (Fin 6) ℝ), T.Conv ∧ A.IsSymm ∧
    118 * T.T2 A A + 29 * T.T2 1 (A * A) = -132 := by
  refine ⟨six, Matrix.diagonal ![1, 1, 1, -1, -1, -1], six_conv, Matrix.isSymm_diagonal _, ?_⟩
  have hd : ∀ d : Fin 6 → ℝ, ∀ i j, Matrix.diagonal d i j
      = ∑ a, d a * ((Pi.single a 1 : Fin 6 → ℝ) i * (Pi.single a 1 : Fin 6 → ℝ) j) := by
    intro d i j
    by_cases h : i = j
    · subst h; simp [Pi.single_apply]
    · rw [Matrix.diagonal_apply_ne _ h]
      refine (sum_eq_zero fun a _ => ?_).symm
      by_cases h1 : i = a
      · have : j ≠ a := fun h2 => h (h1.trans h2.symm)
        simp [Pi.single_apply, this]
      · simp [Pi.single_apply, h1]
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
    six.T2_decomp _ _ _ _ _ (hd _) (hd _), six.T2_decomp _ _ _ _ _ (hd _) (hd _)]
  simp [Fin.sum_univ_succ, six, Pi.single_apply]
  norm_num

end RealTheory

end PartG1

#print axioms RealTheory.QT.core
#print axioms RealTheory.QT.exists_min
#print axioms RealTheory.QT.stationary
#print axioms RealTheory.QT.gram_all
#print axioms RealTheory.QT.pd
#print axioms RealTheory.all_of_pd
#print axioms RealTheory.tensor_sos
#print axioms RealTheory.convex_quartic_sub_sq_sos
#print axioms RealTheory.convex_quartic_sos
#print axioms RealTheory.convex_quartic_isSumSq
#print axioms RealTheory.core_fin5
#print axioms RealTheory.hypotheses_inhabited
#print axioms RealTheory.core_fails_six
