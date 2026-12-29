import RealForms
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

section PartD1

open Finset
namespace SplitTheory

noncomputable def nq {m : ℕ} (z : Fin m → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

noncomputable def TT (T : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) : ℝ :=
  (∑ a, ∑ b, ∑ j, ∑ k, T a b j k * (x a * star (x b) * (star (y j) * y k))).re

noncomputable def QQ (Q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) : ℝ :=
  (∑ a, ∑ b, ∑ j, ∑ k, Q a b j k * (x a * x b * (star (y j) * star (y k)))).re

noncomputable def FF (T Q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ) (z : (Fin 2 → ℂ) × (Fin 3 → ℂ)) : ℝ :=
  nq z.1 ^ 2 + nq z.2 ^ 2 + TT T z.1 z.2 + QQ Q z.1 z.2

lemma nq_smul {m : ℕ} (c : ℂ) (z : Fin m → ℂ) : nq (c • z) = Complex.normSq c * nq z := by
  simp only [nq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_sum]

lemma nq_nonneg {m : ℕ} (z : Fin m → ℂ) : 0 ≤ nq z := sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma TT_smul (T : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ) (c d : ℂ) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) :
    TT T (c • x) (d • y) = Complex.normSq c * Complex.normSq d * TT T x y := by
  unfold TT
  have : ∑ a, ∑ b, ∑ j, ∑ k, T a b j k * ((c • x) a * star ((c • x) b) * (star ((d • y) j) * (d • y) k))
      = ((Complex.normSq c * Complex.normSq d : ℝ) : ℂ) * ∑ a, ∑ b, ∑ j, ∑ k, T a b j k * (x a * star (x b) * (star (y j) * y k)) := by
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    push_cast
    rw [← Complex.mul_conj c, ← Complex.mul_conj d]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def]; ring
  rw [this, Complex.re_ofReal_mul]

lemma QQ_smul (Q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ) (c d : ℂ) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) (e : ℝ)
    (h : (c * star d) ^ 2 = e) : QQ Q (c • x) (d • y) = e * QQ Q x y := by
  unfold QQ
  have : ∑ a, ∑ b, ∑ j, ∑ k, Q a b j k * ((c • x) a * (c • x) b * (star ((d • y) j) * star ((d • y) k)))
      = (e : ℂ) * ∑ a, ∑ b, ∑ j, ∑ k, Q a b j k * (x a * x b * (star (y j) * star (y k))) := by
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [← h]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
  rw [this, Complex.re_ofReal_mul]

lemma coeff_nonneg (B C : ℝ) (h : ∀ t : ℝ, 0 ≤ B * t ^ 2 + C * t ^ 4) : 0 ≤ B := by
  by_contra hB; push Not at hB
  have hK : 0 < |C| + 1 := by positivity
  have hy : 0 < -B / (2 * (|C| + 1)) := div_pos (by linarith) (by linarith)
  have k := h (Real.sqrt (-B / (2 * (|C| + 1))))
  have s := Real.sq_sqrt hy.le
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s] at k
  have k2 : 0 ≤ -B / (2 * (|C| + 1)) * (B + C * (-B / (2 * (|C| + 1)))) := by linarith [k, sq (-B / (2 * (|C| + 1)))]
  have k3 := nonneg_of_mul_nonneg_right k2 hy
  have k4 : C * (-B / (2 * (|C| + 1))) ≤ -B / 2 := by
    calc C * (-B / (2 * (|C| + 1))) ≤ (|C| + 1) * (-B / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hy.le
      _ = -B / 2 := by field_simp
  linarith

section convex
variable {T Q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ}

lemma line (h : ConvexOn ℝ Set.univ (FF T Q)) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) (p q a b : ℂ) (t : ℝ) :
    2 * FF T Q (p • x, q • y) ≤ FF T Q ((p + t * a) • x, (q + t * b) • y) + FF T Q ((p - t * a) • x, (q - t * b) • y) := by
  have k := h.2 (Set.mem_univ ((p + t * a) • x, (q + t * b) • y)) (Set.mem_univ ((p - t * a) • x, (q - t * b) • y))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • ((p + t * a) • x, (q + t * b) • y) + (1 / 2 : ℝ) • ((p - t * a) • x, (q - t * b) • y) = (p • x, q • y) := by
    ext i
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
  rw [e, smul_eq_mul, smul_eq_mul] at k; linarith

lemma T_nonneg (h : ConvexOn ℝ Set.univ (FF T Q)) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) : 0 ≤ TT T x y := by
  have g : ∀ c : ℂ, ∀ e : ℝ, Complex.normSq c = 1 → c ^ 2 = e → 0 ≤ TT T x y + e * QQ Q x y := by
    intro c e hc he
    refine coeff_nonneg _ (nq x ^ 2) fun t => ?_
    have k := line h x y 0 1 c 0 t
    have v : ∀ s : ℝ, FF T Q (((s:ℂ) * c) • x, (1:ℂ) • y) = s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * (TT T x y + e * QQ Q x y) := by
      intro s
      unfold FF
      rw [nq_smul, nq_smul, TT_smul, QQ_smul Q _ _ x y (s ^ 2 * e) (by rw [star_one, mul_one, mul_pow, he]; push_cast; ring),
        Complex.normSq_mul, hc, Complex.normSq_ofReal, Complex.normSq_one]; ring
    have v0 := v 0; have v1 := v t; have v2 := v (-t)
    simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_neg] at v0 v2
    simp only [mul_zero, add_zero, sub_zero, zero_add, zero_sub] at k
    rw [v0, v1, show -((t:ℂ) * c) = -(t:ℂ) * c by ring, v2] at k
    nlinarith
  have g1 := g 1 1 (by simp) (by simp)
  have g2 := g Complex.I (-1) (by simp) (by simp)
  linarith

lemma T_le (h : ConvexOn ℝ Set.univ (FF T Q)) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) : TT T x y ≤ 6 * (nq x * nq y) := by
  
  have g : ∀ s : ℝ, 0 ≤ 6 * (s ^ 4 * nq x ^ 2 + nq y ^ 2) - 2 * (s ^ 2 * TT T x y) := by
    intro s
    have g0 : ∀ c : ℂ, ∀ e : ℝ, Complex.normSq c = 1 → c ^ 2 = e →
        0 ≤ 6 * (s ^ 4 * nq x ^ 2 + nq y ^ 2) - 2 * (s ^ 2 * (TT T x y + e * QQ Q x y)) := by
      intro c e hc he
      have k0 : 0 ≤ 2 * (6 * (s ^ 4 * nq x ^ 2 + nq y ^ 2) - 2 * (s ^ 2 * (TT T x y + e * QQ Q x y))) := by
        refine coeff_nonneg _ (2 * (s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * (TT T x y + e * QQ Q x y))) fun t => ?_
        have k := line h x y (s * c) 1 (s * c) (-1) t
        have v : ∀ u w : ℝ, FF T Q (((u:ℂ) * (s * c)) • x, ((w:ℝ):ℂ) • y)
            = u ^ 4 * (s ^ 4 * nq x ^ 2) + w ^ 4 * nq y ^ 2 + (u * w) ^ 2 * (s ^ 2 * (TT T x y + e * QQ Q x y)) := by
          intro u w
          unfold FF
          rw [nq_smul, nq_smul, TT_smul, QQ_smul Q _ _ x y ((u * w) ^ 2 * s ^ 2 * e) (by
              rw [Complex.star_def, Complex.conj_ofReal, mul_pow, mul_pow, mul_pow, he]; push_cast; ring),
            Complex.normSq_mul, Complex.normSq_mul, hc, Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_ofReal]; ring
        have v0 := v 1 1; have v1 := v (1 + t) (1 - t); have v2 := v (1 - t) (1 + t)
        push_cast at v0 v1 v2
        rw [one_mul] at v0
        rw [v0, show (s:ℂ) * c + t * (s * c) = (1 + t) * (s * c) by ring, show (1:ℂ) + t * -1 = 1 - t by ring, v1,
          show (s:ℂ) * c - t * (s * c) = (1 - t) * (s * c) by ring, show (1:ℂ) - t * -1 = 1 + t by ring, v2] at k
        nlinarith
      linarith
    have g1 := g0 1 1 (by simp) (by simp)
    have g2 := g0 Complex.I (-1) (by simp) (by simp)
    linarith
  have hx := nq_nonneg x; have hy := nq_nonneg y
  rcases hx.eq_or_lt with h0 | h0
  · have hz : x = 0 := by
      funext i
      have := (sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)).mp h0.symm i (mem_univ i)
      exact Complex.normSq_eq_zero.mp this
    subst hz; simp [TT, nq]
  · have k := g (Real.sqrt (nq y / nq x))
    have s := Real.sq_sqrt (div_nonneg hy hx)
    have s4 : Real.sqrt (nq y / nq x) ^ 4 = (nq y / nq x) ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s]
    rw [s4, s] at k
    have e : 6 * ((nq y / nq x) ^ 2 * nq x ^ 2 + nq y ^ 2) - 2 * (nq y / nq x * TT T x y)
        = 2 * (nq y / nq x) * (6 * (nq x * nq y) - TT T x y) := by field_simp; ring
    rw [e] at k
    rcases hy.eq_or_lt with h1 | h1
    · have hz : y = 0 := by
        funext i
        have := (sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (y i)).mp h1.symm i (mem_univ i)
        exact Complex.normSq_eq_zero.mp this
      subst hz; simp [TT, nq]
    · have := nonneg_of_mul_nonneg_right k (by positivity); linarith

lemma third (h : ConvexOn ℝ Set.univ (FF T Q)) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) :
    0 ≤ 2 * (nq x * nq y) + TT T x y + 3 * QQ Q x y := by
  
  have g : ∀ s : ℝ, 0 ≤ s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * (TT T x y + 3 * QQ Q x y) := by
    intro s
    have k0 : 0 ≤ 4 * (s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * (TT T x y + 3 * QQ Q x y)) := by
      refine coeff_nonneg _ (2 * (s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * (TT T x y - QQ Q x y))) fun t => ?_
      have k := line h x y (s * Complex.I) 1 (s * Complex.I * Complex.I) (-Complex.I) t
      have v0 : FF T Q (((s:ℂ) * Complex.I) • x, (1:ℂ) • y) = s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * (TT T x y - QQ Q x y) := by
        unfold FF
        rw [nq_smul, nq_smul, TT_smul, QQ_smul Q _ _ x y (-s ^ 2) (by rw [star_one, mul_one, mul_pow, Complex.I_sq]; push_cast; ring),
          Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, Complex.normSq_one]; ring
      have v : ∀ u : ℝ, FF T Q (((s:ℂ) * Complex.I + u * (s * Complex.I * Complex.I)) • x, ((1:ℂ) + u * -Complex.I) • y)
          + FF T Q (((s:ℂ) * Complex.I - u * (s * Complex.I * Complex.I)) • x, ((1:ℂ) - u * -Complex.I) • y)
          = 2 * ((1 + u ^ 2) ^ 2 * (s ^ 4 * nq x ^ 2 + nq y ^ 2 + s ^ 2 * TT T x y) - (1 - 6 * u ^ 2 + u ^ 4) * (s ^ 2 * QQ Q x y)) := by
        intro u
        unfold FF
        have n1 : Complex.normSq ((s:ℂ) * Complex.I + u * (s * Complex.I * Complex.I)) = s ^ 2 * (1 + u ^ 2) := by
          rw [show (s:ℂ) * Complex.I + u * (s * Complex.I * Complex.I) = ⟨-(u * s), s⟩ by apply Complex.ext <;> simp, Complex.normSq_mk]; ring
        have n2 : Complex.normSq ((s:ℂ) * Complex.I - u * (s * Complex.I * Complex.I)) = s ^ 2 * (1 + u ^ 2) := by
          rw [show (s:ℂ) * Complex.I - u * (s * Complex.I * Complex.I) = ⟨u * s, s⟩ by apply Complex.ext <;> simp, Complex.normSq_mk]; ring
        have n3 : Complex.normSq ((1:ℂ) + u * -Complex.I) = 1 + u ^ 2 := by
          rw [show (1:ℂ) + u * -Complex.I = ⟨1, -u⟩ by apply Complex.ext <;> simp, Complex.normSq_mk]; ring
        have n4 : Complex.normSq ((1:ℂ) - u * -Complex.I) = 1 + u ^ 2 := by
          rw [show (1:ℂ) - u * -Complex.I = ⟨1, u⟩ by apply Complex.ext <;> simp, Complex.normSq_mk]; ring
        have q : QQ Q (((s:ℂ) * Complex.I + u * (s * Complex.I * Complex.I)) • x) (((1:ℂ) + u * -Complex.I) • y)
            + QQ Q (((s:ℂ) * Complex.I - u * (s * Complex.I * Complex.I)) • x) (((1:ℂ) - u * -Complex.I) • y)
            = -2 * ((1 - 6 * u ^ 2 + u ^ 4) * (s ^ 2 * QQ Q x y)) := by
          have e1 : ∀ c d : ℂ, QQ Q (c • x) (d • y) = ((c * star d) ^ 2 * ∑ a, ∑ b, ∑ j, ∑ k, Q a b j k * (x a * x b * (star (y j) * star (y k)))).re := by
            intro c d; unfold QQ; congr 1; simp only [mul_sum]
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
          rw [e1, e1, ← Complex.add_re, ← add_mul]
          have e2 : (((s:ℂ) * Complex.I + u * (s * Complex.I * Complex.I)) * star ((1:ℂ) + u * -Complex.I)) ^ 2
              + (((s:ℂ) * Complex.I - u * (s * Complex.I * Complex.I)) * star ((1:ℂ) - u * -Complex.I)) ^ 2
              = ((-2 * ((1 - 6 * u ^ 2 + u ^ 4) * s ^ 2) : ℝ) : ℂ) := by
            apply Complex.ext
            · rw [Complex.ofReal_re]; simp [pow_two]; ring
            · rw [Complex.ofReal_im]; simp [pow_two]; ring
          rw [e2, Complex.re_ofReal_mul]; unfold QQ; ring
        rw [nq_smul, nq_smul, nq_smul, nq_smul, TT_smul, TT_smul, n1, n2, n3, n4]; linear_combination q
      rw [v0, v t] at k; nlinarith
    linarith
  have hx := nq_nonneg x; have hy := nq_nonneg y
  rcases hx.eq_or_lt with h0 | h0
  · have hz : x = 0 := by
      funext i
      have := (sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)).mp h0.symm i (mem_univ i)
      exact Complex.normSq_eq_zero.mp this
    subst hz; simp [TT, QQ, nq]
  · rcases hy.eq_or_lt with h1 | h1
    · have hz : y = 0 := by
        funext i
        have := (sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (y i)).mp h1.symm i (mem_univ i)
        exact Complex.normSq_eq_zero.mp this
      subst hz; simp [TT, QQ, nq]
    · have k := g (Real.sqrt (nq y / nq x))
      have s := Real.sq_sqrt (div_nonneg hy hx)
      have s4 : Real.sqrt (nq y / nq x) ^ 4 = (nq y / nq x) ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s]
      rw [s4, s] at k
      have e : (nq y / nq x) ^ 2 * nq x ^ 2 + nq y ^ 2 + nq y / nq x * (TT T x y + 3 * QQ Q x y)
          = nq y / nq x * (2 * (nq x * nq y) + TT T x y + 3 * QQ Q x y) := by field_simp; ring
      rw [e] at k; exact nonneg_of_mul_nonneg_right k (by positivity)
end convex
end SplitTheory

end PartD1

section PartD2

open Finset RealTheory
namespace SplitTheory

lemma psd_forms {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ v, 0 ≤ B v v) : ∃ (n : ℕ) (l : Fin n → V →ₗ[ℝ] ℝ), ∀ v, B v v = ∑ a, l a v ^ 2 := by
  let b := Module.finBasis ℝ V
  have e : ∀ v, B v v = ∑ p, ∑ q, B (b p) (b q) * (b.repr v p * b.repr v q) := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ,
      ∀ p q, M p q = (B (b p) (b q) + B (b q) (b p)) / 2 := ⟨Matrix.of fun p q => _, fun _ _ => rfl⟩
  have e2 : ∀ x : Fin (Module.finrank ℝ V) → ℝ, ∑ p, ∑ q, M p q * (x p * x q) = ∑ p, ∑ q, B (b p) (b q) * (x p * x q) := by
    intro x
    have s : ∑ p, ∑ q, B (b q) (b p) * (x p * x q) = ∑ p, ∑ q, B (b p) (b q) * (x p * x q) := by
      rw [sum_comm]; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    have : ∑ p, ∑ q, M p q * (x p * x q) = 1 / 2 * ∑ p, ∑ q, B (b p) (b q) * (x p * x q)
        + 1 / 2 * ∑ p, ∑ q, B (b q) (b p) * (x p * x q) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hM]; ring
    rw [this, s]; ring
  obtain ⟨C, hC⟩ := QT.psd_sq M (by ext p q; rw [Matrix.transpose_apply, hM, hM]; ring) fun x => by
    have k := h (b.equivFun.symm x)
    rw [e] at k
    rw [e2]
    have : ∀ p, b.repr (b.equivFun.symm x) p = x p := fun p => by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simpa only [this] using k
  refine ⟨_, fun a => ∑ p, C a p • (LinearMap.proj p ∘ₗ b.equivFun.toLinearMap), fun v => ?_⟩
  rw [e, ← e2, hC]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
    Module.Basis.equivFun_apply, smul_eq_mul]

abbrev Co := Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ

def un : Co := fun a b j k => if a = b ∧ j = k then 1 else 0

def perp (T : Co) : Co := fun a b j k => (if a = b then T 0 0 j k + T 1 1 j k else 0) - T a b j k

lemma TT_add (S T : Co) (x y) : TT (S + T) x y = TT S x y + TT T x y := by
  unfold TT; rw [← Complex.add_re]; congr 1
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
    simp only [Pi.add_apply]; ring

lemma TT_real (c : ℝ) (T : Co) (x y) : TT ((c : ℂ) • T) x y = c * TT T x y := by
  unfold TT; rw [← Complex.re_ofReal_mul]; congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma TT_un (x y) : TT un x y = nq x * nq y := by
  unfold TT nq un
  simp [Fin.sum_univ_succ, Complex.normSq_apply]; ring

lemma TT_perp (T : Co) (x y) : TT (perp T) x y = TT T ![-star (x 1), star (x 0)] y := by
  unfold TT
  congr 1
  simp only [Fin.sum_univ_two, perp]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp; ring

def at5 : Fin 5 → ℂ := ![0, 1, -1, Complex.I, -Complex.I]

def om5 : Fin 5 → ℂ := ![4, 1, 1, 1, 1]

lemma wick1 (a b : Fin 2) (A B : Fin 2 → ℂ) : ∑ p : Fin 5, ∑ q : Fin 5, om5 p * om5 q *
    (![at5 p, at5 q] a * star (![at5 p, at5 q] b) * ((∑ c, A c * star (![at5 p, at5 q] c)) * ∑ d, star (B d) * ![at5 p, at5 q] d))
    = 16 * ((if a = b then ∑ c, A c * star (B c) else 0) + A a * star (B b)) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ, at5, om5] <;> ring_nf <;> simp only [hI] <;> ring

lemma wick2 (a b : Fin 2) (A B : Fin 2 → ℂ) : ∑ p : Fin 5, ∑ q : Fin 5, om5 p * om5 q *
    (![at5 p, at5 q] a * ![at5 p, at5 q] b * ((∑ c, A c * star (![at5 p, at5 q] c)) * ∑ d, B d * star (![at5 p, at5 q] d)))
    = 16 * (A a * B b + A b * B a) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ, at5, om5] <;> ring_nf <;> simp only [hI] <;> ring
end SplitTheory

end PartD2

section PartD3

open Finset RealTheory
namespace SplitTheory

lemma IsSOS.add' {V : Type*} [AddCommGroup V] [Module ℝ V] {F G : V → ℝ} (hF : IsSOS F) (hG : IsSOS G) :
    IsSOS fun x => F x + G x := by
  obtain ⟨m, p, hp⟩ := hF; obtain ⟨n, q, hq⟩ := hG
  exact IsSOS.of_fintype (κ := Fin m ⊕ Fin n) (Sum.elim p q) fun x => by rw [Fintype.sum_sum_type, hp, hq]; rfl

lemma IsSOS.scale {V : Type*} [AddCommGroup V] [Module ℝ V] {F : V → ℝ} (hF : IsSOS F) (c : ℝ) (hc : 0 ≤ c) :
    IsSOS fun x => c * F x := by
  obtain ⟨m, p, hp⟩ := hF
  refine ⟨m, fun a => Real.sqrt c • p a, fun x => ?_⟩
  show c * F x = _
  rw [hp, mul_sum]
  exact sum_congr rfl fun a _ => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc]

noncomputable def MB (T Q : Co) : (Fin 2 → Fin 3 → ℂ) →ₗ[ℝ] (Fin 2 → Fin 3 → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun V V' => (∑ a, ∑ b, ∑ j, ∑ k, (T a b j k * ((if a = b then ∑ c, V c j * star (V' c k) else 0)
      + V a j * star (V' b k)) + 3 * (Q a b j k * (V a j * V' b k + V b j * V' a k)))).re)
    (fun V V1 V' => by
      rw [← Complex.add_re]; congr 1; simp only [← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, add_mul, sum_add_distrib]; split_ifs <;> ring)
    (fun c V V' => by
      rw [smul_eq_mul, ← Complex.re_ofReal_mul]; congr 1; simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, ← mul_sum]; split_ifs <;> ring)
    (fun V V' V1 => by
      rw [← Complex.add_re]; congr 1; simp only [← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, star_add, mul_add, sum_add_distrib]; split_ifs <;> ring)
    (fun c V V' => by
      rw [smul_eq_mul, ← Complex.re_ofReal_mul]; congr 1; simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      have e : ∀ w : ℂ, star ((c : ℂ) * w) = (c : ℂ) * star w := fun w => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have e2 : ∑ i, V i j * ((c : ℂ) * star (V' i k)) = (c : ℂ) * ∑ i, V i j * star (V' i k) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      simp only [Pi.smul_apply, Complex.real_smul, e, e2]; split_ifs <;> ring)

lemma MB_apply (T Q : Co) (V V') : MB T Q V V' = (∑ a, ∑ b, ∑ j, ∑ k, (T a b j k * ((if a = b then ∑ c, V c j * star (V' c k) else 0)
      + V a j * star (V' b k)) + 3 * (Q a b j k * (V a j * V' b k + V b j * V' a k)))).re := rfl

lemma MB_nonneg (T Q : Co) (h : ∀ x y, 0 ≤ TT T x y + 3 * QQ Q x y) (V : Fin 2 → Fin 3 → ℂ) : 0 ≤ MB T Q V V := by
  obtain ⟨gv, hgv⟩ : ∃ gv : Fin 5 → Fin 5 → Fin 2 → ℂ, ∀ p q, gv p q = ![at5 p, at5 q] := ⟨_, fun _ _ => rfl⟩
  obtain ⟨yv, hyv⟩ : ∃ yv : Fin 5 → Fin 5 → Fin 3 → ℂ, ∀ p q k, yv p q k = ∑ d, star (V d k) * gv p q d := ⟨_, fun _ _ _ => rfl⟩
  have ys : ∀ p q j, star (yv p q j) = ∑ c, V c j * star (gv p q c) := by
    intro p q j; rw [hyv, star_sum]; exact sum_congr rfl fun c _ => by rw [star_mul', star_star]
  obtain ⟨om, hom, hom0⟩ : ∃ om : Fin 5 → ℝ, (∀ p, om5 p = om p) ∧ ∀ p, 0 ≤ om p :=
    ⟨![4, 1, 1, 1, 1], fun p => by fin_cases p <;> simp [om5], fun p => by fin_cases p <;> simp⟩
  have sw : ∀ f : Fin 5 → Fin 5 → Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ,
      ∑ p, ∑ q, ∑ a, ∑ b, ∑ j, ∑ k, f p q a b j k = ∑ a, ∑ b, ∑ j, ∑ k, ∑ p, ∑ q, f p q a b j k := by
    intro f
    calc _ = ∑ x : Fin 5 × Fin 5, ∑ y : Fin 2 × Fin 2 × Fin 3 × Fin 3, f x.1 x.2 y.1 y.2.1 y.2.2.1 y.2.2.2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ y : Fin 2 × Fin 2 × Fin 3 × Fin 3, ∑ x : Fin 5 × Fin 5, f x.1 x.2 y.1 y.2.1 y.2.2.1 y.2.2.2 := sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  have key : ∑ p, ∑ q, om5 p * om5 q * (∑ a, ∑ b, ∑ j, ∑ k, (T a b j k * (gv p q a * star (gv p q b) * (star (yv p q j) * yv p q k))
        + 3 * (Q a b j k * (gv p q a * gv p q b * (star (yv p q j) * star (yv p q k))))))
      = 16 * ∑ a, ∑ b, ∑ j, ∑ k, (T a b j k * ((if a = b then ∑ c, V c j * star (V c k) else 0)
        + V a j * star (V b k)) + 3 * (Q a b j k * (V a j * V b k + V b j * V a k))) := by
    simp only [mul_sum]
    rw [sw]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have w1 := wick1 a b (fun c => V c j) (fun c => V c k)
    have w2 := wick2 a b (fun c => V c j) (fun c => V c k)
    simp only [← hgv] at w1 w2
    have e : ∀ p q, om5 p * om5 q * (T a b j k * (gv p q a * star (gv p q b) * (star (yv p q j) * yv p q k))
        + 3 * (Q a b j k * (gv p q a * gv p q b * (star (yv p q j) * star (yv p q k)))))
        = T a b j k * (om5 p * om5 q * (gv p q a * star (gv p q b) * ((∑ c, V c j * star (gv p q c)) * ∑ d, star (V d k) * gv p q d)))
          + 3 * Q a b j k * (om5 p * om5 q * (gv p q a * gv p q b * ((∑ c, V c j * star (gv p q c)) * ∑ d, V d k * star (gv p q d)))) := by
      intro p q; rw [ys, ys, hyv]; ring
    simp only [e, sum_add_distrib, ← mul_sum]
    rw [w1, w2]; ring
  have k2 := congrArg Complex.re key
  rw [show (16:ℂ) = ((16:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul, ← MB_apply] at k2
  have k3 : 0 ≤ 16 * MB T Q V V := by
    rw [← k2, Complex.re_sum]
    refine sum_nonneg fun p _ => ?_
    rw [Complex.re_sum]
    refine sum_nonneg fun q _ => ?_
    rw [hom, hom, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    refine mul_nonneg (mul_nonneg (hom0 p) (hom0 q)) ?_
    refine (h (gv p q) (yv p q)).trans_eq ?_
    unfold TT QQ
    rw [← Complex.re_ofReal_mul, ← Complex.add_re]; congr 1
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by push_cast; ring
  linarith

lemma MB_prod (T Q : Co) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) :
    MB T Q (fun a j => x a * star (y j)) (fun a j => x a * star (y j)) = 2 * TT T x y + TT (perp T) x y + 6 * QQ Q x y := by
  rw [MB_apply]; unfold TT QQ
  rw [← Complex.re_ofReal_mul 2, ← Complex.re_ofReal_mul 6, ← Complex.add_re, ← Complex.add_re]; congr 1
  simp only [Fin.sum_univ_two, perp, mul_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp [star_mul']; ring

def Decomposable23 : Prop := ∀ T : Co, (∀ x y, 0 ≤ TT T x y) → IsSOS fun z : (Fin 2 → ℂ) × (Fin 3 → ℂ) => TT T z.1 z.2

noncomputable def df : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) →ₗ[ℝ] ((Fin 2 → ℂ) × (Fin 3 → ℂ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z w => (∑ a, (z.1 a * star (w.1 a)).re) - ∑ j, (z.2 j * star (w.2 j)).re)
    (fun z z' w => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, sum_add_distrib]; ring)
    (fun c z w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, smul_eq_mul, mul_sub, mul_sum])
    (fun z w w' => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, star_add, mul_add, Complex.add_re, sum_add_distrib]; ring)
    (fun c z w => by
      have e : ∀ u v : ℂ, (u * star ((c:ℂ) * v)).re = c * (u * star v).re := fun u v => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.re_ofReal_mul]; congr 1; ring
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, e, smul_eq_mul, mul_sub, mul_sum])

lemma df_self (z : (Fin 2 → ℂ) × (Fin 3 → ℂ)) : df z z = nq z.1 - nq z.2 := by
  show (∑ a, (z.1 a * star (z.1 a)).re) - ∑ j, (z.2 j * star (z.2 j)).re = _
  have : ∀ w : ℂ, (w * star w).re = Complex.normSq w := fun w => by simp [Complex.normSq_apply]
  simp only [this]; rfl

theorem two_three_sos (D : Decomposable23) (T Q : Co) (h : ConvexOn ℝ Set.univ (FF T Q)) : IsSOS (FF T Q) := by
  have h3 : ∀ x y, 0 ≤ TT (T + ((2:ℝ):ℂ) • un) x y + 3 * QQ Q x y := fun x y => by
    rw [TT_add, TT_real, TT_un]; linarith [third h x y]
  obtain ⟨n, l, hl⟩ := psd_forms (MB (T + ((2:ℝ):ℂ) • un) Q) (MB_nonneg _ _ h3)
  have sA : IsSOS fun z : (Fin 2 → ℂ) × (Fin 3 → ℂ) => MB (T + ((2:ℝ):ℂ) • un) Q (fun a j => z.1 a * star (z.2 j)) (fun a j => z.1 a * star (z.2 j)) := by
    refine ⟨n, fun a => LinearMap.mk₂ ℝ (fun z w => l a fun i j => z.1 i * star (w.2 j)) ?_ ?_ ?_ ?_, fun z => hl _⟩
    · intro z z' w; rw [← map_add]; congr 1; funext i j; simp [add_mul]
    · intro c z w; rw [← map_smul]; congr 1; funext i j; simp [mul_assoc]
    · intro z w w'; rw [← map_add]; congr 1; funext i j; simp [mul_add]
    · intro c z w; rw [← map_smul]; congr 1; funext i j; simp; ring
  have sT := D T (T_nonneg h)
  have sP := D (((6:ℝ):ℂ) • un + ((-1:ℝ):ℂ) • perp T) fun x y => by
    rw [TT_add, TT_real, TT_real, TT_un, TT_perp]
    have k := T_le h ![-star (x 1), star (x 0)] y
    have e : nq ![-star (x 1), star (x 0)] = nq x := by
      simp [nq, Fin.sum_univ_two, Complex.normSq_neg, add_comm]
    rw [e] at k; linarith
  have sD : IsSOS fun z : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (nq z.1 - nq z.2) ^ 2 :=
    ⟨1, fun _ => df, fun z => by rw [Fin.sum_univ_one, df_self]⟩
  have tot := IsSOS.scale (IsSOS.add' (IsSOS.add' sA sP) (IsSOS.add' (IsSOS.scale sT 4 (by norm_num)) (IsSOS.scale sD 6 (by norm_num))))
    (1 / 6) (by norm_num)
  refine (congrArg IsSOS (funext fun z => ?_)).mp tot
  have pu : perp un = un := by
    funext a b j k; fin_cases a <;> fin_cases b <;> simp [perp, un]
  have pa : perp (T + ((2:ℝ):ℂ) • un) = perp T + ((2:ℝ):ℂ) • perp un := by
    funext a b j k; simp only [perp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  rw [MB_prod, pa, pu]
  simp only [TT_add, TT_real, TT_un]
  unfold FF; ring
end SplitTheory

end PartD3

section PartC1

open Finset RealTheory
namespace SkewPfaffian

def pf {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (I : Fin n × Fin n × Fin n × Fin n) : ℝ :=
  X I.1 I.2.1 * X I.2.2.1 I.2.2.2 - X I.1 I.2.2.1 * X I.2.1 I.2.2.2 + X I.1 I.2.2.2 * X I.2.1 I.2.2.1

def quads (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  univ.filter fun I => I.1 < I.2.1 ∧ I.2.1 < I.2.2.1 ∧ I.2.2.1 < I.2.2.2

noncomputable def F {n : ℕ} (a : ℝ) (b : Fin n × Fin n × Fin n × Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  a / 2 * ((X.transpose * X) * (X.transpose * X)).trace + ∑ I ∈ quads n, b I * pf X I ^ 2

def Skew (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {X | X.transpose = -X}

noncomputable def two {n : ℕ} (I : Fin n × Fin n × Fin n × Fin n) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  p • (Matrix.single I.1 I.2.1 1 - Matrix.single I.2.1 I.1 1) + q • (Matrix.single I.2.2.1 I.2.2.2 1 - Matrix.single I.2.2.2 I.2.2.1 1)

lemma two_skew {n : ℕ} (I : Fin n × Fin n × Fin n × Fin n) (p q : ℝ) : two I p q ∈ Skew n := by
  show (two I p q).transpose = -two I p q
  simp only [two, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single]
  module

lemma two_trace {n : ℕ} (I : Fin n × Fin n × Fin n × Fin n) (hI : I ∈ quads n) (p q : ℝ) :
    (((two I p q).transpose * two I p q) * ((two I p q).transpose * two I p q)).trace = 2 * (p ^ 4 + q ^ 4) := by
  obtain ⟨i, j, k, l⟩ := I
  simp only [quads, mem_filter, mem_univ, true_and] at hI
  obtain ⟨h1, h2, h3⟩ := hI
  have ij : i ≠ j := h1.ne
  have ik : i ≠ k := (h1.trans h2).ne
  have il : i ≠ l := (h1.trans (h2.trans h3)).ne
  have jk : j ≠ k := h2.ne
  have jl : j ≠ l := (h2.trans h3).ne
  have kl : k ≠ l := h3.ne
  have z : ∀ u v x y : Fin n, v ≠ x → Matrix.single u v (1:ℝ) * Matrix.single x y (1:ℝ) = 0 :=
    fun u v x y h => Matrix.single_mul_single_of_ne _ _ _ _ h _
  have s : (two (i, j, k, l) p q).transpose = -two (i, j, k, l) p q := two_skew _ p q
  have e : (two (i, j, k, l) p q).transpose * two (i, j, k, l) p q
      = (p ^ 2) • (Matrix.single i i 1 + Matrix.single j j 1) + (q ^ 2) • (Matrix.single k k 1 + Matrix.single l l 1) := by
    rw [s]
    simp only [two, neg_mul, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.single_mul_single_same, z _ _ _ _ ij, z _ _ _ _ ij.symm,
      z _ _ _ _ ik, z _ _ _ _ ik.symm,
      z _ _ _ _ il, z _ _ _ _ il.symm,
      z _ _ _ _ jk, z _ _ _ _ jk.symm,
      z _ _ _ _ jl, z _ _ _ _ jl.symm,
      z _ _ _ _ kl, z _ _ _ _ kl.symm, mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add]
    module
  rw [e]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.single_mul_single_same, z _ _ _ _ ij, z _ _ _ _ ij.symm,
      z _ _ _ _ ik, z _ _ _ _ ik.symm,
      z _ _ _ _ il, z _ _ _ _ il.symm,
      z _ _ _ _ jk, z _ _ _ _ jk.symm,
      z _ _ _ _ jl, z _ _ _ _ jl.symm,
      z _ _ _ _ kl, z _ _ _ _ kl.symm, mul_one, smul_zero, add_zero, zero_add,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul]
  ring

lemma two_entry {n : ℕ} (I : Fin n × Fin n × Fin n × Fin n) (hI : I ∈ quads n) (p q : ℝ) (u v : Fin n) (h : u < v) :
    two I p q u v = (if u = I.1 ∧ v = I.2.1 then p else 0) + (if u = I.2.2.1 ∧ v = I.2.2.2 then q else 0) := by
  obtain ⟨i, j, k, l⟩ := I
  simp only [quads, mem_filter, mem_univ, true_and] at hI
  obtain ⟨h1, h2, h3⟩ := hI
  have n1 : ¬ (j = u ∧ i = v) := by rintro ⟨rfl, rfl⟩; exact absurd h (not_lt.mpr h1.le)
  have n2 : ¬ (l = u ∧ k = v) := by rintro ⟨rfl, rfl⟩; exact absurd h (not_lt.mpr h3.le)
  simp only [two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, ite_eq_right n1, ite_eq_right n2,
    sub_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1 <;> simp only [eq_comm]

lemma two_pf {n : ℕ} (I J : Fin n × Fin n × Fin n × Fin n) (hI : I ∈ quads n) (hJ : J ∈ quads n) (p q : ℝ) :
    pf (two I p q) J = if J = I then p * q else 0 := by
  have hI' := hI; have hJ' := hJ
  obtain ⟨i, j, k, l⟩ := I
  obtain ⟨i', j', k', l'⟩ := J
  simp only [quads, mem_filter, mem_univ, true_and] at hI' hJ'
  obtain ⟨h1, h2, h3⟩ := hI'
  obtain ⟨g1, g2, g3⟩ := hJ'
  simp only [pf]
  rw [two_entry _ hI p q _ _ g1, two_entry _ hI p q _ _ g3, two_entry _ hI p q _ _ (g1.trans g2),
    two_entry _ hI p q _ _ (g2.trans g3), two_entry _ hI p q _ _ (g1.trans (g2.trans g3)), two_entry _ hI p q _ _ g2]
  by_cases e : (i', j', k', l') = (i, j, k, l)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : i' = i ∧ j' = j ∧ k' = k ∧ l' = l := by simpa using e
    simp [g2.ne, g3.ne, g1.ne', g2.ne', (g1.trans g2).ne, (g1.trans g2).ne', (g2.trans g3).ne, (g2.trans g3).ne']
  · rw [ite_eq_right e]
    simp only [Prod.mk.injEq, not_and] at e
    simp only [Fin.lt_def, Fin.ext_iff] at *
    have t1 : ((if i'.val = i.val ∧ j'.val = j.val then p else 0) + if i'.val = k.val ∧ j'.val = l.val then q else 0)
        * ((if k'.val = i.val ∧ l'.val = j.val then p else 0) + if k'.val = k.val ∧ l'.val = l.val then q else 0) = 0 := by
      by_cases a1 : i'.val = i.val ∧ j'.val = j.val <;> by_cases a2 : i'.val = k.val ∧ j'.val = l.val <;>
        by_cases a3 : k'.val = i.val ∧ l'.val = j.val <;> by_cases a4 : k'.val = k.val ∧ l'.val = l.val <;>
        first | (exfalso; omega) | (simp [a1, a2, a3, a4])
    have t2 : ((if i'.val = i.val ∧ k'.val = j.val then p else 0) + if i'.val = k.val ∧ k'.val = l.val then q else 0)
        * ((if j'.val = i.val ∧ l'.val = j.val then p else 0) + if j'.val = k.val ∧ l'.val = l.val then q else 0) = 0 := by
      by_cases a1 : i'.val = i.val ∧ k'.val = j.val <;> by_cases a2 : i'.val = k.val ∧ k'.val = l.val <;>
        by_cases a3 : j'.val = i.val ∧ l'.val = j.val <;> by_cases a4 : j'.val = k.val ∧ l'.val = l.val <;>
        first | (exfalso; omega) | (simp [a1, a2, a3, a4])
    have t3 : ((if i'.val = i.val ∧ l'.val = j.val then p else 0) + if i'.val = k.val ∧ l'.val = l.val then q else 0)
        * ((if j'.val = i.val ∧ k'.val = j.val then p else 0) + if j'.val = k.val ∧ k'.val = l.val then q else 0) = 0 := by
      by_cases a1 : i'.val = i.val ∧ l'.val = j.val <;> by_cases a2 : i'.val = k.val ∧ l'.val = l.val <;>
        by_cases a3 : j'.val = i.val ∧ k'.val = j.val <;> by_cases a4 : j'.val = k.val ∧ k'.val = l.val <;>
        first | (exfalso; omega) | (simp [a1, a2, a3, a4])
    linarith

lemma F_two {n : ℕ} (a : ℝ) (b : Fin n × Fin n × Fin n × Fin n → ℝ) (I : Fin n × Fin n × Fin n × Fin n)
    (hI : I ∈ quads n) (p q : ℝ) : F a b (two I p q) = a * (p ^ 4 + q ^ 4) + b I * (p * q) ^ 2 := by
  unfold F
  rw [two_trace I hI, sum_eq_single I (fun J hJ hne => by rw [two_pf I J hI hJ, ite_eq_right hne]; ring)
    (fun h => absurd hI h), two_pf I I hI hI, ite_eq_left rfl]
  ring

theorem convex_box {n : ℕ} (hn : 4 ≤ n) (a : ℝ) (b : Fin n × Fin n × Fin n × Fin n → ℝ)
    (h : ConvexOn ℝ (Skew n) (F a b)) : 0 ≤ a ∧ ∀ I ∈ quads n, 0 ≤ b I ∧ b I ≤ 6 * a := by
  have mid : ∀ I ∈ quads n, ∀ p q u v : ℝ, a * (p ^ 4 + q ^ 4) + b I * (p * q) ^ 2 ≤
      1 / 2 * (a * ((p + u) ^ 4 + (q + v) ^ 4) + b I * ((p + u) * (q + v)) ^ 2)
      + 1 / 2 * (a * ((p - u) ^ 4 + (q - v) ^ 4) + b I * ((p - u) * (q - v)) ^ 2) := by
    intro I hI p q u v
    have k := h.2 (two_skew I (p + u) (q + v)) (two_skew I (p - u) (q - v)) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • two I (p + u) (q + v) + (1 / 2 : ℝ) • two I (p - u) (q - v) = two I p q := by
      simp only [two]; module
    rw [e, F_two a b I hI, F_two a b I hI, F_two a b I hI, smul_eq_mul, smul_eq_mul] at k
    exact k
  have ha : 0 ≤ a := by
    have hI : ((⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩) : Fin n × Fin n × Fin n × Fin n) ∈ quads n := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩ <;> exact Fin.mk_lt_mk.mpr (by norm_num)
    have := mid _ hI 0 0 1 0; linarith
  refine ⟨ha, fun I hI => ⟨?_, ?_⟩⟩
  · by_contra hb; push Not at hb
    
    have hd : 0 < a + 1 := by linarith
    have hv : 0 < -b I / (a + 1) := div_pos (by linarith) hd
    have k := mid I hI 1 0 0 (Real.sqrt (-b I / (a + 1)))
    have s := Real.sq_sqrt hv.le
    have s4 : Real.sqrt (-b I / (a + 1)) ^ 4 = (-b I / (a + 1)) ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s]
    have k' : 0 ≤ a * (-b I / (a + 1)) ^ 2 + b I * (-b I / (a + 1)) := by
      have e1 : 1 / 2 * (a * ((1 + 0) ^ 4 + (0 + Real.sqrt (-b I / (a + 1))) ^ 4) + b I * ((1 + 0) * (0 + Real.sqrt (-b I / (a + 1)))) ^ 2)
          + 1 / 2 * (a * ((1 - 0) ^ 4 + (0 - Real.sqrt (-b I / (a + 1))) ^ 4) + b I * ((1 - 0) * (0 - Real.sqrt (-b I / (a + 1)))) ^ 2)
          = a * (1 + Real.sqrt (-b I / (a + 1)) ^ 4) + b I * Real.sqrt (-b I / (a + 1)) ^ 2 := by ring
      rw [e1, s, s4] at k; linarith
    have : a * (-b I / (a + 1)) ^ 2 + b I * (-b I / (a + 1)) = -(-b I / (a + 1)) ^ 2 := by field_simp; ring
    rw [this] at k'; have := pow_pos hv 2; linarith
  · by_contra hb; push Not at hb
    
    obtain ⟨y, hy0, hy1⟩ : ∃ y : ℝ, 0 < y ∧ y * (2 * a + b I) < 2 * b I - 12 * a :=
      ⟨(2 * b I - 12 * a) / (2 * (2 * a + b I + 1)), by apply div_pos <;> linarith, by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith⟩
    have k := mid I hI 1 1 (Real.sqrt y) (-Real.sqrt y)
    have s := Real.sq_sqrt hy0.le
    have s4 : Real.sqrt y ^ 4 = y ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s]
    have k' : 0 ≤ a * (12 * y + 2 * y ^ 2) + b I * (-2 * y + y ^ 2) := by
      have e1 : 1 / 2 * (a * ((1 + Real.sqrt y) ^ 4 + (1 + -Real.sqrt y) ^ 4) + b I * ((1 + Real.sqrt y) * (1 + -Real.sqrt y)) ^ 2)
          + 1 / 2 * (a * ((1 - Real.sqrt y) ^ 4 + (1 - -Real.sqrt y) ^ 4) + b I * ((1 - Real.sqrt y) * (1 - -Real.sqrt y)) ^ 2)
          = a * (2 + 12 * Real.sqrt y ^ 2 + 2 * Real.sqrt y ^ 4) + b I * (1 - 2 * Real.sqrt y ^ 2 + Real.sqrt y ^ 4) := by ring
      rw [e1, s, s4] at k; linarith
    have : a * (12 * y + 2 * y ^ 2) + b I * (-2 * y + y ^ 2) = y * (y * (2 * a + b I) - (2 * b I - 12 * a)) := by ring
    rw [this] at k'; nlinarith

theorem box_sos {n : ℕ} (a : ℝ) (b : Fin n × Fin n × Fin n × Fin n → ℝ) (ha : 0 ≤ a)
    (hb : ∀ I ∈ quads n, 0 ≤ b I) : IsSOS (F (n := n) a b) := by
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ := fun i j =>
    { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let P : (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ) → (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ) →
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ := fun f g => (LinearMap.mul ℝ ℝ).compl₁₂ f g
  have hP : ∀ f g X, P f g X X = f X * g X := fun _ _ _ => rfl
  refine IsSOS.of_fintype (κ := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n × Fin n))
    (Sum.elim (fun r => Real.sqrt (a / 2) • ∑ w, P (E w r.1) (E w r.2))
      fun I => (if I ∈ quads n then Real.sqrt (b I) else 0) • (P (E I.1 I.2.1) (E I.2.2.1 I.2.2.2)
        - P (E I.1 I.2.2.1) (E I.2.1 I.2.2.2) + P (E I.1 I.2.2.2) (E I.2.1 I.2.2.1))) fun X => ?_
  rw [Fintype.sum_sum_type]
  unfold F
  congr 1
  · rw [Fintype.sum_prod_type, Matrix.trace, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [Sum.elim_inl, LinearMap.smul_apply, LinearMap.sum_apply, hP, smul_eq_mul, mul_pow, Real.sq_sqrt (div_nonneg ha zero_le_two)]
    have e1 : (X.transpose * X) u v = ∑ w, E w u X * E w v X := rfl
    have e2 : (X.transpose * X) v u = ∑ w, E w u X * E w v X := by
      rw [Matrix.mul_apply]; exact sum_congr rfl fun w _ => mul_comm _ _
    rw [e1, e2]; ring
  · rw [← sum_filter_add_sum_filter_not univ (fun I => I ∈ quads n)]
    rw [show (univ.filter fun I => I ∈ quads n) = quads n by ext; simp, sum_eq_zero (s := univ.filter fun I => I ∉ quads n) (fun I hI => by
      have : I ∉ quads n := by simpa using hI
      simp [this]), add_zero]
    refine sum_congr rfl fun I hI => ?_
    simp only [Sum.elim_inr, ite_eq_left hI, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, hP, smul_eq_mul, mul_pow,
      Real.sq_sqrt (hb I hI)]
    rfl

theorem convex_sos {n : ℕ} (hn : 4 ≤ n) (a : ℝ) (b : Fin n × Fin n × Fin n × Fin n → ℝ)
    (h : ConvexOn ℝ (Skew n) (F a b)) : IsSOS (F (n := n) a b) :=
  let k := convex_box hn a b h
  box_sos a b k.1 fun I hI => (k.2 I hI).1
end SkewPfaffian

end PartC1

section PartC2

open Finset RealTheory
namespace SkewPfaffian

noncomputable def b6 : Fin 5 × Fin 5 × Fin 5 × Fin 5 → ℝ := fun I => if I = (0, 1, 2, 3) then 6 else 0

lemma F_b6 (X : Matrix (Fin 5) (Fin 5) ℝ) : F 1 b6 X
    = 1 / 2 * ((X.transpose * X) * (X.transpose * X)).trace + 6 * pf X (0, 1, 2, 3) ^ 2 := by
  unfold F
  rw [sum_eq_single (0, 1, 2, 3) (fun J _ hne => by simp [b6, hne]) (fun h => absurd (by simp [quads]) h)]
  simp [b6]

theorem box_not_convex_five : (∀ I ∈ quads 5, 0 ≤ b6 I ∧ b6 I ≤ 6 * 1) ∧ ¬ ConvexOn ℝ (Skew 5) (F 1 b6) := by
  constructor
  · intro I _; unfold b6; split_ifs <;> norm_num
  · intro h
    let X : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun e =>
      !![0, 2 + 2 * e, 0, 0, 1 - e; -(2 + 2 * e), 0, 0, 0, 0; 0, 0, 0, 2 - 2 * e, 0; 0, 0, -(2 - 2 * e), 0, 0; -(1 - e), 0, 0, 0, 0]
    have hX : ∀ e, X e ∈ Skew 5 := by
      intro e; show (X e).transpose = -X e
      ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    have k := h.2 (hX (1 / 4)) (hX (-1 / 4)) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • X (1 / 4) + (1 / 2 : ℝ) • X (-1 / 4) = X 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X] <;> norm_num
    rw [e, F_b6, F_b6, F_b6] at k
    simp only [X, pf, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      smul_eq_mul] at k
    simp at k
    norm_num at k
end SkewPfaffian

end PartC2

section PartE1

open Finset
namespace ScalarGram

abbrev J := Fin 2 ⊕ Fin 3

noncomputable def nrm (M : Matrix J J ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (M i j)

noncomputable def form (s : ℝ) (z : J → ℂ) : ℝ :=
  (∑ a, Complex.normSq (z (.inl a))) ^ 2 + s ^ 2 * (∑ j, Complex.normSq (z (.inr j))) ^ 2
    + (8 * s ^ 2 - 6) * ((∑ a, Complex.normSq (z (.inl a))) * ∑ j, Complex.normSq (z (.inr j)))
    - (6 * s - 8 * s ^ 2 + 6) * ((∑ a, z (.inl a) * z (.inl a)) * star (∑ j, z (.inr j) * z (.inr j))).re

noncomputable def W (s : ℝ) (X : Matrix J J ℂ) : ℝ :=
  (∑ a, ∑ b, Complex.normSq (X (.inl a) (.inl b))) + s ^ 2 * (∑ j, ∑ k, Complex.normSq (X (.inr j) (.inr k)))
    + (8 * s ^ 2 - 6) / 2 * ((∑ a, ∑ j, Complex.normSq (X (.inl a) (.inr j))) + ∑ j, ∑ a, Complex.normSq (X (.inr j) (.inl a)))
    - (6 * s - 8 * s ^ 2 + 6) * ((∑ a, X (.inl a) (.inl a)) * star (∑ j, X (.inr j) (.inr j))).re

noncomputable def Phi (s : ℝ) (Y : Matrix J J ℂ) : ℝ :=
  1 / 2 * ((∑ a, ∑ b, Complex.normSq (Y (.inl a) (.inl b))) + (∑ a, (Y (.inl a) (.inl a)).re) ^ 2)
    + s ^ 2 / 2 * ((∑ j, ∑ k, Complex.normSq (Y (.inr j) (.inr k))) + (∑ j, (Y (.inr j) (.inr j)).re) ^ 2)
    + (8 * s ^ 2 - 6) / 2 * ((∑ a, (Y (.inl a) (.inl a)).re) * (∑ j, (Y (.inr j) (.inr j)).re)
      + ∑ a, ∑ j, Complex.normSq (Y (.inl a) (.inr j)))
    - (6 * s - 8 * s ^ 2 + 6) * (∑ a, ∑ j, Y (.inl a) (.inr j) * Y (.inl a) (.inr j)).re

theorem gram_values (s : ℝ) (z : J → ℂ) : W s (fun i j => z i * z j) = form s z ∧ Phi s (fun i j => z i * star (z j)) = form s z := by
  have e : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ), ∑ a, ∑ b, f a * g b = (∑ a, f a) * ∑ b, g b :=
    fun f g => (sum_mul_sum _ _ _ _).symm
  constructor
  · unfold W form
    simp only [Complex.normSq_mul, e]; ring
  · unfold Phi form
    have h1 : ∀ w : ℂ, (w * star w).re = Complex.normSq w := fun w => by simp [Complex.normSq_apply]
    have h2 : ∀ w : ℂ, Complex.normSq (star w) = Complex.normSq w := fun w => Complex.normSq_conj w
    have h3 : ∑ a : Fin 2, ∑ j : Fin 3, z (.inl a) * star (z (.inr j)) * (z (.inl a) * star (z (.inr j)))
        = (∑ a, z (.inl a) * z (.inl a)) * star (∑ j, z (.inr j) * z (.inr j)) := by
      rw [star_sum, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by rw [star_mul']; ring
    simp only [Complex.normSq_mul, h1, h2, h3, e]; ring

def repair (s : ℝ) : Set ℝ := {t | ∃ α δ η : ℝ,
  (∀ X : Matrix J J ℂ, X.IsSymm → 0 ≤ α * W s X + (t + δ) * nrm X) ∧
  (∀ Y : Matrix J J ℂ, Y.IsHermitian → 0 ≤ (1 - α) * Phi s Y - δ * nrm Y + η * ((∑ i, (Y i i).re) ^ 2 - nrm Y))}

lemma nrm_split (M : Matrix J J ℂ) : nrm M = (∑ a, ∑ b, Complex.normSq (M (.inl a) (.inl b)))
    + (∑ a, ∑ j, Complex.normSq (M (.inl a) (.inr j))) + (∑ j, ∑ a, Complex.normSq (M (.inr j) (.inl a)))
    + ∑ j, ∑ k, Complex.normSq (M (.inr j) (.inr k)) := by
  unfold nrm; simp only [Fintype.sum_sum_type, sum_add_distrib]; ring

noncomputable def sst : ℝ := (3 + Real.sqrt 89) / 10

lemma sst_eq : 5 * sst ^ 2 = 3 * sst + 4 ∧ 1 < sst := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 89 by norm_num)
  have h2 : (9:ℝ) < Real.sqrt 89 := by rw [show (9:ℝ) = Real.sqrt 81 by rw [show (81:ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold sst; constructor
  · nlinarith
  · linarith

lemma diag_le {κ : Type} [Fintype κ] [DecidableEq κ] (Y : Matrix κ κ ℂ) :
    (∑ a, (Y a a).re) ^ 2 ≤ Fintype.card κ * ∑ a, ∑ b, Complex.normSq (Y a b) := by
  have h1 : (∑ a, (Y a a).re) ^ 2 ≤ Fintype.card κ * ∑ a, (Y a a).re ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := fun a => (Y a a).re)
  refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _))
  refine le_trans ?_ (single_le_sum (f := fun b => Complex.normSq (Y a b)) (fun b _ => Complex.normSq_nonneg _) (mem_univ a))
  rw [Complex.normSq_apply]; nlinarith [sq_nonneg (Y a a).im]

theorem repair_least : IsLeast (repair sst) (2 * sst ^ 2 - 3) := by
  obtain ⟨hs, h1⟩ := sst_eq
  generalize sst = s at hs h1
  have hs2 : 1 < s ^ 2 := by nlinarith
  constructor
  · refine ⟨0, -(2 * s ^ 2 - 3), (9 / 2 - 4 * s ^ 2) + (2 * s ^ 2 - 3), fun X _ => by simp, fun Y hY => ?_⟩
    have a1 := diag_le (fun a b : Fin 2 => Y (.inl a) (.inl b))
    have a2 := diag_le (fun a b : Fin 3 => Y (.inr a) (.inr b))
    have a3 : ∑ j : Fin 3, ∑ a : Fin 2, Complex.normSq (Y (.inr j) (.inl a)) = ∑ a : Fin 2, ∑ j : Fin 3, Complex.normSq (Y (.inl a) (.inr j)) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
      rw [← hY.apply (.inr j) (.inl a)]; exact Complex.normSq_conj _
    have a4 : (∑ a : Fin 2, ∑ j : Fin 3, Y (.inl a) (.inr j) * Y (.inl a) (.inr j)).re ≤ ∑ a : Fin 2, ∑ j : Fin 3, Complex.normSq (Y (.inl a) (.inr j)) := by
      rw [Complex.re_sum]
      refine sum_le_sum fun a _ => ?_
      rw [Complex.re_sum]
      refine sum_le_sum fun j _ => ?_
      rw [Complex.mul_re, Complex.normSq_apply]; nlinarith [sq_nonneg (Y (.inl a) (.inr j)).im]
    have a5 : 0 ≤ ∑ a : Fin 2, ∑ j : Fin 3, Complex.normSq (Y (.inl a) (.inr j)) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rw [nrm_split, a3, Fintype.sum_sum_type]
    unfold Phi
    simp only [Fintype.card_fin, Nat.cast_ofNat] at a1 a2
    generalize (∑ a : Fin 2, (Y (.inl a) (.inl a)).re) = p at *
    generalize (∑ a : Fin 3, (Y (.inr a) (.inr a)).re) = q at *
    generalize (∑ a : Fin 2, ∑ b : Fin 2, Complex.normSq (Y (.inl a) (.inl b))) = A at *
    generalize (∑ a : Fin 3, ∑ b : Fin 3, Complex.normSq (Y (.inr a) (.inr b))) = B at *
    generalize (∑ a : Fin 2, ∑ j : Fin 3, Complex.normSq (Y (.inl a) (.inr j))) = V at *
    generalize (∑ a : Fin 2, ∑ j : Fin 3, Y (.inl a) (.inr j) * Y (.inl a) (.inr j)).re = R at *
    have k1 : 0 ≤ (s ^ 2 - 1) * (2 * A - p ^ 2) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (s ^ 2 - 1) * (3 * B - q ^ 2) := mul_nonneg (by linarith) (by linarith)
    have k3 : 0 ≤ (s ^ 2 - 1) * (V - R) := mul_nonneg (by linarith) (by linarith)
    have k4 : 0 ≤ (s ^ 2 - 1) * V := mul_nonneg (by linarith) a5
    have hd : 6 * s - 8 * s ^ 2 + 6 = 2 * (s ^ 2 - 1) := by linarith
    rw [hd]; nlinarith
  · rintro t ⟨α, δ, η, hX, hY⟩
    have x := hX (Matrix.diagonal (Sum.elim (fun _ => 3) fun _ => 2)) (Matrix.isSymm_diagonal _)
    have y0 := hY (Matrix.diagonal (Sum.elim (fun _ => 3) fun _ => -2)) (by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i; rcases i with i | i <;> simp)
    have y1 := hY 1 Matrix.isHermitian_one
    have hd : 6 * s - 8 * s ^ 2 + 6 = 2 * (s ^ 2 - 1) := by linarith
    unfold W at x; unfold Phi at y0 y1
    rw [nrm_split, hd] at x; rw [nrm_split, hd] at y0 y1
    simp [Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_succ, Complex.normSq_apply] at x y0 y1
    norm_num at x y0 y1
    nlinarith

theorem repair_ratio : (2 * sst ^ 2 - 3) / (6 * sst ^ 2 - 3) = (19 - 2 * Real.sqrt 89) / 9
    ∧ (14670 : ℝ) / 10 ^ 6 < (19 - 2 * Real.sqrt 89) / 9 ∧ (19 - 2 * Real.sqrt 89) / 9 < 14671 / 10 ^ 6 := by
  obtain ⟨hs, h1⟩ := sst_eq
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 89 by norm_num)
  have h0 := Real.sqrt_nonneg 89
  refine ⟨?_, ?_, ?_⟩
  · have : 6 * sst ^ 2 - 3 ≠ 0 := by nlinarith
    rw [div_eq_div_iff this (by norm_num)]; unfold sst; ring_nf; rw [show Real.sqrt 89 ^ 3 = Real.sqrt 89 ^ 2 * Real.sqrt 89 by ring, h]; ring
  · have : Real.sqrt 89 < 94339850 / 10 ^ 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have : 94339805 / 10 ^ 7 < Real.sqrt 89 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
end ScalarGram

end PartE1

section PartH1

open Finset
namespace ScalarGram

noncomputable def pp (z : J → ℂ) : ℝ := ∑ a, Complex.normSq (z (.inl a))

noncomputable def rr (z : J → ℂ) : ℝ := ∑ j, Complex.normSq (z (.inr j))

def lv (z w : J → ℂ) (i : Fin 2 × Fin 3) : ℝ := (z (.inl i.1) * star (w (.inr i.2))).im

noncomputable def kk (z : J → ℂ) : ℝ := ∑ i, lv z z i ^ 2

lemma form_split (s : ℝ) (z : J → ℂ) : form s z = pp z ^ 2 + s ^ 2 * rr z ^ 2 + (16 * s ^ 2 - 6 * s - 12) * (pp z * rr z)
    + (12 * s - 16 * s ^ 2 + 12) * kk z := by
  have e : ((∑ a, z (.inl a) * z (.inl a)) * star (∑ j, z (.inr j) * z (.inr j))).re = pp z * rr z - 2 * kk z := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    unfold pp rr kk lv
    rw [sum_mul_sum, Fintype.sum_prod_type, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp [Complex.normSq_apply]; ring
  have : form s z = pp z ^ 2 + s ^ 2 * rr z ^ 2 + (8 * s ^ 2 - 6) * (pp z * rr z) - (6 * s - 8 * s ^ 2 + 6)
      * ((∑ a, z (.inl a) * z (.inl a)) * star (∑ j, z (.inr j) * z (.inr j))).re := rfl
  rw [this, e]; ring

noncomputable def p1 (z d : J → ℂ) : ℝ := ∑ a : Fin 2, (z (.inl a) * star (d (.inl a))).re

noncomputable def q1 (z d : J → ℂ) : ℝ := ∑ j : Fin 3, (z (.inr j) * star (d (.inr j))).re

lemma pp_line (z d : J → ℂ) (t : ℝ) : pp (z + t • d) = pp d * (t * t) + 2 * p1 z d * t + pp z := by
  unfold pp p1; simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by simp [Complex.normSq_apply]; ring

lemma rr_line (z d : J → ℂ) (t : ℝ) : rr (z + t • d) = rr d * (t * t) + 2 * q1 z d * t + rr z := by
  unfold rr q1; simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by simp [Complex.normSq_apply]; ring

noncomputable def kp (u v : Fin 2 × Fin 3 → ℝ) : ℝ := ∑ i, u i * v i

lemma kk_line (z d : J → ℂ) (t : ℝ) : kk (z + t • d) = kp (lv z z) (lv z z) + 2 * t * kp (lv z z) (fun i => lv z d i + lv d z i)
    + t ^ 2 * (kp (fun i => lv z d i + lv d z i) (fun i => lv z d i + lv d z i) + 2 * kp (lv z z) (lv d d))
    + 2 * t ^ 3 * kp (fun i => lv z d i + lv d z i) (lv d d) + t ^ 4 * kp (lv d d) (lv d d) := by
  unfold kk kp; simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [lv]; ring

lemma pp_nonneg (z : J → ℂ) : 0 ≤ pp z := sum_nonneg fun _ _ => Complex.normSq_nonneg _
lemma rr_nonneg (z : J → ℂ) : 0 ≤ rr z := sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma p1_sq (z d : J → ℂ) : p1 z d ^ 2 ≤ pp z * pp d := by
  have h := discrim_le_zero fun t => by rw [← pp_line z d t]; exact pp_nonneg _
  unfold discrim at h; nlinarith

lemma q1_sq (z d : J → ℂ) : q1 z d ^ 2 ≤ rr z * rr d := by
  have h := discrim_le_zero fun t => by rw [← rr_line z d t]; exact rr_nonneg _
  unfold discrim at h; nlinarith

lemma lv_le (z : J → ℂ) : kp (lv z z) (lv z z) ≤ pp z * rr z := by
  unfold kp pp rr; rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
  rw [← Complex.normSq_conj (z (.inr j)), ← Complex.normSq_mul, Complex.normSq_apply]
  simp only [lv, Complex.star_def]; nlinarith [sq_nonneg (z (.inl a) * (starRingEnd ℂ) (z (.inr j))).re]

lemma kp_cross (z d : J → ℂ) : kp (lv z z) (lv d d) ^ 2 ≤ (pp z * pp d) * (rr z * rr d) := by
  have h : kp (lv z z) (lv d d) ^ 2 ≤ (∑ i, lv z z i ^ 2) * ∑ i, lv d d i ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have e : ∀ w : J → ℂ, ∑ i, lv w w i ^ 2 = kp (lv w w) (lv w w) := fun w => sum_congr rfl fun i _ => sq _
  rw [e, e] at h
  have k0 : ∀ w : J → ℂ, 0 ≤ kp (lv w w) (lv w w) := fun w => sum_nonneg fun i _ => mul_self_nonneg _
  calc _ ≤ _ := h
    _ ≤ (pp z * rr z) * (pp d * rr d) := mul_le_mul (lv_le z) (lv_le d) (k0 d) (mul_nonneg (pp_nonneg _) (rr_nonneg _))
    _ = _ := by ring

noncomputable def c2 (s : ℝ) (z d : J → ℂ) : ℝ := (2 * (pp z * pp d) + 4 * p1 z d ^ 2) + s ^ 2 * (2 * (rr z * rr d) + 4 * q1 z d ^ 2)
    + (16 * s ^ 2 - 6 * s - 12) * (pp z * rr d + pp d * rr z + 4 * (p1 z d * q1 z d))
    + (12 * s - 16 * s ^ 2 + 12) * (kp (fun i => lv z d i + lv d z i) (fun i => lv z d i + lv d z i) + 2 * kp (lv z z) (lv d d))

lemma c2_nonneg (s : ℝ) (hs : 1 < s) (h1 : 0 ≤ 12 * s - 16 * s ^ 2 + 12) (h2 : 0 ≤ 16 * s ^ 2 - 8 * s - 12) (z d : J → ℂ) : 0 ≤ c2 s z d := by
  have hp := mul_nonneg (pp_nonneg z) (pp_nonneg d)
  have hr := mul_nonneg (rr_nonneg z) (rr_nonneg d)
  obtain ⟨al, ha0, ha⟩ : ∃ al : ℝ, 0 ≤ al ∧ al ^ 2 = pp z * pp d := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hp⟩
  obtain ⟨be, hb0, hb⟩ : ∃ be : ℝ, 0 ≤ be ∧ be ^ 2 = rr z * rr d := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hr⟩
  have x1 : |p1 z d| ≤ al := abs_le_of_sq_le_sq (by rw [ha]; exact p1_sq z d) ha0
  have x2 : |q1 z d| ≤ be := abs_le_of_sq_le_sq (by rw [hb]; exact q1_sq z d) hb0
  have x3 : |kp (lv z z) (lv d d)| ≤ al * be := abs_le_of_sq_le_sq (by rw [mul_pow, ha, hb]; exact kp_cross z d) (mul_nonneg ha0 hb0)
  have x4 : 2 * (al * be) ≤ pp z * rr d + pp d * rr z := by
    have : (2 * (al * be)) ^ 2 ≤ (pp z * rr d + pp d * rr z) ^ 2 := by
      have e : (2 * (al * be)) ^ 2 = 4 * ((pp z * rr d) * (pp d * rr z)) := by rw [mul_pow, mul_pow, ha, hb]; ring
      rw [e]; nlinarith [sq_nonneg (pp z * rr d - pp d * rr z)]
    exact le_of_abs_le (abs_le_of_sq_le_sq this (add_nonneg (mul_nonneg (pp_nonneg _) (rr_nonneg _)) (mul_nonneg (pp_nonneg _) (rr_nonneg _))))
  have x5 : |p1 z d| * |q1 z d| ≤ al * be := mul_le_mul x1 x2 (abs_nonneg _) ha0
  have x6 : -(|p1 z d| * |q1 z d|) ≤ p1 z d * q1 z d := by rw [← abs_mul]; exact neg_abs_le _
  have x7 : -(al * be) ≤ kp (lv z z) (lv d d) := (abs_le.mp x3).1
  have x8 : 0 ≤ kp (fun i => lv z d i + lv d z i) (fun i => lv z d i + lv d z i) := sum_nonneg fun i _ => mul_self_nonneg _
  have x9 : p1 z d ^ 2 = |p1 z d| ^ 2 := (sq_abs _).symm
  have x10 : q1 z d ^ 2 = |q1 z d| ^ 2 := (sq_abs _).symm
  have l0 : 0 ≤ 16 * s ^ 2 - 6 * s - 12 := by linarith
  have f1 := mul_nonneg l0 (show 0 ≤ (pp z * rr d + pp d * rr z + 4 * (p1 z d * q1 z d)) - 2 * (al * be) + 4 * (|p1 z d| * |q1 z d|) by linarith)
  have f2 := mul_nonneg h1 (show 0 ≤ (kp (fun i => lv z d i + lv d z i) (fun i => lv z d i + lv d z i) + 2 * kp (lv z z) (lv d d)) + 2 * (al * be) by linarith)
  have f3 := mul_nonneg h2 (show 0 ≤ al * be - |p1 z d| * |q1 z d| by linarith)
  have f4 := sq_nonneg (al - s * be)
  have f5 := sq_nonneg (|p1 z d| - s * |q1 z d|)
  unfold c2
  rw [← ha, ← hb, x9, x10]
  generalize kp (fun i => lv z d i + lv d z i) (fun i => lv z d i + lv d z i) + 2 * kp (lv z z) (lv d d) = E1 at *
  generalize pp z * rr d + pp d * rr z + 4 * (p1 z d * q1 z d) = E2 at *
  generalize |p1 z d| = E3 at *
  generalize |q1 z d| = E4 at *
  linarith

lemma line4 (s : ℝ) (h1 : 0 ≤ 12 * s - 16 * s ^ 2 + 12) (h2 : 0 ≤ 16 * s ^ 2 - 6 * s - 12) (z d : J → ℂ) : ∃ C0 C1 C3 C4 : ℝ, 0 ≤ C4 ∧
    ∀ t : ℝ, form s (z + t • d) = C0 + C1 * t + c2 s z d * t ^ 2 + C3 * t ^ 3 + C4 * t ^ 4 := by
  refine ⟨pp z ^ 2 + s ^ 2 * rr z ^ 2 + (16 * s ^ 2 - 6 * s - 12) * (pp z * rr z) + (12 * s - 16 * s ^ 2 + 12) * kp (lv z z) (lv z z),
    4 * pp z * p1 z d + s ^ 2 * (4 * rr z * q1 z d) + (16 * s ^ 2 - 6 * s - 12) * (2 * pp z * q1 z d + 2 * p1 z d * rr z)
      + (12 * s - 16 * s ^ 2 + 12) * (2 * kp (lv z z) (fun i => lv z d i + lv d z i)),
    4 * pp d * p1 z d + s ^ 2 * (4 * rr d * q1 z d) + (16 * s ^ 2 - 6 * s - 12) * (2 * pp d * q1 z d + 2 * p1 z d * rr d)
      + (12 * s - 16 * s ^ 2 + 12) * (2 * kp (fun i => lv z d i + lv d z i) (lv d d)),
    pp d ^ 2 + s ^ 2 * rr d ^ 2 + (16 * s ^ 2 - 6 * s - 12) * (pp d * rr d) + (12 * s - 16 * s ^ 2 + 12) * kp (lv d d) (lv d d), ?_, fun t => ?_⟩
  · have k0 : 0 ≤ kp (lv d d) (lv d d) := sum_nonneg fun i _ => mul_self_nonneg _
    have := mul_nonneg h2 (mul_nonneg (pp_nonneg d) (rr_nonneg d))
    have := mul_nonneg h1 k0
    positivity
  · rw [form_split, pp_line, rr_line, kk_line]; unfold c2; ring

theorem form_convex (s : ℝ) (hs : 1 < s) (h1 : 0 ≤ 12 * s - 16 * s ^ 2 + 12) (h2 : 0 ≤ 16 * s ^ 2 - 8 * s - 12) :
    ConvexOn ℝ Set.univ (form s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : J → ℂ, d = x - y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : J → ℂ, m = a • x + b • y := ⟨_, rfl⟩
  have ha' : a = 1 - b := by linarith
  have ex : x = m + b • d := by rw [hm, hd, ha']; module
  have ey : y = m + (-a) • d := by rw [hm, hd, ha']; module
  obtain ⟨C0, C1, C3, C4, hC, hl⟩ := line4 s h1 (by linarith) m d
  have shift : ∀ u : ℝ, c2 s (m + u • d) d = c2 s m d + 3 * u * C3 + 6 * u ^ 2 * C4 := by
    intro u
    obtain ⟨D0, D1, D3, D4, -, hD⟩ := line4 s h1 (by linarith) (m + u • d) d
    have g : ∀ t : ℝ, D0 + D1 * t + c2 s (m + u • d) d * t ^ 2 + D3 * t ^ 3 + D4 * t ^ 4
        = C0 + C1 * (u + t) + c2 s m d * (u + t) ^ 2 + C3 * (u + t) ^ 3 + C4 * (u + t) ^ 4 := by
      intro t; rw [← hD, ← hl]; congr 1; module
    have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g (-1); have g4 := g (-2)
    norm_num at g0 g1 g2 g3 g4
    linarith
  have k := c2_nonneg s hs h1 h2 (m + ((b - a) / 3) • d) d
  rw [shift] at k
  have e0 := hl 0
  rw [zero_smul, add_zero] at e0
  rw [← hm, smul_eq_mul, smul_eq_mul, ex, ey, hl, hl, e0]
  have w : a * (C0 + C1 * b + c2 s m d * b ^ 2 + C3 * b ^ 3 + C4 * b ^ 4)
      + b * (C0 + C1 * -a + c2 s m d * (-a) ^ 2 + C3 * (-a) ^ 3 + C4 * (-a) ^ 4)
      - (C0 + C1 * 0 + c2 s m d * 0 ^ 2 + C3 * 0 ^ 3 + C4 * 0 ^ 4)
      = (a * b) * ((c2 s m d + 3 * ((b - a) / 3) * C3 + 6 * ((b - a) / 3) ^ 2 * C4) + 1 / 3 * (a ^ 2 + a * b + b ^ 2) * C4) := by
    rw [ha']; ring
  have pos : 0 ≤ (a * b) * ((c2 s m d + 3 * ((b - a) / 3) * C3 + 6 * ((b - a) / 3) ^ 2 * C4) + 1 / 3 * (a ^ 2 + a * b + b ^ 2) * C4) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg k (mul_nonneg (by positivity) hC))
  linarith

theorem extremal_convex : ConvexOn ℝ Set.univ (form sst) := by
  obtain ⟨hs, h1⟩ := sst_eq
  exact form_convex sst h1 (by nlinarith) (by nlinarith)
end ScalarGram

end PartH1

#print axioms SplitTheory.T_nonneg
#print axioms SplitTheory.T_le
#print axioms SplitTheory.third
#print axioms SplitTheory.MB_nonneg
#print axioms SplitTheory.MB_prod
#print axioms SplitTheory.two_three_sos
#print axioms SkewPfaffian.convex_box
#print axioms SkewPfaffian.box_sos
#print axioms SkewPfaffian.convex_sos
#print axioms SkewPfaffian.box_not_convex_five
#print axioms ScalarGram.gram_values
#print axioms ScalarGram.repair_least
#print axioms ScalarGram.repair_ratio
#print axioms ScalarGram.c2_nonneg
#print axioms ScalarGram.form_convex
#print axioms ScalarGram.extremal_convex
