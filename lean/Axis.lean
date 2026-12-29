import Mathlib

open Matrix Complex ComplexConjugate Finset
open scoped ComplexOrder MatrixOrder
namespace AxisTheory
set_option linter.unusedSectionVars false

section basics
variable {m : Type*} [Fintype m]

noncomputable def qf (L : Matrix m m ℂ) (z : m → ℂ) : ℂ := star z ⬝ᵥ L *ᵥ z

def IsSOS (f : (m → ℂ) → ℝ) : Prop :=
  ∃ (n : ℕ) (q : Fin n → QuadraticForm ℝ (m → ℂ)), ∀ z, f z = ∑ i, q i z ^ 2

lemma isSOS_zero : IsSOS (fun _ : m → ℂ => (0 : ℝ)) := ⟨0, Fin.elim0, fun _ => by simp⟩

lemma IsSOS.add {f g : (m → ℂ) → ℝ} (hf : IsSOS f) (hg : IsSOS g) : IsSOS fun z => f z + g z := by
  obtain ⟨a, p, hp⟩ := hf
  obtain ⟨b, q, hq⟩ := hg
  refine ⟨a + b, Fin.append p q, fun z => ?_⟩
  simp only [Fin.sum_univ_add, hp, hq, Fin.append_left, Fin.append_right]

lemma IsSOS.sum {κ : Type*} (s : Finset κ) (f : κ → (m → ℂ) → ℝ) (h : ∀ i ∈ s, IsSOS (f i)) :
    IsSOS fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSOS_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isSOS_sq (q : QuadraticForm ℝ (m → ℂ)) : IsSOS fun z => q z ^ 2 := ⟨1, fun _ => q, fun z => by simp⟩

noncomputable def reMul (l k : (m → ℂ) →ₗ[ℂ] ℂ) : QuadraticForm ℝ (m → ℂ) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ ℝ (fun x y => (l x * k y).re)
      (fun a b c => by simp [add_mul]) (fun r a b => by simp [mul_assoc])
      (fun a b c => by simp [mul_add]) (fun r a b => by simp; ring))

lemma reMul_apply (l k : (m → ℂ) →ₗ[ℂ] ℂ) (z : m → ℂ) : reMul l k z = (l z * k z).re := by
  simp [reMul, LinearMap.BilinMap.toQuadraticMap_apply]

noncomputable def reConjMul (l k : (m → ℂ) →ₗ[ℂ] ℂ) : QuadraticForm ℝ (m → ℂ) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ ℝ (fun x y => (conj (l x) * k y).re)
      (fun a b c => by simp [add_mul]) (fun r a b => by simp; try ring)
      (fun a b c => by simp [mul_add]) (fun r a b => by simp; try ring))

lemma reConjMul_apply (l k : (m → ℂ) →ₗ[ℂ] ℂ) (z : m → ℂ) : reConjMul l k z = (conj (l z) * k z).re := by
  simp [reConjMul, LinearMap.BilinMap.toQuadraticMap_apply]

lemma isSOS_normSq_sub (a b c d : (m → ℂ) →ₗ[ℂ] ℂ) :
    IsSOS fun z => normSq (a z * b z - c z * d z) := by
  have h := (isSOS_sq (reMul a b - reMul c d)).add (isSOS_sq (reMul ((-I) • a) b - reMul ((-I) • c) d))
  convert h using 2 with z
  simp only [_root_.sub_apply, reMul_apply, LinearMap.smul_apply, smul_eq_mul, normSq_apply]
  simp
  ring

noncomputable def row {κ : Type*} (A : Matrix κ m ℂ) (i : κ) : (m → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp A.mulVecLin

lemma row_apply {κ : Type*} (A : Matrix κ m ℂ) (i : κ) (z : m → ℂ) : row A i z = (A *ᵥ z) i := rfl

lemma lagrange {κ : Type*} [Fintype κ] (a b : κ → ℂ) :
    (∑ i, normSq (a i)) * (∑ i, normSq (b i)) - normSq (∑ i, conj (a i) * b i)
      = (∑ i, ∑ j, normSq (a i * b j - a j * b i)) / 2 := by
  have key : ∀ i j, normSq (a i * b j - a j * b i)
      = normSq (a i) * normSq (b j) + normSq (a j) * normSq (b i)
        - 2 * ((conj (a i) * b i) * conj (conj (a j) * b j)).re := by
    intro i j
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
    ring
  have h2 : normSq (∑ i, conj (a i) * b i) = ∑ i, ∑ j, ((conj (a i) * b i) * conj (conj (a j) * b j)).re := by
    rw [← ofReal_re (normSq _), ← mul_conj, map_sum, Finset.sum_mul_sum]
    simp only [re_sum]
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
  rw [Finset.sum_comm (f := fun i j => normSq (a j) * normSq (b i))]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring
end basics

section pair
variable {m : Type*} [Fintype m]

def tens (x y : m → ℂ) : m × m → ℂ := fun p => x p.1 * y p.2

noncomputable def quartic (W : Matrix (m × m) (m × m) ℂ) (z : m → ℂ) : ℝ := (star (tens z z) ⬝ᵥ W *ᵥ tens z z).re

structure Canon (W : Matrix (m × m) (m × m) ℂ) : Prop where
  herm : W.IsHermitian
  left : ∀ p q, W p.swap q = W p q
  right : ∀ p q, W p q.swap = W p q

noncomputable def pairB (W : Matrix (m × m) (m × m) ℂ) (x y : m → ℂ) : ℝ := (star (tens x y) ⬝ᵥ W *ᵥ tens x y).re

lemma pairB_self (W : Matrix (m × m) (m × m) ℂ) (x : m → ℂ) : pairB W x x = quartic W x := rfl

lemma pairB_eq_trace [DecidableEq m] (W : Matrix (m × m) (m × m) ℂ) (x y : m → ℂ) :
    pairB W x y = (trace (W * kroneckerMap (· * ·) (vecMulVec x (star x)) (vecMulVec y (star y)))).re := by
  unfold pairB
  congr 1
  simp only [dotProduct, mulVec, trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, vecMulVec_apply, tens, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [star_mul']
  ring

noncomputable def Q4 (W : Matrix (m × m) (m × m) ℂ) (a b c d : m → ℂ) : ℂ := star (tens a b) ⬝ᵥ W *ᵥ tens c d

section
variable {W : Matrix (m × m) (m × m) ℂ}

lemma tens_swap (x y : m → ℂ) : tens x y = tens y x ∘ Prod.swap := by
  ext p; simp [tens, mul_comm]

lemma Q4_swapL (h : Canon W) (a b c d : m → ℂ) : Q4 W a b c d = Q4 W b a c d := by
  unfold Q4
  simp only [dotProduct]
  rw [← (Equiv.prodComm m m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (W *ᵥ tens c d) ((Equiv.prodComm m m) p) = (W *ᵥ tens c d) p := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [Equiv.prodComm_apply, h.left]
  rw [this]
  simp [tens, mul_comm]

lemma Q4_swapR (h : Canon W) (a b c d : m → ℂ) : Q4 W a b c d = Q4 W a b d c := by
  unfold Q4
  congr 1
  ext p
  simp only [mulVec, dotProduct]
  rw [← (Equiv.prodComm m m).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Equiv.prodComm_apply, h.right]
  simp [tens, mul_comm]

lemma tens_add_left (a a' b : m → ℂ) : tens (a + a') b = tens a b + tens a' b := by ext p; simp [tens, add_mul]
lemma tens_add_right (a b b' : m → ℂ) : tens a (b + b') = tens a b + tens a b' := by ext p; simp [tens, mul_add]
lemma tens_smul_left (c : ℂ) (a b : m → ℂ) : tens (c • a) b = c • tens a b := by ext p; simp [tens, mul_assoc]
lemma tens_smul_right (c : ℂ) (a b : m → ℂ) : tens a (c • b) = c • tens a b := by ext p; simp [tens]; ring

lemma expand (h : Canon W) (x y : m → ℂ) (α β : ℂ) :
    Q4 W (α • x + β • y) (α • x + β • y) (α • x + β • y) (α • x + β • y)
      = conj α ^ 2 * α ^ 2 * Q4 W x x x x + 2 * conj α ^ 2 * α * β * Q4 W x x x y + conj α ^ 2 * β ^ 2 * Q4 W x x y y
        + 2 * conj α * conj β * α ^ 2 * Q4 W x y x x + 4 * conj α * conj β * α * β * Q4 W x y x y
        + 2 * conj α * conj β * β ^ 2 * Q4 W x y y y + conj β ^ 2 * α ^ 2 * Q4 W y y x x
        + 2 * conj β ^ 2 * α * β * Q4 W y y x y + conj β ^ 2 * β ^ 2 * Q4 W y y y y := by
  have e : ∀ a b c d, Q4 W a b c d = star (tens a b) ⬝ᵥ W *ᵥ tens c d := fun _ _ _ _ => rfl
  have s1 : ∀ a b, Q4 W a b y x = Q4 W a b x y := fun a b => Q4_swapR h a b y x
  have s2 : ∀ c d, Q4 W y x c d = Q4 W x y c d := fun c d => Q4_swapL h y x c d
  have key : Q4 W (α • x + β • y) (α • x + β • y) (α • x + β • y) (α • x + β • y)
      = conj α * conj α * (α * α * Q4 W x x x x + α * β * Q4 W x x x y + β * α * Q4 W x x y x + β * β * Q4 W x x y y)
        + conj α * conj β * (α * α * Q4 W x y x x + α * β * Q4 W x y x y + β * α * Q4 W x y y x + β * β * Q4 W x y y y)
        + conj β * conj α * (α * α * Q4 W y x x x + α * β * Q4 W y x x y + β * α * Q4 W y x y x + β * β * Q4 W y x y y)
        + conj β * conj β * (α * α * Q4 W y y x x + α * β * Q4 W y y x y + β * α * Q4 W y y y x + β * β * Q4 W y y y y) := by
    simp only [e, tens_add_left, tens_add_right, tens_smul_left, tens_smul_right, star_add, star_smul, add_dotProduct,
      smul_dotProduct, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, starRingEnd_apply]
    ring
  rw [key]
  simp only [s1, s2]
  ring

lemma four_phases (h : Canon W) (x y : m → ℂ) (s t : ℝ) :
    quartic W ((s : ℂ) • x + (t : ℂ) • y) + quartic W ((s : ℂ) • x + (t * I : ℂ) • y)
      + quartic W ((s : ℂ) • x + (-t : ℂ) • y) + quartic W ((s : ℂ) • x + (-(t * I) : ℂ) • y)
      = 4 * (s ^ 4 * quartic W x + 4 * s ^ 2 * t ^ 2 * pairB W x y + t ^ 4 * quartic W y) := by
  have q : ∀ z, quartic W z = (Q4 W z z z z).re := fun _ => rfl
  have b : pairB W x y = (Q4 W x y x y).re := rfl
  simp only [q, b, ← add_re, expand h]
  have : (4 * (s ^ 4 * (Q4 W x x x x).re + 4 * s ^ 2 * t ^ 2 * (Q4 W x y x y).re + t ^ 4 * (Q4 W y y y y).re) : ℝ)
      = (4 * ((s : ℂ) ^ 4 * Q4 W x x x x + 4 * (s : ℂ) ^ 2 * (t : ℂ) ^ 2 * Q4 W x y x y + (t : ℂ) ^ 4 * Q4 W y y y y)).re := by
    have r1 : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
    rw [show (4 * ((s : ℂ) ^ 4 * Q4 W x x x x + 4 * (s : ℂ) ^ 2 * (t : ℂ) ^ 2 * Q4 W x y x y + (t : ℂ) ^ 4 * Q4 W y y y y))
      = ((4 * s ^ 4 : ℝ) : ℂ) * Q4 W x x x x + ((16 * s ^ 2 * t ^ 2 : ℝ) : ℂ) * Q4 W x y x y + ((4 * t ^ 4 : ℝ) : ℂ) * Q4 W y y y y by
        push_cast; ring]
    simp only [add_re, r1]
    ring
  rw [this]
  congr 1
  simp only [map_neg, map_mul, conj_ofReal, conj_I]
  have i2 : (I : ℂ) ^ 2 = -1 := I_sq
  have i4 : (I : ℂ) ^ 4 = 1 := I_pow_four
  ring_nf
  simp only [i2, i4]
  ring

lemma conv_mid {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (u v : E) :
    2 * f u ≤ f (u + v) + f (u - v) := by
  have h := hf.2 (Set.mem_univ (u + v)) (Set.mem_univ (u - v)) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u - v) = u := by
    rw [← smul_add, show u + v + (u - v) = (2 : ℝ) • u by rw [two_smul]; abel, smul_smul]; norm_num
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith

lemma lim_nonneg {a b : ℝ} (h : ∀ r : ℝ, 0 ≤ a + r ^ 2 * b) : 0 ≤ a := by simpa using h 0

lemma lim_nonneg' {a b : ℝ} (h : ∀ r : ℝ, r ≠ 0 → 0 ≤ a + r ^ 2 * b) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hb : 0 < |b| + 1 := by positivity
  set r := Real.sqrt (-a / (2 * (|b| + 1))) with hr
  have hp : 0 < -a / (2 * (|b| + 1)) := by apply div_pos <;> linarith
  have h1 := h r (Real.sqrt_pos.2 hp).ne'
  rw [hr, Real.sq_sqrt hp.le] at h1
  have h2 : -a / (2 * (|b| + 1)) * b ≤ -a / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_abs_self b, abs_nonneg b]
  linarith

theorem quartic_nonneg (_h : Canon W) (hc : ConvexOn ℝ Set.univ (quartic W)) (x : m → ℂ) : 0 ≤ quartic W x := by
  have h1 := conv_mid hc 0 x
  have e0 : quartic W (0 : m → ℂ) = 0 := by simp [quartic, tens, dotProduct]
  have e2 : tens (-x) (-x) = tens x x := by ext p; simp [tens]
  have e1 : quartic W (-x) = quartic W x := by simp only [quartic, e2]
  rw [zero_add, zero_sub, e0, e1] at h1
  linarith

lemma plane (h : Canon W) (hc : ConvexOn ℝ Set.univ (quartic W)) (x y : m → ℂ) (s t s' t' : ℝ) :
    2 * (s ^ 4 * quartic W x + 4 * s ^ 2 * t ^ 2 * pairB W x y + t ^ 4 * quartic W y)
      ≤ ((s + s') ^ 4 * quartic W x + 4 * (s + s') ^ 2 * (t + t') ^ 2 * pairB W x y + (t + t') ^ 4 * quartic W y)
        + ((s - s') ^ 4 * quartic W x + 4 * (s - s') ^ 2 * (t - t') ^ 2 * pairB W x y + (t - t') ^ 4 * quartic W y) := by
  have a0 := four_phases h x y s t
  have a1 := four_phases h x y (s + s') (t + t')
  have a2 := four_phases h x y (s - s') (t - t')
  have k : ∀ w : ℂ, 2 * quartic W ((s : ℂ) • x + (t * w) • y)
      ≤ quartic W (((s + s' : ℝ) : ℂ) • x + (((t + t' : ℝ) : ℂ) * w) • y) + quartic W (((s - s' : ℝ) : ℂ) • x + (((t - t' : ℝ) : ℂ) * w) • y) := by
    intro w
    have := conv_mid hc ((s : ℂ) • x + (t * w) • y) ((s' : ℂ) • x + (t' * w) • y)
    convert this using 3
    · push_cast; module
    · push_cast; module
  have k1 := k 1
  have k2 := k I
  have k3 := k (-1)
  have k4 := k (-I)
  simp only [mul_one, mul_neg] at k1 k2 k3 k4
  linarith

theorem pair_bound (h : Canon W) (hc : ConvexOn ℝ Set.univ (quartic W)) (x y : m → ℂ) :
    0 ≤ pairB W x y ∧ pairB W x y ^ 2 ≤ 9 / 4 * (quartic W x * quartic W y) := by
  set α := quartic W x with hα
  set γ := quartic W y with hγ
  set β := pairB W x y with hβ
  have a0 : 0 ≤ α := quartic_nonneg h hc x
  have g0 : 0 ≤ γ := quartic_nonneg h hc y
  have b0 : 0 ≤ β := by
    have : 0 ≤ 4 * β := by
      apply lim_nonneg' (b := γ)
      intro r hr
      have := plane h hc x y 1 0 0 r
      have hr2 : 0 < r ^ 2 := by positivity
      have : 0 ≤ r ^ 2 * (4 * β + r ^ 2 * γ) := by nlinarith
      exact nonneg_of_mul_nonneg_right this hr2
    linarith
  refine ⟨b0, ?_⟩
  have main : ∀ s t : ℝ, 4 * s ^ 2 * t ^ 2 * β ≤ 3 * s ^ 4 * α + 3 * t ^ 4 * γ := by
    intro s t
    have : 0 ≤ (12 * s ^ 4 * α + 12 * t ^ 4 * γ - 16 * s ^ 2 * t ^ 2 * β) := by
      apply lim_nonneg' (b := 2 * s ^ 4 * α + 2 * t ^ 4 * γ + 8 * s ^ 2 * t ^ 2 * β)
      intro r hr
      have := plane h hc x y s t (r * s) (-(r * t))
      have hr2 : 0 < r ^ 2 := by positivity
      have : 0 ≤ r ^ 2 * ((12 * s ^ 4 * α + 12 * t ^ 4 * γ - 16 * s ^ 2 * t ^ 2 * β)
          + r ^ 2 * (2 * s ^ 4 * α + 2 * t ^ 4 * γ + 8 * s ^ 2 * t ^ 2 * β)) := by
        have e : r ^ 2 * ((12 * s ^ 4 * α + 12 * t ^ 4 * γ - 16 * s ^ 2 * t ^ 2 * β)
          + r ^ 2 * (2 * s ^ 4 * α + 2 * t ^ 4 * γ + 8 * s ^ 2 * t ^ 2 * β))
          = (((s + r * s) ^ 4 * α + 4 * (s + r * s) ^ 2 * (t + -(r * t)) ^ 2 * β + (t + -(r * t)) ^ 4 * γ)
            + ((s - r * s) ^ 4 * α + 4 * (s - r * s) ^ 2 * (t - -(r * t)) ^ 2 * β + (t - -(r * t)) ^ 4 * γ))
            - 2 * (s ^ 4 * α + 4 * s ^ 2 * t ^ 2 * β + t ^ 4 * γ) := by ring
        rw [e]; linarith
      exact nonneg_of_mul_nonneg_right this hr2
    linarith
  have sq : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 4 * p * q * β ≤ 3 * p ^ 2 * α + 3 * q ^ 2 * γ := by
    intro p q hp hq
    have := main (Real.sqrt p) (Real.sqrt q)
    rw [show (Real.sqrt p) ^ 4 = (Real.sqrt p ^ 2) ^ 2 by ring, show (Real.sqrt q) ^ 4 = (Real.sqrt q ^ 2) ^ 2 by ring,
      Real.sq_sqrt hp, Real.sq_sqrt hq] at this
    exact this
  have fin := discrim_le_zero (a := 3 * α) (b := -(4 * β)) (c := 3 * γ) (by
    intro p
    rcases le_total 0 p with hp | hp
    · have := sq p 1 hp zero_le_one; nlinarith
    · nlinarith [mul_nonneg a0 (mul_self_nonneg p), mul_nonneg b0 (neg_nonneg.2 hp)])
  unfold discrim at fin
  nlinarith
end
end pair
section trace
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_cols (G Z : Matrix n n ℂ) : trace (Zᴴ * G * Z) = ∑ c, star (fun i => Z i c) ⬝ᵥ G *ᵥ (fun i => Z i c) := by
  simp only [trace, Matrix.diag]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply]

lemma trace_bound {G M : Matrix n n ℂ} (h : ∀ z : n → ℂ, ‖star z ⬝ᵥ G *ᵥ z‖ ≤ (star z ⬝ᵥ M *ᵥ z).re) (Z : Matrix n n ℂ) :
    ‖trace (Zᴴ * G * Z)‖ ≤ (trace (Zᴴ * M * Z)).re := by
  rw [trace_cols, trace_cols, re_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => h _)

lemma root_sum {K : ℕ} (hK : 0 < K) (s : ℤ) (hs : |s| < K) :
    ∑ t ∈ range K, (exp (2 * Real.pi * I / K)) ^ ((t : ℤ) * s) = if s = 0 then (K : ℂ) else 0 := by
  have hp := Complex.isPrimitiveRoot_exp K hK.ne'
  set ζ := exp (2 * Real.pi * I / K)
  split_ifs with h0
  · subst h0; simp
  · have e : ∀ t : ℕ, ζ ^ ((t : ℤ) * s) = (ζ ^ s) ^ t := fun t => by rw [_root_.mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
    simp only [e]
    have h1 : ζ ^ s ≠ 1 := by
      intro h
      have := (hp.zpow_eq_one_iff_dvd s).1 h
      have := Int.eq_zero_of_abs_lt_dvd this hs
      exact h0 this
    have h2 : (ζ ^ s) ^ K = 1 := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_mul, _root_.mul_comm, _root_.zpow_mul, _root_.zpow_natCast, hp.pow_eq_one, _root_.one_zpow]
    have := geom_sum_eq h1 K
    rw [this, h2, sub_self, zero_div]

theorem unitary_trace {G M U : Matrix n n ℂ} (hU : U * Uᴴ = 1)
    (h : ∀ z : n → ℂ, ‖star z ⬝ᵥ G *ᵥ z‖ ≤ (star z ⬝ᵥ M *ᵥ z).re) :
    ‖trace (G * Uᴴ)‖ ≤ (trace M).re := by
  have hU' : Uᴴ * U = 1 := _root_.mul_eq_one_comm.1 hU
  have key : ∀ N : ℕ, (N : ℝ) * ‖trace (G * Uᴴ)‖ ≤ (N + 1) * (trace M).re := by
    intro N
    set K := 2 * (N + 1) with hKdef
    have hK : 0 < K := by omega
    set ζ := exp (2 * Real.pi * I / K) with hζ
    have hz0 : ζ ≠ 0 := exp_ne_zero _
    have hzn : ‖ζ‖ = 1 := (Complex.isPrimitiveRoot_exp K hK.ne').norm'_eq_one hK.ne'
    have hconj : conj ζ = ζ⁻¹ := by rw [inv_def, normSq_eq_norm_sq, hzn]; simp
    let Z : ℕ → Matrix n n ℂ := fun t => ∑ j ∈ range (N + 1), (ζ ^ (t * j)) • U ^ j
    have expZ : ∀ (X : Matrix n n ℂ) (t : ℕ), trace ((Z t)ᴴ * X * Z t)
        = ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), ζ ^ ((t : ℤ) * ((k : ℤ) - j)) * trace ((U ^ j)ᴴ * X * U ^ k) := by
      intro X t
      simp only [Z, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have e : star (ζ ^ (t * j)) * ζ ^ (t * k) = ζ ^ ((t : ℤ) * ((k : ℤ) - j)) := by
        rw [star_pow, ← starRingEnd_apply, hconj, ← _root_.zpow_natCast, ← _root_.zpow_natCast, _root_.inv_zpow', ← _root_.zpow_add₀ hz0]
        congr 1; push_cast; ring
      rw [← e]; ring
    have sumK : ∀ (X : Matrix n n ℂ) (r : ℤ), |r| ≤ 1 → ∑ t ∈ range K, ζ ^ ((t : ℤ) * r) * trace ((Z t)ᴴ * X * Z t)
        = ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), (if r + ((k : ℤ) - j) = 0 then (K : ℂ) else 0) * trace ((U ^ j)ᴴ * X * U ^ k) := by
      intro X r hr
      simp only [expZ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← root_sum hK (r + ((k : ℤ) - j)) (by
        have := mem_range.1 hj; have := mem_range.1 hk
        rw [abs_le] at hr; rw [abs_lt]; constructor <;> push_cast [hKdef] <;> omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← _root_.mul_assoc, ← _root_.zpow_add₀ hz0]
      congr 2; ring
    have pw : ∀ j : ℕ, U ^ j * (U ^ j)ᴴ = 1 := by
      intro j; rw [conjTranspose_pow]
      induction j with
      | zero => simp
      | succ j ih => rw [_root_.pow_succ, _root_.pow_succ', _root_.mul_assoc, ← _root_.mul_assoc U, hU, _root_.one_mul, ih]
    have sG : ∑ t ∈ range K, ζ ^ ((t : ℤ) * 1) * trace ((Z t)ᴴ * G * Z t) = K * (N * trace (G * Uᴴ)) := by
      rw [sumK G 1 (by norm_num), Finset.sum_range_succ']
      have z0 : ∑ k ∈ range (N + 1), (if (1 : ℤ) + ((k : ℤ) - ((0 : ℕ) : ℤ)) = 0 then (K : ℂ) else 0) * trace ((U ^ 0)ᴴ * G * U ^ k) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by push_cast; omega), MulZeroClass.zero_mul]
      rw [z0, _root_.add_zero]
      have : ∀ j ∈ range N, ∑ k ∈ range (N + 1), (if (1 : ℤ) + ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) = 0 then (K : ℂ) else 0) * trace ((U ^ (j + 1))ᴴ * G * U ^ k)
          = K * trace (G * Uᴴ) := by
        intro j hj
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left (by push_cast; ring)]
          congr 1
          rw [_root_.mul_assoc, trace_mul_comm, _root_.mul_assoc, _root_.pow_succ', conjTranspose_mul, ← _root_.mul_assoc (U ^ j), pw, _root_.one_mul]
        · intro k _ hk; rw [ite_eq_right (by push_cast; omega), MulZeroClass.zero_mul]
        · intro hh; exact absurd (mem_range.2 (by have := mem_range.1 hj; omega)) hh
      rw [Finset.sum_congr rfl this]
      simp; ring
    have sM : ∑ t ∈ range K, trace ((Z t)ᴴ * M * Z t) = K * ((N + 1) * trace M) := by
      have := sumK M 0 (by norm_num)
      simp only [MulZeroClass.mul_zero, _root_.zpow_zero, _root_.one_mul] at this
      rw [this]
      have : ∀ j ∈ range (N + 1), ∑ k ∈ range (N + 1), (if (0 : ℤ) + ((k : ℤ) - (j : ℤ)) = 0 then (K : ℂ) else 0) * trace ((U ^ j)ᴴ * M * U ^ k)
          = K * trace M := by
        intro j hj
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left (by ring)]
          congr 1
          rw [_root_.mul_assoc, trace_mul_comm, _root_.mul_assoc, pw, _root_.mul_one]
        · intro k _ hk; rw [ite_eq_right (by omega), MulZeroClass.zero_mul]
        · intro hh; exact absurd hj hh
      rw [Finset.sum_congr rfl this]
      simp; ring
    have le : ‖∑ t ∈ range K, ζ ^ ((t : ℤ) * 1) * trace ((Z t)ᴴ * G * Z t)‖ ≤ (∑ t ∈ range K, trace ((Z t)ᴴ * M * Z t)).re := by
      rw [re_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [norm_mul, _root_.norm_zpow, hzn, _root_.one_zpow, _root_.one_mul]
      exact trace_bound h _
    rw [sG, sM, norm_mul, norm_mul] at le
    have kp : (0 : ℝ) < K := by exact_mod_cast hK
    simp only [_root_.norm_natCast] at le
    have r : ((K : ℂ) * (((N : ℂ) + 1) * trace M)).re = K * ((N + 1) * (trace M).re) := by
      have : ((K : ℂ) * (((N : ℂ) + 1) * trace M)) = ((K * (N + 1) : ℝ) : ℂ) * trace M := by push_cast; ring
      rw [this, re_ofReal_mul]; ring
    rw [r] at le
    exact le_of_mul_le_mul_left le kp
  by_contra hc
  push Not at hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((trace M).re / (‖trace (G * Uᴴ)‖ - (trace M).re))
  rw [div_lt_iff₀ (by linarith)] at hN
  have := key N
  nlinarith
end trace

theorem exists_unitary {κ m : Type*} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m] (F₁ F₂ : Matrix κ m ℂ)
    (h : F₁ᴴ * F₁ = F₂ᴴ * F₂) : ∃ U : Matrix κ κ ℂ, U * Uᴴ = 1 ∧ F₂ = U * F₁ := by
  let T : Matrix κ m ℂ → (EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ κ) := fun F => Matrix.toEuclideanLin F
  have hin : ∀ (F : Matrix κ m ℂ) (v : EuclideanSpace ℂ m),
      inner ℂ (T F v) (T F v) = (Fᴴ * F) *ᵥ v.ofLp ⬝ᵥ star v.ofLp := by
    intro F v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (F *ᵥ v.ofLp) ⬝ᵥ star (F *ᵥ v.ofLp) = _
    rw [star_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  have hn : ∀ v, ‖T F₂ v‖ = ‖T F₁ v‖ := by
    intro v
    have e : inner ℂ (T F₂ v) (T F₂ v) = inner ℂ (T F₁ v) (T F₁ v) := by rw [hin, hin, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e' : ‖T F₂ v‖ ^ 2 = ‖T F₁ v‖ ^ 2 := by exact_mod_cast e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e'
  obtain ⟨g, hg⟩ := (T F₁).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have hg' : ∀ s : LinearMap.range (T F₁), T F₁ (g s) = s := fun s => by
    have := congrArg (fun φ => ((φ s : LinearMap.range (T F₁)) : EuclideanSpace ℂ κ)) hg
    simpa using this
  let L : LinearMap.range (T F₁) →ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
    { toLinearMap := (T F₂).comp g
      norm_map' := fun s => by
        change ‖T F₂ (g s)‖ = ‖s‖
        rw [hn, hg']; rfl }
  let e := L.extend
  have he : ∀ v, e (T F₁ v) = T F₂ v := by
    intro v
    have h1 : e (T F₁ v) = L ⟨T F₁ v, LinearMap.mem_range_self _ v⟩ :=
      L.extend_apply ⟨T F₁ v, LinearMap.mem_range_self _ v⟩
    rw [h1]
    change T F₂ (g _) = _
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hg']
    simp
  obtain ⟨U, hU⟩ : ∃ U : Matrix κ κ ℂ, ∀ v : EuclideanSpace ℂ κ, e v = WithLp.toLp 2 (U *ᵥ v.ofLp) := by
    refine ⟨Matrix.toEuclideanLin.symm e.toLinearMap, fun v => ?_⟩
    have h1 : Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm e.toLinearMap) = e.toLinearMap := LinearEquiv.apply_symm_apply _ _
    exact (congrArg (fun φ => φ v) h1).symm
  clear_value e
  refine ⟨U, ?_, ?_⟩
  · rw [mul_eq_one_comm]
    ext i j
    have h1 := e.inner_map_map (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
    rw [hU, hU, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [mulVec_single_one] at h1
    have h2 : (Uᴴ * U) i j = U.col j ⬝ᵥ star (U.col i) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h2]
    have h3 : U.col j ⬝ᵥ star (U.col i) = (Pi.single j 1 : κ → ℂ) ⬝ᵥ star (Pi.single i 1 : κ → ℂ) := h1
    rw [h3]
    rw [single_one_dotProduct, Pi.star_apply, Matrix.one_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, star_zero]
  · ext i j
    have h1 := he (WithLp.toLp 2 (Pi.single j 1))
    rw [hU] at h1
    have h2 := congrArg (fun w : EuclideanSpace ℂ κ => w.ofLp i) h1
    have h3 : (U *ᵥ (F₁ *ᵥ Pi.single j 1)) i = (F₂ *ᵥ Pi.single j 1) i := h2
    rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h3
    exact h3.symm
section ando
variable {m : Type*} [Fintype m] [DecidableEq m]

lemma qf_eq_trace (L : Matrix m m ℂ) (z : m → ℂ) : qf L z = trace (L * vecMulVec z (star z)) := by
  rw [qf, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma rep (φ : Matrix m m ℂ →ₗ[ℝ] ℝ) : ∃ G : Matrix m m ℂ, ∀ X, φ X = (trace (G * X)).re := by
  refine ⟨Matrix.of fun j i => (φ (Matrix.single i j 1) : ℂ) - I * φ (Matrix.single i j I), fun X => ?_⟩
  have h1 : X = ∑ i, ∑ j, ((X i j).re • Matrix.single i j (1 : ℂ) + (X i j).im • Matrix.single i j I) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_single, smul_single, ← single_add]
    congr 1
    simp [re_add_im]
  conv_lhs => rw [h1]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, trace, Matrix.diag, Matrix.mul_apply, re_sum, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [sub_re, sub_im, mul_re, mul_im]
  ring

lemma compact_psd {n : Type*} [Fintype n] [DecidableEq n] (R : ℝ) :
    IsCompact {P : Matrix n n ℂ | P.PosSemidef ∧ (trace P).re ≤ R} := by
  have e : {P : Matrix n n ℂ | P.PosSemidef ∧ (trace P).re ≤ R}
      = (fun F : Matrix n n ℂ => Fᴴ * F) '' {F | (trace (Fᴴ * F)).re ≤ R} := by
    ext P
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨F, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 h1)
      exact ⟨F, h2, rfl⟩
    · rintro ⟨F, h2, rfl⟩
      exact ⟨posSemidef_conjTranspose_mul_self F, h2⟩
  rw [e]
  refine IsCompact.image ?_ (by fun_prop)
  have big : IsCompact (Set.pi Set.univ fun _ : n => Set.pi Set.univ fun _ : n => Metric.closedBall (0 : ℂ) (Real.sqrt R)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine big.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) ?_
  intro (F : Matrix n n ℂ) hF
  have hF' : (trace (Fᴴ * F)).re ≤ R := hF
  have tr : (trace (Fᴴ * F)).re = ∑ j, ∑ i, ‖F i j‖ ^ 2 := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, re_sum, conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
  rw [tr] at hF'
  intro i _ j _
  rw [mem_closedBall_zero_iff]
  apply Real.le_sqrt_of_sq_le
  calc ‖F i j‖ ^ 2 ≤ ∑ i, ‖F i j‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖F i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    _ ≤ ∑ j, ∑ i, ‖F i j‖ ^ 2 := Finset.single_le_sum (f := fun j => ∑ i, ‖F i j‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ R := hF'

theorem ando {D N : Matrix m m ℂ} (hD : D.IsHermitian) (h : ∀ z, ‖qf N z‖ ≤ (qf D z).re) :
    ∃ Y : Matrix m m ℂ, Y.IsHermitian ∧ (fromBlocks (D + Y) N Nᴴ (D - Y)).PosSemidef := by
  have : LocallyConvexSpace ℝ (Matrix m m ℂ) := inferInstanceAs (LocallyConvexSpace ℝ (m → m → ℂ))
  let ψ : Matrix (m ⊕ m) (m ⊕ m) ℂ →ₗ[ℝ] Matrix m m ℂ × Matrix m m ℂ :=
    { toFun := fun P => (P.toBlocks₁₁ + P.toBlocks₂₂, P.toBlocks₁₂)
      map_add' := fun P Q => by ext <;> simp [toBlocks₁₁, toBlocks₂₂, toBlocks₁₂]; ring
      map_smul' := fun r P => by ext <;> simp [toBlocks₁₁, toBlocks₂₂, toBlocks₁₂] }
  have hψc : Continuous ψ := by
    change Continuous fun P : Matrix (m ⊕ m) (m ⊕ m) ℂ => (P.toBlocks₁₁ + P.toBlocks₂₂, P.toBlocks₁₂)
    refine Continuous.prodMk (Continuous.add ?_ ?_) ?_ <;>
      exact continuous_matrix fun i j => (continuous_id.matrix_elem _ _)
  have hψt : ∀ P, (trace P).re = (trace (ψ P).1).re := by
    intro P
    change _ = (trace (P.toBlocks₁₁ + P.toBlocks₂₂)).re
    simp [trace, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₂₂, Finset.sum_add_distrib]
  set R : ℝ := 2 * (trace D).re + 1 with hR
  have trD : 0 ≤ (trace D).re := by
    rw [trace, re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have := (norm_nonneg _).trans (h (Pi.single i 1))
    simpa [qf, mulVec_single_one, Pi.star_single, single_one_dotProduct] using this
  have Rpos : 0 < R := by linarith
  by_cases hin : ((2 : ℝ) • D, N) ∈ ψ '' {P | P.PosSemidef ∧ (trace P).re ≤ R}
  · obtain ⟨P, ⟨hP, -⟩, hψ⟩ := hin
    have h1 : P.toBlocks₁₁ + P.toBlocks₂₂ = (2 : ℝ) • D := congrArg Prod.fst hψ
    have h2 : P.toBlocks₁₂ = N := congrArg Prod.snd hψ
    have h3 : P.toBlocks₂₁ = Nᴴ := by
      rw [← h2]; ext i j
      exact (congrFun (congrFun hP.isHermitian (Sum.inr i)) (Sum.inl j)).symm
    have h11 : P.toBlocks₁₁.IsHermitian := by
      ext i j; exact congrFun (congrFun hP.isHermitian (Sum.inl i)) (Sum.inl j)
    refine ⟨P.toBlocks₁₁ - D, h11.sub hD, ?_⟩
    have e : fromBlocks (D + (P.toBlocks₁₁ - D)) N Nᴴ (D - (P.toBlocks₁₁ - D)) = P := by
      rw [← fromBlocks_toBlocks P, h2, h3]
      congr 1
      · simp
      · have : P.toBlocks₂₂ = (2 : ℝ) • D - P.toBlocks₁₁ := by rw [← h1]; abel
        rw [toBlocks_fromBlocks₁₁, this, two_smul]; abel
    rw [e]; exact hP
  exfalso
  have hC : IsCompact (ψ '' {P | P.PosSemidef ∧ (trace P).re ≤ R}) := (compact_psd R).image hψc
  have hcv : Convex ℝ (ψ '' {P | P.PosSemidef ∧ (trace P).re ≤ R}) := by
    apply Convex.linear_image
    rintro P ⟨hP, hPt⟩ Q ⟨hQ, hQt⟩ a b ha hb hab
    refine ⟨(hP.smul ha).add (hQ.smul hb), ?_⟩
    simp only [trace_add, trace_smul, add_re, real_smul, re_ofReal_mul]
    nlinarith
  obtain ⟨f, u, hfx, hfC⟩ := geometric_hahn_banach_point_closed hcv hC.isClosed hin
  have u0 : u < 0 := by
    have := hfC (ψ 0) ⟨0, ⟨PosSemidef.zero, by simpa using Rpos.le⟩, rfl⟩
    simpa using this
  
  let φ : Matrix m m ℂ × Matrix m m ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun x => f x - u / R * (trace x.1).re
      map_add' := fun x y => by simp [mul_add]; ring
      map_smul' := fun r x => by simp; ring }
  have φP : ∀ P : Matrix (m ⊕ m) (m ⊕ m) ℂ, P.PosSemidef → 0 ≤ φ (ψ P) := by
    intro P hP
    change 0 ≤ f (ψ P) - u / R * (trace (ψ P).1).re
    rw [← hψt]
    have t0 : 0 ≤ (trace P).re := (Complex.le_def.1 hP.trace_nonneg).1
    have scale : ∀ s : ℝ, 0 ≤ s → s * (trace P).re ≤ R → u < s * f (ψ P) := by
      intro s hs hsR
      have := hfC (ψ (s • P)) ⟨s • P, ⟨hP.smul hs, by simpa using hsR⟩, rfl⟩
      simpa using this
    rcases t0.eq_or_lt with ht | ht
    · rw [← ht, mul_zero, sub_zero]
      by_contra hneg
      push Not at hneg
      have := scale (u / f (ψ P)) (div_nonneg_of_nonpos u0.le hneg.le) (by rw [← ht, mul_zero]; exact Rpos.le)
      rw [div_mul_cancel₀ _ hneg.ne] at this
      exact lt_irrefl _ this
    · have := scale (R / (trace P).re) (by positivity) (by rw [div_mul_cancel₀ _ ht.ne'])
      rw [div_mul_eq_mul_div, lt_div_iff₀ ht] at this
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ Rpos]
      linarith
  have φx : φ ((2 : ℝ) • D, N) < 0 := by
    change f ((2 : ℝ) • D, N) - u / R * (trace ((2 : ℝ) • D)).re < 0
    have e : (trace ((2 : ℝ) • D)).re = R - 1 := by simp [hR]
    rw [e]
    have : u / R * (R - 1) = u - u / R := by field_simp
    have hneg : u / R < 0 := div_neg_of_neg_of_pos u0 Rpos
    linarith
  obtain ⟨Λ₀, hΛ⟩ := rep (φ.comp (LinearMap.inl ℝ _ _))
  obtain ⟨Γ, hΓ⟩ := rep (φ.comp (LinearMap.inr ℝ _ _))
  have split : ∀ X Q, φ (X, Q) = (trace (Λ₀ * X)).re + (trace (Γ * Q)).re := by
    intro X Q
    rw [← hΛ, ← hΓ]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add]
    simp
  set Λ : Matrix m m ℂ := (1 / 2 : ℂ) • (Λ₀ + Λ₀ᴴ) with hΛd
  have reΛ : ∀ X : Matrix m m ℂ, X.IsHermitian → (trace (Λ * X)).re = (trace (Λ₀ * X)).re := by
    intro X hX
    have e : trace (Λ₀ᴴ * X) = star (trace (Λ₀ * X)) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hX.eq, trace_mul_comm]
    rw [hΛd, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, e, smul_eq_mul]
    simp [mul_re]
    ring
  have ΛH : Λᴴ = Λ := by
    rw [hΛd, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Λ₀ᴴ]
    simp
  have hvv : ∀ a b : m → ℂ, 0 ≤ (qf Λ a).re + (qf Λ b).re + (star b ⬝ᵥ Γ *ᵥ a).re := by
    intro a b
    have hp := φP _ (posSemidef_vecMulVec_self_star (Sum.elim a b))
    have e : ψ (vecMulVec (Sum.elim a b) (star (Sum.elim a b))) = (vecMulVec a (star a) + vecMulVec b (star b), vecMulVec a (star b)) := by
      change ((_ : Matrix m m ℂ), (_ : Matrix m m ℂ)) = _
      congr 1
    rw [e, split, Matrix.mul_add, trace_add, add_re, ← reΛ _ (posSemidef_vecMulVec_self_star a).isHermitian,
      ← reΛ _ (posSemidef_vecMulVec_self_star b).isHermitian, ← qf_eq_trace, ← qf_eq_trace, mul_vecMulVec,
      trace_vecMulVec, dotProduct_comm] at hp
    exact hp
  have hT : (fromBlocks Λ ((1 / 2 : ℂ) • Γᴴ) ((1 / 2 : ℂ) • Γ) Λ).PosSemidef := by
    have hH : (fromBlocks Λ ((1 / 2 : ℂ) • Γᴴ) ((1 / 2 : ℂ) • Γ) Λ).IsHermitian := by
      rw [IsHermitian, fromBlocks_conjTranspose, ΛH]
      congr 1 <;> simp
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · have := hvv (x ∘ Sum.inl) (x ∘ Sum.inr)
      have e1 : star (x ∘ Sum.inl) ⬝ᵥ Γᴴ *ᵥ (x ∘ Sum.inr) = star (star (x ∘ Sum.inr) ⬝ᵥ Γ *ᵥ (x ∘ Sum.inl)) := by
        rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
      have e2 : star x ⬝ᵥ fromBlocks Λ ((1 / 2 : ℂ) • Γᴴ) ((1 / 2 : ℂ) • Γ) Λ *ᵥ x
          = qf Λ (x ∘ Sum.inl) + (1 / 2 : ℂ) * star (star (x ∘ Sum.inr) ⬝ᵥ Γ *ᵥ (x ∘ Sum.inl))
            + ((1 / 2 : ℂ) * (star (x ∘ Sum.inr) ⬝ᵥ Γ *ᵥ (x ∘ Sum.inl)) + qf Λ (x ∘ Sum.inr)) := by
        rw [← e1, fromBlocks_mulVec]
        conv_lhs => rw [show star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) by ext (i | i) <;> rfl]
        rw [sumElim_dotProduct_sumElim]
        simp only [dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, qf]
      rw [e2]
      simp [mul_re] at this ⊢
      linarith
    · exact (hH.im_star_dotProduct_mulVec_self x).symm
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hT)
  rw [star_eq_conjTranspose, ← fromCols_toCols F, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols] at hF
  obtain ⟨f11, -, f21, f22⟩ := fromBlocks_inj.1 hF
  set F₁ := F.toCols₁
  set F₂ := F.toCols₂
  obtain ⟨U, hU, hU2⟩ := exists_unitary F₁ F₂ (f11.symm.trans f22)
  have bound := unitary_trace (G := F₁ * N * F₁ᴴ) (M := F₁ * D * F₁ᴴ) hU (by
    intro z
    have e : ∀ X : Matrix m m ℂ, star z ⬝ᵥ (F₁ * X * F₁ᴴ) *ᵥ z = qf X (F₁ᴴ *ᵥ z) := by
      intro X
      rw [qf, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [e, e]
    exact h _)
  have t1 : trace (Λ * D) = trace (F₁ * D * F₁ᴴ) := by
    rw [f11, trace_mul_comm (F₁ * D), Matrix.mul_assoc]
  have t2 : trace (Γ * N) = 2 * trace (F₁ * N * F₁ᴴ * Uᴴ) := by
    have e : Γ = (2 : ℂ) • (F₂ᴴ * F₁) := by rw [← f21, smul_smul]; norm_num
    rw [e, hU2, conjTranspose_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc (F₁ * N), trace_mul_comm (F₁ * N), Matrix.mul_assoc]
  rw [split, ← reΛ _ (by rw [IsHermitian, conjTranspose_smul, hD.eq]; simp)] at φx
  have e3 : (trace (Λ * (2 : ℝ) • D)).re = 2 * (trace (Λ * D)).re := by
    rw [Matrix.mul_smul, trace_smul]; simp
  rw [e3, t1, t2] at φx
  have e4 : (2 * trace (F₁ * N * F₁ᴴ * Uᴴ)).re = 2 * (trace (F₁ * N * F₁ᴴ * Uᴴ)).re := by simp
  rw [e4] at φx
  have := (abs_le.1 ((abs_re_le_norm _).trans bound)).1
  linarith
end ando

section final
variable {m : Type*} [Fintype m] [DecidableEq m]

lemma IsSOS.smul {f : (m → ℂ) → ℝ} (hf : IsSOS f) {c : ℝ} (hc : 0 ≤ c) : IsSOS fun z => c * f z := by
  obtain ⟨n, q, hq⟩ := hf
  refine ⟨n, fun i => Real.sqrt c • q i, fun z => ?_⟩
  simp only [hq, Finset.mul_sum, _root_.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc]

theorem sos_disc {D N : Matrix m m ℂ} (hD : D.IsHermitian) (h : ∀ z, ‖qf N z‖ ≤ (qf D z).re) :
    IsSOS fun z => (qf D z).re ^ 2 - normSq (qf N z) := by
  obtain ⟨Y, hY, hP⟩ := ando hD h
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hP)
  rw [star_eq_conjTranspose, ← fromCols_toCols F, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols] at hF
  obtain ⟨f11, f12, -, f22⟩ := fromBlocks_inj.1 hF
  set A := F.toCols₁
  set B := F.toCols₂
  have gram : ∀ (P Q : Matrix (m ⊕ m) m ℂ) z, qf (Pᴴ * Q) z = ∑ i, conj ((P *ᵥ z) i) * (Q *ᵥ z) i := by
    intro P Q z
    rw [qf, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rfl
  have nsq : ∀ (P : Matrix (m ⊕ m) m ℂ) z, (qf (Pᴴ * P) z).re = ∑ i, normSq ((P *ᵥ z) i) := by
    intro P z
    rw [gram, re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← normSq_eq_conj_mul_self, ofReal_re]
  have a1 : ∀ z, (qf D z).re + (qf Y z).re = ∑ i, normSq ((A *ᵥ z) i) := by
    intro z; rw [← nsq, ← f11]; simp [qf, add_mulVec, dotProduct_add]
  have a2 : ∀ z, (qf D z).re - (qf Y z).re = ∑ i, normSq ((B *ᵥ z) i) := by
    intro z; rw [← nsq, ← f22]; simp [qf, sub_mulVec, dotProduct_sub]
  let q : QuadraticForm ℝ (m → ℂ) := ∑ i, (reConjMul (row A i) (row A i) - reConjMul (row B i) (row B i))
  have hq : ∀ z, q z = ∑ i, normSq ((A *ᵥ z) i) - ∑ i, normSq ((B *ᵥ z) i) := by
    intro z
    simp only [q, _root_.sum_apply, _root_.sub_apply, reConjMul_apply, row_apply, ← normSq_eq_conj_mul_self, ofReal_re, Finset.sum_sub_distrib]
  have s1 := (isSOS_sq q).smul (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have s2 : IsSOS fun z : m → ℂ => ∑ i, ∑ j, normSq (row A i z * row B j z - row A j z * row B i z) :=
    IsSOS.sum _ _ fun i _ => IsSOS.sum _ _ fun j _ => isSOS_normSq_sub _ _ _ _
  have s3 := s2.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  obtain ⟨n, p, hp⟩ := s1.add s3
  refine ⟨n, p, fun z => ?_⟩
  rw [← hp z]
  simp only [hq]
  have l := lagrange (A *ᵥ z) (B *ᵥ z)
  have f12' : qf N z = ∑ i, conj ((A *ᵥ z) i) * (B *ᵥ z) i := by rw [← gram, ← f12]
  simp only [row_apply]
  rw [f12']
  have e1 := a1 z
  have e2 := a2 z
  have e3 : (qf D z).re = (∑ i, normSq ((A *ᵥ z) i) + ∑ i, normSq ((B *ᵥ z) i)) / 2 := by linarith
  rw [e3]
  linarith [l]

lemma psd_forms {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (R : QuadraticForm ℝ V) (h : ∀ x, 0 ≤ R x) :
    ∃ (n : ℕ) (φ : Fin n → V →ₗ[ℝ] ℝ), ∀ x, R x = ∑ i, φ i x ^ 2 := by
  obtain ⟨w, ⟨e⟩⟩ := R.equivalent_weightedSumSquares
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    have h1 := h (e.symm (Pi.single i 1))
    rw [← e.map_app, QuadraticMap.IsometryEquiv.apply_symm_apply, QuadraticMap.weightedSumSquares_apply,
      Finset.sum_eq_single i (by intro j _ hj; simp [Pi.single_eq_of_ne hj]) (by simp)] at h1
    simpa using h1
  refine ⟨_, fun i => Real.sqrt (w i) • (LinearMap.proj i).comp e.toLinearEquiv.toLinearMap, fun x => ?_⟩
  rw [← e.map_app, QuadraticMap.weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Real.sqrt (w i) • (LinearMap.proj i).comp e.toLinearEquiv.toLinearMap) x = Real.sqrt (w i) * e x i := rfl
  rw [this, mul_pow, Real.sq_sqrt (hw i), smul_eq_mul, sq]

noncomputable def onP (φ : Matrix m m ℂ →ₗ[ℝ] ℝ) : QuadraticForm ℝ (m → ℂ) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ ℝ (fun x y => φ (vecMulVec x (star y)))
      (fun a b c => by rw [add_vecMulVec, map_add]) (fun r a b => by rw [smul_vecMulVec, map_smul])
      (fun a b c => by rw [star_add, vecMulVec_add, map_add]) (fun r a b => by rw [star_smul, star_trivial, vecMulVec_smul, map_smul]))

lemma onP_apply (φ : Matrix m m ℂ →ₗ[ℝ] ℝ) (z : m → ℂ) : onP φ z = φ (vecMulVec z (star z)) := rfl

lemma herm_rep (φ : Matrix m m ℂ →ₗ[ℝ] ℝ) : ∃ H : Matrix m m ℂ, H.IsHermitian ∧ ∀ z, qf H z = (φ (vecMulVec z (star z)) : ℂ) := by
  obtain ⟨G, hG⟩ := rep φ
  refine ⟨(1 / 2 : ℂ) • (G + Gᴴ), ?_, fun z => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Gᴴ]; simp
  · have e : qf Gᴴ z = conj (qf G z) := by
      rw [qf, qf, starRingEnd_apply, star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
    have e2 : qf ((1 / 2 : ℂ) • (G + Gᴴ)) z = (1 / 2 : ℂ) * (qf G z + qf Gᴴ z) := by
      simp only [qf, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [e2, e, add_conj, hG, ← qf_eq_trace]; push_cast; ring

theorem sos_of_axis (Φ : QuadraticForm ℝ (Matrix m m ℂ)) (d h₁ h₂ : Matrix m m ℂ →ₗ[ℝ] ℝ)
    (hP : ∀ X : Matrix m m ℂ, X.IsHermitian → 0 ≤ Φ X + h₁ X ^ 2 + h₂ X ^ 2 - d X ^ 2)
    (hd0 : ∀ z : m → ℂ, 0 ≤ d (vecMulVec z (star z)))
    (hd : ∀ z : m → ℂ, h₁ (vecMulVec z (star z)) ^ 2 + h₂ (vecMulVec z (star z)) ^ 2 ≤ d (vecMulVec z (star z)) ^ 2) :
    IsSOS fun z => Φ (vecMulVec z (star z)) := by
  let sym : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ :=
    { toFun := fun X => (1 / 2 : ℝ) • (X + Xᴴ)
      map_add' := fun X Y => by rw [conjTranspose_add]; module
      map_smul' := fun r X => by rw [conjTranspose_smul, star_trivial, RingHom.id_apply]; module }
  have symH : ∀ X, (sym X).IsHermitian := fun X => by
    change ((1 / 2 : ℝ) • (X + Xᴴ))ᴴ = (1 / 2 : ℝ) • (X + Xᴴ)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, star_trivial, add_comm]
  have symP : ∀ z : m → ℂ, sym (vecMulVec z (star z)) = vecMulVec z (star z) := fun z => by
    change (1 / 2 : ℝ) • (vecMulVec z (star z) + (vecMulVec z (star z))ᴴ) = _
    rw [(posSemidef_vecMulVec_self_star z).isHermitian.eq]; module
  let sq : (Matrix m m ℂ →ₗ[ℝ] ℝ) → QuadraticForm ℝ (Matrix m m ℂ) := fun φ => QuadraticMap.sq.comp φ
  have hsq : ∀ φ X, sq φ X = φ X ^ 2 := fun φ X => by
    change QuadraticMap.sq (φ X) = _
    rw [QuadraticMap.sq_apply, pow_two]
  let R : QuadraticForm ℝ (Matrix m m ℂ) := (Φ + sq h₁ + sq h₂ - sq d).comp sym
  have hR : ∀ X, R X = Φ (sym X) + h₁ (sym X) ^ 2 + h₂ (sym X) ^ 2 - d (sym X) ^ 2 := fun X => by
    change (Φ + sq h₁ + sq h₂ - sq d) (sym X) = _
    simp only [_root_.sub_apply, _root_.add_apply, hsq]
  obtain ⟨n, φ, hφ⟩ := psd_forms R fun X => by rw [hR]; exact hP _ (symH X)
  obtain ⟨D, hD, hDz⟩ := herm_rep d
  obtain ⟨H₁, -, h1z⟩ := herm_rep h₁
  obtain ⟨H₂, -, h2z⟩ := herm_rep h₂
  have hN : ∀ z, qf (H₁ + I • H₂) z = (h₁ (vecMulVec z (star z)) : ℂ) + I * (h₂ (vecMulVec z (star z)) : ℂ) := fun z => by
    rw [← h1z, ← h2z]; simp only [qf, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hNs : ∀ z, normSq (qf (H₁ + I • H₂) z) = h₁ (vecMulVec z (star z)) ^ 2 + h₂ (vecMulVec z (star z)) ^ 2 := fun z => by
    rw [hN, normSq_apply]; simp; ring
  have core := sos_disc (D := D) (N := H₁ + I • H₂) hD fun z => by
    rw [hDz, ofReal_re, ← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq, hNs]
    exact Real.sqrt_le_iff.2 ⟨hd0 z, hd z⟩
  have first : IsSOS fun z : m → ℂ => ∑ i, onP (φ i) z ^ 2 := IsSOS.sum _ _ fun i _ => isSOS_sq _
  obtain ⟨k, p, hp⟩ := first.add core
  refine ⟨k, p, fun z => ?_⟩
  rw [← hp z]
  have e := hφ (vecMulVec z (star z))
  rw [hR, symP] at e
  simp only [onP_apply]
  rw [← e, hDz, ofReal_re, hNs]
  ring
end final

section tangent
variable {m : Type*} [Fintype m] [DecidableEq m]

lemma cs_herm (P : LinearMap.BilinForm ℝ (Matrix m m ℂ)) (hs : ∀ X Y, P X Y = P Y X)
    (h0 : ∀ X : Matrix m m ℂ, X.IsHermitian → 0 ≤ P X X) {A X : Matrix m m ℂ} (hA : A.IsHermitian) (hX : X.IsHermitian) :
    P A X ^ 2 ≤ P A A * P X X := by
  have h := discrim_le_zero (a := P A A) (b := 2 * P A X) (c := P X X) (by
    intro r
    have h1 := h0 (r • A + X) (by
      rw [IsHermitian, conjTranspose_add, conjTranspose_smul, hA.eq, hX.eq, star_trivial])
    have e : P (r • A + X) (r • A + X) = P A A * (r * r) + 2 * P A X * r + P X X := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs X A]; ring
    rwa [e] at h1)
  unfold discrim at h
  nlinarith

theorem sos_of_tangent (P : LinearMap.BilinForm ℝ (Matrix m m ℂ)) (hs : ∀ X Y, P X Y = P Y X)
    (h0 : ∀ X : Matrix m m ℂ, X.IsHermitian → 0 ≤ P X X) (h₁ h₂ : Matrix m m ℂ →ₗ[ℝ] ℝ) {A₀ : Matrix m m ℂ}
    (hA : A₀.IsHermitian) {ℓ : ℝ} (hℓ : ℓ < 0) (ha : 0 < P A₀ A₀) (β : (m → ℂ) → ℝ) (hβ : ∀ z, z ≠ 0 → 0 < β z)
    (ht : ∀ z, z ≠ 0 → h₁ ((β z)⁻¹ • vecMulVec z (star z)) ^ 2 + h₂ ((β z)⁻¹ • vecMulVec z (star z)) ^ 2
      - 2 * P A₀ ((β z)⁻¹ • vecMulVec z (star z)) + P A₀ A₀ ≤ ℓ) :
    IsSOS fun z => P (vecMulVec z (star z)) (vecMulVec z (star z)) - h₁ (vecMulVec z (star z)) ^ 2 - h₂ (vecMulVec z (star z)) ^ 2 := by
  set s := Real.sqrt (P A₀ A₀) with hsd
  have sp : 0 < s := Real.sqrt_pos.2 ha
  have s2 : s ^ 2 = P A₀ A₀ := Real.sq_sqrt ha.le
  let d : Matrix m m ℂ →ₗ[ℝ] ℝ := s⁻¹ • P A₀
  have hd : ∀ X, d X = s⁻¹ * P A₀ X := fun X => rfl
  let sq : (Matrix m m ℂ →ₗ[ℝ] ℝ) → QuadraticForm ℝ (Matrix m m ℂ) := fun φ => QuadraticMap.sq.comp φ
  have hsq : ∀ φ X, sq φ X = φ X ^ 2 := fun φ X => by
    change QuadraticMap.sq (φ X) = _
    rw [QuadraticMap.sq_apply, pow_two]
  let Φ : QuadraticForm ℝ (Matrix m m ℂ) := P.toQuadraticMap - sq h₁ - sq h₂
  have hΦ : ∀ X, Φ X = P X X - h₁ X ^ 2 - h₂ X ^ 2 := fun X => by
    simp only [Φ, _root_.sub_apply, hsq, LinearMap.BilinMap.toQuadraticMap_apply]
  have scal : ∀ z, z ≠ 0 → 0 < d (vecMulVec z (star z)) ∧
      h₁ (vecMulVec z (star z)) ^ 2 + h₂ (vecMulVec z (star z)) ^ 2 ≤ d (vecMulVec z (star z)) ^ 2 := by
    intro z hz
    have b := hβ z hz
    have t := ht z hz
    simp only [map_smul, smul_eq_mul] at t
    set c := (β z)⁻¹ with hc
    have cp : 0 < c := inv_pos.2 b
    set x := P A₀ (vecMulVec z (star z)) with hx
    set y₁ := h₁ (vecMulVec z (star z))
    set y₂ := h₂ (vecMulVec z (star z))
    have dx : d (vecMulVec z (star z)) = s⁻¹ * x := rfl
    have xe : x = s * (s⁻¹ * x) := by field_simp
    set e := s⁻¹ * x with he
    rw [dx]
    rw [← s2, xe] at t
    have pos : 0 < c * e := by
      have : 0 < 2 * s * (c * e) := by nlinarith [sq_nonneg (c * y₁), sq_nonneg (c * y₂), sq_nonneg s]
      exact pos_of_mul_pos_right this (by positivity)
    refine ⟨pos_of_mul_pos_right pos cp.le, ?_⟩
    have : c ^ 2 * (y₁ ^ 2 + y₂ ^ 2) ≤ c ^ 2 * e ^ 2 := by nlinarith [sq_nonneg (c * e - s)]
    exact le_of_mul_le_mul_left this (by positivity)
  have z0 : vecMulVec (0 : m → ℂ) (star (0 : m → ℂ)) = 0 := by ext; simp [vecMulVec_apply]
  have main := sos_of_axis Φ d h₁ h₂ (fun X hX => by
      have cs := cs_herm P hs h0 hA hX
      rw [hΦ, hd, mul_pow, inv_pow, s2]
      have : (P A₀ A₀)⁻¹ * P A₀ X ^ 2 ≤ P X X := by
        rw [inv_mul_le_iff₀ ha]; exact cs
      linarith)
    (fun z => by
      by_cases hz : z = 0
      · rw [hz, z0, map_zero]
      · exact (scal z hz).1.le)
    (fun z => by
      by_cases hz : z = 0
      · rw [hz, z0]; simp
      · exact (scal z hz).2)
  obtain ⟨n, q, hq⟩ := main
  exact ⟨n, q, fun z => by rw [← hq z]; simp only [hΦ]⟩

noncomputable def bigPhi (W : Matrix (m × m) (m × m) ℂ) (X Y : Matrix m m ℂ) : ℝ := (trace (W * kroneckerMap (· * ·) X Y)).re

theorem quartic_sos (W : Matrix (m × m) (m × m) ℂ) (P : LinearMap.BilinForm ℝ (Matrix m m ℂ)) (hs : ∀ X Y, P X Y = P Y X)
    (h0 : ∀ X : Matrix m m ℂ, X.IsHermitian → 0 ≤ P X X) (h₁ h₂ : Matrix m m ℂ →ₗ[ℝ] ℝ)
    (hW : ∀ X : Matrix m m ℂ, X.IsHermitian → bigPhi W X X = P X X - h₁ X ^ 2 - h₂ X ^ 2) {A₀ : Matrix m m ℂ}
    (hA : A₀.IsHermitian) {ℓ : ℝ} (hℓ : ℓ < 0) (ha : 0 < P A₀ A₀) (β : (m → ℂ) → ℝ) (hβ : ∀ z, z ≠ 0 → 0 < β z)
    (ht : ∀ z, z ≠ 0 → h₁ ((β z)⁻¹ • vecMulVec z (star z)) ^ 2 + h₂ ((β z)⁻¹ • vecMulVec z (star z)) ^ 2
      - 2 * P A₀ ((β z)⁻¹ • vecMulVec z (star z)) + P A₀ A₀ ≤ ℓ) : IsSOS (quartic W) := by
  obtain ⟨n, q, hq⟩ := sos_of_tangent P hs h0 h₁ h₂ hA hℓ ha β hβ ht
  refine ⟨n, q, fun z => ?_⟩
  have e := hW _ (posSemidef_vecMulVec_self_star z).isHermitian
  rw [← hq z, ← pairB_self, pairB_eq_trace]
  exact e
end tangent

section rows
variable {ι : Type*} [Fintype ι]

lemma row_identity (p t : ι → ℝ) (b : ι → ι → ℝ) (c : ℝ) (hs : ∀ i j, b i j = b j i) (hc : ∀ i, ∑ j, p j * b i j = c) :
    ∑ i, ∑ j, p i * p j * b i j * (t i * t j) + c * ∑ i, p i * t i ^ 2 = (∑ i, ∑ j, p i * p j * b i j * (t i + t j) ^ 2) / 2 := by
  have h1 : ∑ i, ∑ j, p i * p j * b i j * t i ^ 2 = c * ∑ i, p i * t i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, p i * p j * b i j * t j ^ 2 = c * ∑ i, p i * t i ^ 2 := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  have h3 : ∑ i, ∑ j, p i * p j * b i j * (t i + t j) ^ 2
      = ∑ i, ∑ j, p i * p j * b i j * t i ^ 2 + 2 * ∑ i, ∑ j, p i * p j * b i j * (t i * t j) + ∑ i, ∑ j, p i * p j * b i j * t j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h1, h2]; ring

theorem row_convex {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (C : ConvexCone ℝ V) (h0 : (0 : V) ∈ C) (K : ℝ) (hK : 0 < K + 1) (hC0 : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ B u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, 2 * B u v ≤ K * (B u u + B v v))
    (p t : ι → ℝ) (X : ι → V) (c : ℝ) (hp : ∀ i, 0 ≤ p i) (hX : ∀ i, X i ∈ C) (hc : ∀ i, ∑ j, p j * B (X i) (X j) = c) (hκ : 1 ≤ K) :
    -((K - 1) / (K + 1) * c * ∑ i, p i * t i ^ 2) ≤ B (∑ i, (p i * t i) • X i) (∑ i, (p i * t i) • X i) := by
  have cone : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → ∑ i, s i • X i ∈ C := by
    intro s hs
    refine Finset.sum_induction _ (· ∈ C) (fun a b ha hb => C.add_mem ha hb) h0 fun i _ => ?_
    rcases (hs i).eq_or_lt with h | h
    · rw [← h, zero_smul]; exact h0
    · exact C.smul_mem h (hX i)
  set U := ∑ i, (p i * max (t i) 0) • X i with hU
  set Vv := ∑ i, (p i * max (-t i) 0) • X i with hV
  have mU : U ∈ C := cone _ fun i => mul_nonneg (hp i) (le_max_right _ _)
  have mV : Vv ∈ C := cone _ fun i => mul_nonneg (hp i) (le_max_right _ _)
  have dif : ∑ i, (p i * t i) • X i = U - Vv := by
    rw [hU, hV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, ← mul_sub]
    congr 2
    rcases le_total 0 (t i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have add : ∑ i, (p i * |t i|) • X i = U + Vv := by
    rw [hU, hV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, ← mul_add]
    congr 2
    rcases le_total 0 (t i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have exp : ∀ s : ι → ℝ, B (∑ i, (p i * s i) • X i) (∑ i, (p i * s i) • X i) = ∑ i, ∑ j, p i * p j * B (X i) (X j) * (s i * s j) := by
    intro s
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB (X j) (X i)]; ring
  have up : B (U + Vv) (U + Vv) ≤ c * ∑ i, p i * t i ^ 2 := by
    rw [← add, exp]
    have e := row_identity p (fun i => |t i|) (fun i j => B (X i) (X j)) (-c) (fun i j => hB _ _)
    have e2 := row_identity p (fun i => |t i|) (fun i j => B (X i) (X j)) c (fun i j => hB _ _) hc
    have nn : 0 ≤ ∑ i, ∑ j, p i * p j * B (X i) (X j) * (|t i| - |t j|) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hC0 _ (hX i) _ (hX j))) (sq_nonneg _)
    have e3 : ∑ i, ∑ j, p i * p j * B (X i) (X j) * (|t i| - |t j|) ^ 2
        = ∑ i, ∑ j, p i * p j * B (X i) (X j) * (|t i| + |t j|) ^ 2 - 4 * ∑ i, ∑ j, p i * p j * B (X i) (X j) * (|t i| * |t j|) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [sq_abs] at e2
    linarith
  have key : 0 ≤ B (U - Vv) (U - Vv) + (K - 1) / (K + 1) * B (U + Vv) (U + Vv) := by
    have h1 := hC U mU Vv mV
    have e : B (U - Vv) (U - Vv) + (K - 1) / (K + 1) * B (U + Vv) (U + Vv)
        = 2 / (K + 1) * (K * (B U U + B Vv Vv) - 2 * B U Vv) := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hB Vv U]
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)
  rw [dif]
  have : (K - 1) / (K + 1) * B (U + Vv) (U + Vv) ≤ (K - 1) / (K + 1) * (c * ∑ i, p i * t i ^ 2) :=
    mul_le_mul_of_nonneg_left up (div_nonneg (by linarith) hK.le)
  linarith
end rows
end AxisTheory

#print axioms AxisTheory.pair_bound
#print axioms AxisTheory.quartic_nonneg
#print axioms AxisTheory.row_convex

#print axioms AxisTheory.unitary_trace
#print axioms AxisTheory.exists_unitary
#print axioms AxisTheory.ando
#print axioms AxisTheory.sos_disc
#print axioms AxisTheory.sos_of_axis
#print axioms AxisTheory.sos_of_tangent
#print axioms AxisTheory.quartic_sos
