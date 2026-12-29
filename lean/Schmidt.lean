import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

section PartB1

open Finset
namespace SchmidtTheory

def SchmidtLE {m : ℕ} (k : ℕ) (S : Fin m × Fin m → Fin m × Fin m → ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Matrix (Fin m) (Fin m) ℂ), (∀ a, 0 ≤ c a) ∧ (∀ a, (A a).rank ≤ k) ∧
    ∀ p q, S p q = ∑ a, (c a : ℂ) * (A a p.1 p.2 * star (A a q.1 q.2))

def g : Fin 6 → Fin 6 → ℝ :=
  ![![0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1]]

noncomputable def S (t : ℝ) (p q : Fin 6 × Fin 6) : ℂ :=
  (if p.1.val + p.2.val = q.1.val + q.2.val then
    ((46 * (Nat.factorial (p.1.val + p.2.val) : ℝ) * (Nat.factorial (10 - (p.1.val + p.2.val)) : ℝ) : ℝ) : ℂ) else 0)
    + ((28800 * t * (g p.1 p.2 * g q.1 q.2) : ℝ) : ℂ)

lemma factor {m k : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (h : M.rank ≤ k) :
    ∃ (B : Matrix (Fin m) (Fin k) ℂ) (C : Matrix (Fin k) (Fin m) ℂ), M = B * C := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  let b : Module.Basis (Fin M.rank) ℂ (LinearMap.range M.mulVecLin) := Module.finBasis ℂ _
  let v : Fin m → LinearMap.range M.mulVecLin := fun j => ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun i => Fin.addCases (fun a => (b a : Fin m → ℂ) i) (fun _ => 0),
    Matrix.of fun a j => Fin.addCases (motive := fun _ => ℂ) (fun a => b.repr (v j) a) (fun _ => 0) a, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero, sum_const_zero, add_zero]
  have h1 := congrArg (fun w : LinearMap.range M.mulVecLin => (w : Fin m → ℂ) i) (b.sum_repr (v j))
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (v j : Fin m → ℂ) i = M i j := by simp [v]
  rw [← h2, ← h1]
  exact sum_congr rfl fun a _ => mul_comm _ _

lemma S_diff (t : ℝ) (p p' q : Fin 6 × Fin 6) (h : p.1.val + p.2.val = p'.1.val + p'.2.val) :
    S t p q - S t p' q = ((28800 * t * ((g p.1 p.2 - g p'.1 p'.2) * g q.1 q.2) : ℝ) : ℂ) := by
  unfold S; rw [h]; push_cast; ring

lemma rel (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (A : Fin n → Matrix (Fin 6) (Fin 6) ℂ) (hc : ∀ a, 0 ≤ c a)
    (hS : ∀ p q, S t p q = ∑ a, (c a : ℂ) * (A a p.1 p.2 * star (A a q.1 q.2))) (a : Fin n) (ha : 0 < c a)
    (p p' : Fin 6 × Fin 6) (h : p.1.val + p.2.val = p'.1.val + p'.2.val) :
    A a p.1 p.2 = A a p'.1 p'.2 + ((g p.1 p.2 - g p'.1 p'.2 : ℝ) : ℂ) * (A a 1 1 - A a 0 2) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = g p.1 p.2 - g p'.1 p'.2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℂ, ∀ a, z a = A a p.1 p.2 - A a p'.1 p'.2 - (d : ℂ) * (A a 1 1 - A a 0 2) :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ q : Fin 6 × Fin 6, ∑ a, (c a : ℂ) * (z a * star (A a q.1 q.2)) = 0 := by
    intro q
    have e : ∑ a, (c a : ℂ) * (z a * star (A a q.1 q.2))
        = (S t p q - S t p' q) - (d : ℂ) * (S t (1, 1) q - S t (0, 2) q) := by
      rw [hS, hS, hS, hS, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by rw [hz]; ring
    rw [e, S_diff t p p' q h, S_diff t (1, 1) (0, 2) q (by decide), ← hd]
    have : g (1, 1).1 (1, 1).2 - g (0, 2).1 (0, 2).2 = 1 := by simp [g]
    rw [this]; push_cast; ring
  have tot : ∑ a, (c a : ℂ) * (z a * star (z a)) = 0 := by
    have e : ∑ a, (c a : ℂ) * (z a * star (z a)) = ∑ a, (c a : ℂ) * (z a * star (A a p.1 p.2))
        - ∑ a, (c a : ℂ) * (z a * star (A a p'.1 p'.2))
        - (d : ℂ) * (∑ a, (c a : ℂ) * (z a * star (A a 1 1)) - ∑ a, (c a : ℂ) * (z a * star (A a 0 2))) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      conv_lhs => rw [show star (z a) = star (A a p.1 p.2) - star (A a p'.1 p'.2) - (d : ℂ) * (star (A a 1 1) - star (A a 0 2)) by
        rw [hz]; simp]
      ring
    rw [e, key p, key p', key (1, 1), key (0, 2)]; ring
  have tot' : ∑ a, c a * Complex.normSq (z a) = 0 := by
    have : ((∑ a, c a * Complex.normSq (z a) : ℝ) : ℂ) = 0 := by
      rw [← tot]; push_cast
      exact sum_congr rfl fun a _ => by rw [← Complex.mul_conj]; rfl
    exact_mod_cast this
  have h0 := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hc a) (Complex.normSq_nonneg _)).mp tot' a (mem_univ a)
  have h1 : z a = 0 := Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha.ne')
  rw [hz] at h1; rw [← hd]; linear_combination h1

lemma no_rank_two (M : Matrix (Fin 6) (Fin 6) ℂ) (hr : M.rank ≤ 2) (x : ℂ)
    (h : ∀ p p' : Fin 6 × Fin 6, p.1.val + p.2.val = p'.1.val + p'.2.val →
      M p.1 p.2 = M p'.1 p'.2 + ((g p.1 p.2 - g p'.1 p'.2 : ℝ) : ℂ) * x) : x = 0 := by
  by_contra hx
  obtain ⟨B, C, hM⟩ := factor M hr
  have m : ∀ i j, M i j = B i 0 * C 0 j + B i 1 * C 1 j := by
    intro i j; rw [hM, Matrix.mul_apply, Fin.sum_univ_two]
  let up : Fin 4 → Fin 6 := ![1, 2, 4, 5]
  let dn : Fin 4 → Fin 6 := ![0, 1, 3, 4]
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![fun s => C 0 (up s), fun s => C 1 (up s), fun s => -C 0 (dn s), fun s => -C 1 (dn s)]
  let N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r => ![B (dn r) 0, B (dn r) 1, B (up r) 0, B (up r) 1]
  have hNP : N * P = x • !![0, -1, 1, 0; 1, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] := by
    ext r s
    have e1 : (N * P) r s = M (dn r) (up s) - M (up r) (dn s) := by
      rw [m, m]; simp [N, P, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have e2 : M (dn r) (up s) = M (up r) (dn s) + ((g (dn r) (up s) - g (up r) (dn s) : ℝ) : ℂ) * x :=
      h (dn r, up s) (up r, dn s) (by fin_cases r <;> fin_cases s <;> rfl)
    rw [e1, e2]
    fin_cases r <;> fin_cases s <;> simp [g, up, dn]
  have hdet : N.det * P.det = x ^ 4 := by
    rw [← Matrix.det_mul, hNP, Matrix.det_smul]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hP : P.det ≠ 0 := fun h0 => hx (by rw [h0, mul_zero] at hdet; exact pow_eq_zero_iff (by norm_num) |>.mp hdet.symm)
  have row0 : ![B 2 0, B 2 1, B 3 0, B 3 1] = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hP ?_
    ext s
    have e1 : Matrix.vecMul ![B 2 0, B 2 1, B 3 0, B 3 1] P s = M 2 (up s) - M 3 (dn s) := by
      rw [m, m]; simp [P, Matrix.vecMul, dotProduct, Fin.sum_univ_four]; ring
    have e2 : M 2 (up s) = M 3 (dn s) + ((g 2 (up s) - g 3 (dn s) : ℝ) : ℂ) * x :=
      h (2, up s) (3, dn s) (by fin_cases s <;> rfl)
    rw [e1, e2]
    fin_cases s <;> simp [g, up, dn]
  have b20 : B 2 0 = 0 := congrFun row0 0
  have b21 : B 2 1 = 0 := congrFun row0 1
  have b30 : B 3 0 = 0 := congrFun row0 2
  have b31 : B 3 1 = 0 := congrFun row0 3
  have r2 : ∀ j, M 2 j = 0 := fun j => by rw [m, b20, b21]; ring
  have r3 : ∀ j, M 3 j = 0 := fun j => by rw [m, b30, b31]; ring
  have m04 : M 0 4 = x := by have := h (0, 4) (2, 2) rfl; simpa [r2, g] using this
  have m05 : M 0 5 = 0 := by have := h (0, 5) (2, 3) rfl; simpa [r2, g] using this
  have m11 : M 1 1 = x := by have := h (1, 1) (2, 0) rfl; simpa [r2, g] using this
  have m14 : M 1 4 = 0 := by have := h (1, 4) (2, 3) rfl; simpa [r2, g] using this
  have m15 : M 1 5 = x := by have := h (1, 5) (2, 4) rfl; simpa [r2, g] using this
  have m40 : M 4 0 = x := by have := h (4, 0) (2, 2) rfl; simpa [r2, g] using this
  have m41 : M 4 1 = 0 := by have := h (4, 1) (2, 3) rfl; simpa [r2, g] using this
  have m44 : M 4 4 = 0 := by have := h (4, 4) (3, 5) rfl; simpa [r3, g] using this
  have m50 : M 5 0 = 0 := by have := h (5, 0) (2, 3) rfl; simpa [r2, g] using this
  have m51 : M 5 1 = x := by have := h (5, 1) (2, 4) rfl; simpa [r2, g] using this
  have m45 : M 5 4 = M 4 5 := by have := h (5, 4) (4, 5) rfl; simpa [g] using this
  have minor : ∀ i j k a b c, M i a * (M j b * M k c - M j c * M k b) - M i b * (M j a * M k c - M j c * M k a)
      + M i c * (M j a * M k b - M j b * M k a) = 0 := by
    intro i j k a b c; simp only [m]; ring
  have q1 := minor 0 1 4 1 4 5
  rw [m04, m05, m11, m14, m15, m41, m44] at q1
  have e45 : M 4 5 = 0 := by
    have : x ^ 2 * M 4 5 = 0 := by linear_combination -q1
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx)
  have q2 := minor 0 4 5 0 1 4
  rw [m04, m40, m41, m44, m50, m51, m45, e45] at q2
  exact hx (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination q2))

theorem not_schmidt_two (t : ℝ) (ht : t ≠ 0) : ¬ SchmidtLE 2 (S t) := by
  rintro ⟨n, c, A, hc, hr, hS⟩
  have z : ∀ a, (c a : ℂ) * (A a 1 1 - A a 0 2) = 0 := by
    intro a
    rcases (hc a).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [no_rank_two (A a) (hr a) _ (fun p p' hp => rel t c A hc hS a h0 p p' hp), mul_zero]
  have e : S t (1, 1) (1, 1) - S t (0, 2) (1, 1) = 0 := by
    rw [hS, hS, ← sum_sub_distrib]
    exact sum_eq_zero fun a _ => by linear_combination star (A a 1 1) * z a
  rw [S_diff t (1, 1) (0, 2) (1, 1) (by decide)] at e
  have : g (1, 1).1 (1, 1).2 = 1 ∧ g (0, 2).1 (0, 2).2 = 0 := by constructor <;> simp [g]
  rw [this.1, this.2] at e
  have e' : 28800 * t * ((1 - 0) * 1) = 0 := by exact_mod_cast e
  exact ht (by linarith)
end SchmidtTheory

end PartB1

section PartB2

open Finset
namespace SchmidtTheory

lemma SchmidtLE.of_fintype {m k : ℕ} {κ : Type*} [Fintype κ] {S : Fin m × Fin m → Fin m × Fin m → ℂ} (c : κ → ℝ)
    (A : κ → Matrix (Fin m) (Fin m) ℂ) (hc : ∀ a, 0 ≤ c a) (hr : ∀ a, (A a).rank ≤ k)
    (hS : ∀ p q, S p q = ∑ a, (c a : ℂ) * (A a p.1 p.2 * star (A a q.1 q.2))) : SchmidtLE k S :=
  ⟨Fintype.card κ, fun a => c ((Fintype.equivFin κ).symm a), fun a => A ((Fintype.equivFin κ).symm a), fun _ => hc _,
    fun _ => hr _, fun p q => by
      rw [hS]
      exact (Equiv.sum_comp (Fintype.equivFin κ).symm fun a => (c a : ℂ) * (A a p.1 p.2 * star (A a q.1 q.2))).symm⟩

def na : Fin 12 → ℝ := ![1, 0, 1, 1, 2, 1, 3, 1, 3, 2, 4, 1]

def nb : Fin 12 → ℝ := ![0, 1, 1, 1, 1, 2, 1, 3, 2, 3, 1, 4]

noncomputable def nw : Fin 12 → ℝ := ![1289426575 / 36, 1289426575 / 36, 71019998 / 375, 71019998 / 375, 449443 / 24696,
  449443 / 24696, 160126 / 14567553, 160126 / 14567553, 2269571 / 1120581000, 2269571 / 1120581000, 146303 / 2427925500,
  146303 / 2427925500]

lemma nw_nonneg (n : Fin 12) : 0 ≤ nw n := by
  fin_cases n <;> simp [nw] <;> norm_num

lemma moment (s : ℕ) (hs : s ≤ 10) : ∑ n, nw n * (na n ^ (10 - s) * nb n ^ s) ^ 2
    = 46 * (Nat.factorial s : ℝ) * (Nat.factorial (10 - s) : ℝ) := by
  interval_cases s <;> simp [Fin.sum_univ_succ, nw, na, nb, Nat.factorial] <;> norm_num

noncomputable def ze : ℂ := Complex.exp (2 * Real.pi * Complex.I / (11 : ℕ))

lemma ze_prim : IsPrimitiveRoot ze 11 := Complex.isPrimitiveRoot_exp 11 (by norm_num)

lemma ze_star : star ze = ze ^ 10 := by
  have h1 : ze * star ze = 1 := by
    have : ze * star ze = (Complex.normSq ze : ℂ) := Complex.mul_conj ze
    rw [this, Complex.normSq_eq_norm_sq, ze_prim.norm'_eq_one (by norm_num)]; norm_num
  have h2 : ze * ze ^ 10 = 1 := by rw [← pow_succ']; exact ze_prim.pow_eq_one
  exact mul_left_cancel₀ (ze_prim.ne_zero (by norm_num)) (h1.trans h2.symm)

lemma phase (s s' : ℕ) (hs : s ≤ 10) (hs' : s' ≤ 10) :
    ∑ j : Fin 11, ze ^ (j.val * s) * star (ze ^ (j.val * s')) = if s = s' then 11 else 0 := by
  have e : ∀ j : Fin 11, ze ^ (j.val * s) * star (ze ^ (j.val * s')) = (ze ^ (s + 10 * s')) ^ j.val := by
    intro j; rw [star_pow, ze_star]; ring
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ze ^ (s + 10 * s')) ^ j) 11]
  split_ifs with h
  · subst h
    have : ze ^ (s + 10 * s) = 1 := by rw [show s + 10 * s = 11 * s by ring, pow_mul, ze_prim.pow_eq_one, one_pow]
    rw [this]; simp
  · have h1 : ze ^ (s + 10 * s') ≠ 1 := by
      rw [Ne, ze_prim.pow_eq_one_iff_dvd]; omega
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, ze_prim.pow_eq_one, one_pow, sub_self, zero_div]

noncomputable def prodVec (n : Fin 12) (j : Fin 11) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i k =>
  ((na n ^ (10 - (i.val + k.val)) * nb n ^ (i.val + k.val) : ℝ) : ℂ) * ze ^ (j.val * (i.val + k.val))

lemma prodVec_rank (n : Fin 12) (j : Fin 11) : (prodVec n j).rank ≤ 1 := by
  have e : prodVec n j = Matrix.vecMulVec (fun i : Fin 6 => ((na n ^ (5 - i.val) * nb n ^ i.val : ℝ) : ℂ) * ze ^ (j.val * i.val))
      fun i : Fin 6 => ((na n ^ (5 - i.val) * nb n ^ i.val : ℝ) : ℂ) * ze ^ (j.val * i.val) := by
    ext i k
    have h1 : 10 - (i.val + k.val) = (5 - i.val) + (5 - k.val) := by omega
    simp only [prodVec, Matrix.of_apply, Matrix.vecMulVec_apply, h1, pow_add, mul_add]; push_cast; ring
  rw [e]; exact Matrix.rank_vecMulVec_le _ _

noncomputable def gc : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i k => (g i k : ℂ)

lemma gc_rank : gc.rank ≤ 3 := by
  have e : gc = (!![0, 1, 0; 1, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 6) (Fin 3) ℂ)
      * (!![0, 1, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 0, 0] : Matrix (Fin 3) (Fin 6) ℂ) := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [gc, g, Matrix.mul_apply, Fin.sum_univ_three]
  rw [e]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

lemma S_sum (t : ℝ) (p q : Fin 6 × Fin 6) : S t p q = ((28800 * t : ℝ) : ℂ) * (gc p.1 p.2 * star (gc q.1 q.2))
    + ∑ n : Fin 12, ∑ j : Fin 11, ((nw n / 11 : ℝ) : ℂ) * (prodVec n j p.1 p.2 * star (prodVec n j q.1 q.2)) := by
  have hp : p.1.val + p.2.val ≤ 10 := by omega
  have hq : q.1.val + q.2.val ≤ 10 := by omega
  have e : ∀ n : Fin 12, ∑ j : Fin 11, ((nw n / 11 : ℝ) : ℂ) * (prodVec n j p.1 p.2 * star (prodVec n j q.1 q.2))
      = ((nw n / 11 * ((na n ^ (10 - (p.1.val + p.2.val)) * nb n ^ (p.1.val + p.2.val))
        * (na n ^ (10 - (q.1.val + q.2.val)) * nb n ^ (q.1.val + q.2.val))) : ℝ) : ℂ)
        * (if p.1.val + p.2.val = q.1.val + q.2.val then 11 else 0) := by
    intro n
    rw [← phase _ _ hp hq, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [prodVec, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp only [e]
  have hg : ((28800 * t : ℝ) : ℂ) * (gc p.1 p.2 * star (gc q.1 q.2)) = ((28800 * t * (g p.1 p.2 * g q.1 q.2) : ℝ) : ℂ) := by
    simp only [gc, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hg]; unfold S
  split_ifs with h
  · rw [← h, ← moment _ hp, add_comm]
    congr 1
    push_cast
    exact sum_congr rfl fun n _ => by ring
  · simp

theorem schmidt_three (t : ℝ) (ht : 0 ≤ t) : SchmidtLE 3 (S t) := by
  refine SchmidtLE.of_fintype (κ := Option (Fin 12 × Fin 11)) (fun a => a.elim (28800 * t) fun x => nw x.1 / 11)
    (fun a => a.elim gc fun x => prodVec x.1 x.2) ?_ ?_ fun p q => ?_
  · rintro (_ | x)
    · exact mul_nonneg (by norm_num) ht
    · exact div_nonneg (nw_nonneg _) (by norm_num)
  · rintro (_ | x)
    · exact gc_rank
    · exact (prodVec_rank _ _).trans (by norm_num)
  · rw [S_sum, Fintype.sum_option, Fintype.sum_prod_type]; rfl

theorem schmidt_number_three (t : ℝ) (ht : 0 < t) : SchmidtLE 3 (S t) ∧ ¬ SchmidtLE 2 (S t) :=
  ⟨schmidt_three t ht.le, not_schmidt_two t ht.ne'⟩
end SchmidtTheory

end PartB2

section PartG1

open Finset
namespace SchmidtTheory

noncomputable def BW (W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) (A B : Fin 6 → Fin 6 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, W i j k l * (star (A i j) * B k l)

noncomputable def fW (W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) (z : Fin 6 → ℂ) : ℝ :=
  (BW W (fun i j => z i * z j) (fun i j => z i * z j)).re

noncomputable def pairing (W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → ℂ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, W i j k l * R (k, l) (i, j)).re

section
variable {W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ}

noncomputable def qW (W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) (A : Fin 6 → Fin 6 → ℂ) : ℝ := (BW W A A).re

noncomputable def rb (W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) (A B : Fin 6 → Fin 6 → ℂ) : ℝ := (BW W A B).re

lemma rb_add_l (A A' B : Fin 6 → Fin 6 → ℂ) : rb W (A + A') B = rb W A B + rb W A' B := by
  unfold rb BW; rw [← Complex.add_re]; simp only [← sum_add_distrib]; congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    simp only [Pi.add_apply, star_add]; ring

lemma rb_add_r (A B B' : Fin 6 → Fin 6 → ℂ) : rb W A (B + B') = rb W A B + rb W A B' := by
  unfold rb BW; rw [← Complex.add_re]; simp only [← sum_add_distrib]; congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    simp only [Pi.add_apply]; ring

lemma rb_smul_l (c : ℝ) (A B : Fin 6 → Fin 6 → ℂ) : rb W (c • A) B = c * rb W A B := by
  unfold rb BW; rw [← Complex.re_ofReal_mul]; simp only [mul_sum]; congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    simp only [Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]; ring

lemma rb_smul_r (c : ℝ) (A B : Fin 6 → Fin 6 → ℂ) : rb W A (c • B) = c * rb W A B := by
  unfold rb BW; rw [← Complex.re_ofReal_mul]; simp only [mul_sum]; congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    simp only [Pi.smul_apply, Complex.real_smul]; ring

lemma qW_smul (c : ℂ) (A : Fin 6 → Fin 6 → ℂ) : qW W (c • A) = Complex.normSq c * qW W A := by
  unfold qW
  have : BW W (c • A) (c • A) = (Complex.normSq c : ℂ) * BW W A A := by
    unfold BW; rw [← Complex.mul_conj c]; simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def]; ring
  rw [this, Complex.re_ofReal_mul]

lemma qW_eq (A : Fin 6 → Fin 6 → ℂ) : qW W A = rb W A A := rfl

lemma qW_three (A B C : Fin 6 → Fin 6 → ℂ) :
    qW W (A + B + C) = qW W (A + B) + qW W (A + C) + qW W (B + C) - qW W A - qW W B - qW W C := by
  simp only [qW_eq, rb_add_l, rb_add_r]; ring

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

def sqm (z : Fin 6 → ℂ) : Fin 6 → Fin 6 → ℂ := fun i j => z i * z j

def smm (z y : Fin 6 → ℂ) : Fin 6 → Fin 6 → ℂ := fun i j => z i * y j + y i * z j

lemma half_nonneg (h : ConvexOn ℝ Set.univ (fW W)) (z y : Fin 6 → ℂ) :
    0 ≤ qW W (smm z y) + (rb W (sqm z) (sqm y) + rb W (sqm y) (sqm z)) := by
  refine coeff_nonneg _ (qW W (sqm y)) fun t => ?_
  have k := h.2 (Set.mem_univ (z + t • y)) (Set.mem_univ (z + (-t) • y))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (z + t • y) + (1 / 2 : ℝ) • (z + (-t) • y) = z by module] at k
  have v : ∀ s : ℝ, fW W (z + s • y) = qW W (sqm z + s • smm z y + (s ^ 2) • sqm y) := by
    intro s
    show qW W (sqm (z + s • y)) = _
    congr 1; funext i j
    simp only [sqm, smm, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have v0 : fW W z = qW W (sqm z) := rfl
  rw [v, v, v0] at k
  simp only [qW_eq, rb_add_l, rb_add_r, rb_smul_l, rb_smul_r, smul_eq_mul] at k ⊢
  nlinarith

lemma smm_nonneg (h : ConvexOn ℝ Set.univ (fW W)) (z y : Fin 6 → ℂ) : 0 ≤ qW W (smm z y) := by
  have g1 := half_nonneg h z y
  have g2 := half_nonneg h z (Complex.I • y)
  have e1 : smm z (Complex.I • y) = Complex.I • smm z y := by
    funext i j; simp only [smm, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : sqm (Complex.I • y) = (-1 : ℝ) • sqm y := by
    funext i j; simp only [sqm, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; linear_combination (y i * y j) * Complex.I_sq
  rw [e1, e2, qW_smul, Complex.normSq_I, rb_smul_l, rb_smul_r] at g2
  linarith

lemma pair_nonneg (h : ConvexOn ℝ Set.univ (fW W)) (α β : ℂ) (u v : Fin 6 → ℂ) : 0 ≤ qW W (α • sqm u + β • sqm v) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq α (n := 2) (by norm_num)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq β (n := 2) (by norm_num)
  have k := smm_nonneg h (a • u + (Complex.I * b) • v) (a • u - (Complex.I * b) • v)
  have e : smm (a • u + (Complex.I * b) • v) (a • u - (Complex.I * b) • v) = (2 : ℂ) • (α • sqm u + β • sqm v) := by
    funext i j
    simp only [smm, sqm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← ha, ← hb]
    linear_combination (-2 * b ^ 2 * v i * v j) * Complex.I_sq
  rw [e, qW_smul] at k
  have : Complex.normSq (2:ℂ) = 4 := by simp; norm_num
  rw [this] at k; linarith

lemma fW_smul (c : ℂ) (z : Fin 6 → ℂ) : fW W (c • z) = Complex.normSq c ^ 2 * fW W z := by
  show qW W (sqm (c • z)) = _ * qW W (sqm z)
  rw [show sqm (c • z) = (c * c) • sqm z by funext i j; simp only [sqm, Pi.smul_apply, smul_eq_mul]; ring, qW_smul,
    Complex.normSq_mul, sq]

lemma fW_nonneg (h : ConvexOn ℝ Set.univ (fW W)) (z : Fin 6 → ℂ) : 0 ≤ fW W z := by
  have := pair_nonneg h 1 0 z 0
  rwa [zero_smul, add_zero, one_smul] at this

noncomputable def uv (x : Fin 12 × Fin 11) (i : Fin 6) : ℂ :=
  ((na x.1 ^ (5 - i.val) * nb x.1 ^ i.val : ℝ) : ℂ) * ze ^ (x.2.val * i.val)

lemma prodVec_eq (x : Fin 12 × Fin 11) (i k : Fin 6) : prodVec x.1 x.2 i k = sqm (uv x) i k := by
  have h1 : 10 - (i.val + k.val) = (5 - i.val) + (5 - k.val) := by omega
  simp only [prodVec, Matrix.of_apply, sqm, uv, h1, pow_add, mul_add]; push_cast; ring

noncomputable def L0 (W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) : ℝ := ∑ x : Fin 12 × Fin 11, nw x.1 / 11 * fW W (uv x)

lemma pairing_S (t : ℝ) : pairing W (S t) = L0 W + 28800 * t * qW W (fun i j => gc i j) := by
  have e : (∑ i, ∑ j, ∑ k, ∑ l, W i j k l * S t (k, l) (i, j))
      = ((28800 * t : ℝ) : ℂ) * BW W (fun i j => gc i j) (fun i j => gc i j)
        + ∑ x : Fin 12 × Fin 11, ((nw x.1 / 11 : ℝ) : ℂ) * BW W (sqm (uv x)) (sqm (uv x)) := by
    have s1 : ∀ i j k l, W i j k l * S t (k, l) (i, j) = ((28800 * t : ℝ) : ℂ) * (W i j k l * (star (gc i j) * gc k l))
        + ∑ x : Fin 12 × Fin 11, ((nw x.1 / 11 : ℝ) : ℂ) * (W i j k l * (star (sqm (uv x) i j) * sqm (uv x) k l)) := by
      intro i j k l
      rw [S_sum, Fintype.sum_prod_type, mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun n _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [prodVec_eq (n, m), prodVec_eq (n, m)]; ring
    simp only [s1, sum_add_distrib]
    congr 1
    · unfold BW; simp only [mul_sum]
    · have sw : ∀ f : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 12 × Fin 11 → ℂ,
          ∑ i, ∑ j, ∑ k, ∑ l, ∑ x, f i j k l x = ∑ x, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l x := by
        intro f
        calc _ = ∑ y : Fin 6 × Fin 6 × Fin 6 × Fin 6, ∑ x, f y.1 y.2.1 y.2.2.1 y.2.2.2 x := by simp only [Fintype.sum_prod_type]
          _ = ∑ x, ∑ y : Fin 6 × Fin 6 × Fin 6 × Fin 6, f y.1 y.2.1 y.2.2.1 y.2.2.2 x := sum_comm
          _ = _ := by
            refine sum_congr rfl fun x _ => ?_
            simp only [Fintype.sum_prod_type]
      rw [sw]; unfold BW; simp only [mul_sum]
  unfold pairing
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, add_comm]
  unfold L0 qW
  congr 1
  exact sum_congr rfl fun x _ => by rw [Complex.re_ofReal_mul]; rfl
end
end SchmidtTheory

end PartG1

section PartG2

open Finset
namespace SchmidtTheory
variable {W : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ}

def bw : Fin 6 → ℝ := ![1, 5, 10, 10, 5, 1]

def Nn (x : Fin 12 × Fin 11) : ℝ := (na x.1 ^ 2 + nb x.1 ^ 2) ^ 5

noncomputable def ip (x : Fin 12 × Fin 11) (z : Fin 6 → ℂ) : ℂ := ∑ i, (bw i : ℂ) * (star (uv x i) * z i)

lemma Nn_pos (x : Fin 12 × Fin 11) : 0 < Nn x := by
  have : ∀ n : Fin 12, 0 < (na n ^ 2 + nb n ^ 2) ^ 5 := fun n => by fin_cases n <;> simp [na, nb] <;> norm_num
  exact this _

lemma mass : ∑ x : Fin 12 × Fin 11, nw x.1 / 11 * Nn x ^ 2 = 1836172800 := by
  rw [Fintype.sum_prod_type]
  simp only [Nn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [Fin.sum_univ_succ, nw, na, nb]; norm_num

lemma radial (i : Fin 6) : ∑ n : Fin 12, nw n * (na n ^ 2 + nb n ^ 2) ^ 5 * (bw i * (na n ^ (5 - i.val) * nb n ^ i.val) ^ 2) = 306028800 := by
  fin_cases i <;> simp [Fin.sum_univ_succ, nw, na, nb, bw] <;> norm_num

lemma resolution (z : Fin 6 → ℂ) (i : Fin 6) :
    ∑ x : Fin 12 × Fin 11, ((nw x.1 / 11 * Nn x : ℝ) : ℂ) * (ip x z * uv x i) = 306028800 * z i := by
  have e : ∀ n : Fin 12, ∑ j : Fin 11, ((nw n / 11 * Nn (n, j) : ℝ) : ℂ) * (ip (n, j) z * uv (n, j) i)
      = ((nw n * (na n ^ 2 + nb n ^ 2) ^ 5 * (bw i * (na n ^ (5 - i.val) * nb n ^ i.val) ^ 2) : ℝ) : ℂ) * z i := by
    intro n
    have s1 : ∀ j : Fin 11, ((nw n / 11 * Nn (n, j) : ℝ) : ℂ) * (ip (n, j) z * uv (n, j) i)
        = ∑ k : Fin 6, ((nw n / 11 * (na n ^ 2 + nb n ^ 2) ^ 5 * (bw k * ((na n ^ (5 - k.val) * nb n ^ k.val) * (na n ^ (5 - i.val) * nb n ^ i.val))) : ℝ) : ℂ)
          * z k * (ze ^ (j.val * i.val) * star (ze ^ (j.val * k.val))) := by
      intro j
      unfold ip; rw [sum_mul, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [uv, Nn, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    simp only [s1]
    rw [sum_comm]
    simp only [← mul_sum]
    have ph : ∀ k : Fin 6, ∑ j : Fin 11, ze ^ (j.val * i.val) * star (ze ^ (j.val * k.val)) = if k = i then 11 else 0 := by
      intro k
      rw [phase i.val k.val (by omega) (by omega)]
      by_cases h : k = i
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.ext h'.symm)]
    simp only [ph, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    push_cast; ring
  rw [Fintype.sum_prod_type]
  simp only [e, ← sum_mul, ← Complex.ofReal_sum]
  rw [radial]; norm_num

noncomputable def nu (z : Fin 6 → ℂ) : ℝ := ∑ i, bw i * Complex.normSq (z i)

lemma second (z : Fin 6 → ℂ) : ∑ x : Fin 12 × Fin 11, nw x.1 / 11 * Nn x * Complex.normSq (ip x z) = 306028800 * nu z := by
  have e : ((∑ x : Fin 12 × Fin 11, nw x.1 / 11 * Nn x * Complex.normSq (ip x z) : ℝ) : ℂ) = ((306028800 * nu z : ℝ) : ℂ) := by
    have s1 : ∀ x : Fin 12 × Fin 11, ((nw x.1 / 11 * Nn x * Complex.normSq (ip x z) : ℝ) : ℂ)
        = ∑ i, (bw i : ℂ) * star (z i) * (((nw x.1 / 11 * Nn x : ℝ) : ℂ) * (ip x z * uv x i)) := by
      intro x
      rw [Complex.ofReal_mul, ← Complex.mul_conj]
      have : (starRingEnd ℂ) (ip x z) = ∑ i, (bw i : ℂ) * (uv x i * star (z i)) := by
        unfold ip; rw [map_sum]
        exact sum_congr rfl fun i _ => by simp
      rw [this, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [Complex.ofReal_sum]
    simp only [s1]
    rw [sum_comm]
    simp only [← mul_sum, resolution]
    unfold nu; push_cast; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.mul_conj, Complex.star_def]; ring
  exact_mod_cast e

lemma upper (h : ConvexOn ℝ Set.univ (fW W)) (z : Fin 6 → ℂ) (hz : 0 < nu z) :
    fW W z * 1836172800 ≤ 36 * nu z ^ 2 * L0 W := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 12 × Fin 11 → ℝ, ∀ x, s x = 6 * Complex.normSq (ip x z) / (Nn x * nu z) := ⟨_, fun _ => rfl⟩
  have s0 : ∀ x, 0 ≤ s x := fun x => by
    rw [hs]; exact div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (mul_pos (Nn_pos x) hz).le
  obtain ⟨hh, hhd⟩ : ∃ hh : Fin 12 × Fin 11 → ℝ, ∀ x, hh x = (1 + 2 * s x) / 3 := ⟨_, fun _ => rfl⟩
  have h0 : ∀ x, 0 < hh x := fun x => by rw [hhd]; have := s0 x; positivity
  obtain ⟨p, hp⟩ : ∃ p : Fin 12 × Fin 11 → ℝ, ∀ x, p x = nw x.1 / 11 * Nn x ^ 2 * hh x / 1836172800 := ⟨_, fun _ => rfl⟩
  have p0 : ∀ x, 0 ≤ p x := fun x => by
    rw [hp]; exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (nw_nonneg _) (by norm_num)) (sq_nonneg _)) (h0 x).le) (by norm_num)
  have sn : ∀ x, Nn x * s x * nu z = 6 * Complex.normSq (ip x z) := fun x => by
    rw [hs]; have := (Nn_pos x).ne'; have := hz.ne'; field_simp
  have p1 : ∑ x, p x = 1 := by
    have e : ∑ x, p x = (∑ x : Fin 12 × Fin 11, nw x.1 / 11 * Nn x ^ 2
        + 12 / nu z * ∑ x : Fin 12 × Fin 11, nw x.1 / 11 * Nn x * Complex.normSq (ip x z)) / (3 * 1836172800) := by
      rw [mul_sum, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun x _ => ?_
      have k := sn x
      have : Complex.normSq (ip x z) = Nn x * s x * nu z / 6 := by linarith
      rw [hp, hhd, this]; have := hz.ne'; field_simp; ring
    rw [e, mass, second]; have := hz.ne'; field_simp; norm_num
  have mean : ∑ x, p x • ((6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) • uv x) = z := by
    funext i
    rw [Finset.sum_apply]
    have e : ∀ x : Fin 12 × Fin 11, (p x • ((6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) • uv x)) i
        = 1 / 306028800 * (((nw x.1 / 11 * Nn x : ℝ) : ℂ) * (ip x z * uv x i)) := by
      intro x
      have n1 : (Nn x : ℂ) ≠ 0 := by exact_mod_cast (Nn_pos x).ne'
      have n2 : (hh x : ℂ) ≠ 0 := by exact_mod_cast (h0 x).ne'
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, hp]; push_cast; field_simp; ring
    simp only [e, ← mul_sum, resolution]; ring
  have j := h.map_sum_le (t := univ) (w := p) (p := fun x => (6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) • uv x)
    (fun x _ => p0 x) p1 (fun _ _ => Set.mem_univ _)
  rw [mean] at j
  have term : ∀ x, p x • fW W ((6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) • uv x) * 1836172800
      ≤ 36 * nu z ^ 2 * (nw x.1 / 11 * fW W (uv x)) := by
    intro x
    have f0 := fW_nonneg h (uv x)
    have c0 : 0 ≤ nw x.1 / 11 * fW W (uv x) := mul_nonneg (div_nonneg (nw_nonneg _) (by norm_num)) f0
    have nsq : Complex.normSq (6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) = 6 * s x * nu z / (Nn x * hh x ^ 2) := by
      rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, show Complex.normSq (6:ℂ) = 36 by simp; norm_num]
      have k := sn x
      have : Complex.normSq (ip x z) = Nn x * s x * nu z / 6 := by linarith
      rw [this]; have := (Nn_pos x).ne'; have := (h0 x).ne'; field_simp; ring
    have e : p x • fW W ((6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) • uv x) * 1836172800
        = 36 * nu z ^ 2 * (s x ^ 2 / hh x ^ 3) * (nw x.1 / 11 * fW W (uv x)) := by
      rw [fW_smul, nsq, smul_eq_mul, hp]; have := (Nn_pos x).ne'; have := (h0 x).ne'; field_simp; ring
    have q : s x ^ 2 / hh x ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos (h0 x) 3), hhd]
      nlinarith [mul_nonneg (sq_nonneg (s x - 1)) (show 0 ≤ 8 * s x + 1 by linarith [s0 x])]
    rw [e]
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ 36 * nu z ^ 2 by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) c0
  calc fW W z * 1836172800 ≤ (∑ x, p x • fW W ((6 * ip x z / ((Nn x * hh x : ℝ) : ℂ)) • uv x)) * 1836172800 :=
        mul_le_mul_of_nonneg_right j (by norm_num)
    _ ≤ ∑ x : Fin 12 × Fin 11, 36 * nu z ^ 2 * (nw x.1 / 11 * fW W (uv x)) := by
        rw [sum_mul]; exact sum_le_sum fun x _ => term x
    _ = 36 * nu z ^ 2 * L0 W := by rw [← mul_sum]; rfl

lemma L0_nonneg (h : ConvexOn ℝ Set.univ (fW W)) : 0 ≤ L0 W :=
  sum_nonneg fun x _ => mul_nonneg (div_nonneg (nw_nonneg _) (by norm_num)) (fW_nonneg h _)

theorem barrier (h : ConvexOn ℝ Set.univ (fW W)) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 32) : 0 ≤ pairing W (S t) := by
  let a : Fin 6 → ℂ := ![0, 1, 0, 0, 0, 1]
  let b : Fin 6 → ℂ := ![1, 0, 0, 0, 1, 0]
  let c : Fin 6 → ℂ := ![1, 0, 0, 0, -1, 0]
  have na6 : nu a = 6 := by simp [nu, a, bw, Fin.sum_univ_succ]; norm_num
  have nb6 : nu b = 6 := by simp [nu, b, bw, Fin.sum_univ_succ]; norm_num
  have nc6 : nu c = 6 := by simp [nu, c, bw, Fin.sum_univ_succ]; norm_num
  have ua := upper h a (by rw [na6]; norm_num)
  have ub := upper h b (by rw [nb6]; norm_num)
  have uc := upper h c (by rw [nc6]; norm_num)
  rw [na6] at ua; rw [nb6] at ub; rw [nc6] at uc
  have dec : (fun i j => gc i j) = (1:ℂ) • sqm a + ((1 / 2 : ℂ)) • sqm b + ((-1 / 2 : ℂ)) • sqm c := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [gc, g, sqm, a, b, c] <;> norm_num
  have q3 := qW_three (W := W) ((1:ℂ) • sqm a) ((1 / 2 : ℂ) • sqm b) ((-1 / 2 : ℂ) • sqm c)
  rw [← dec, qW_smul 1, qW_smul (1 / 2), qW_smul (-1 / 2)] at q3
  have k1 := pair_nonneg h 1 (1 / 2) a b
  have k2 := pair_nonneg h 1 (-1 / 2) a c
  have k3 := pair_nonneg h (1 / 2) (-1 / 2) b c
  have n1 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by simp; norm_num
  have n2 : Complex.normSq (-1 / 2 : ℂ) = 1 / 4 := by simp; norm_num
  rw [n1, n2, Complex.normSq_one] at q3
  have L := L0_nonneg h
  have low : -(1944 * L0 W) ≤ qW W (fun i j => gc i j) * 1836172800 := by
    change fW W a * 1836172800 ≤ _ at ua
    have ea : qW W (sqm a) = fW W a := rfl
    have eb : qW W (sqm b) = fW W b := rfl
    have ec : qW W (sqm c) = fW W c := rfl
    rw [ea, eb, ec] at q3
    linarith
  rw [pairing_S]
  have m := mul_le_mul_of_nonneg_left low (show 0 ≤ 28800 * t by linarith)
  nlinarith [mul_nonneg L (sub_nonneg.mpr h1)]
end SchmidtTheory

end PartG2

#print axioms SchmidtTheory.no_rank_two
#print axioms SchmidtTheory.not_schmidt_two
#print axioms SchmidtTheory.schmidt_three
#print axioms SchmidtTheory.schmidt_number_three
#print axioms SchmidtTheory.pair_nonneg
#print axioms SchmidtTheory.upper
#print axioms SchmidtTheory.barrier
