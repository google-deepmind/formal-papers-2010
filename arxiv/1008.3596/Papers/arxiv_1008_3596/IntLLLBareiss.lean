module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Feng, Wenyuan Wu, Jingzhong Zhang,
   "Exact Bivariate Polynomial Factorization in Q by Approximation of Roots", arXiv:1008.3596,
   https://arxiv.org/abs/1008.3596v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Exact-Integer Arithmetic Cost Tracking and Bareiss Gram-Minor Updates

Foundational arithmetic-cost tracking (`bitLength`, `IntCost`, `IntLLLState`), Gram–Schmidt
transvection and swap identities, and exact-integer Bareiss bordered Gram-minor row updates
(`gramMinor`, `computeRow`, `computeRow_spec`) supporting the exact-integer LLL algorithm in
`Papers.arxiv_1008_3596.IntLLL`. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_1008_3596

open ZLattice
open scoped Matrix

/-! ## Binary Bit-Length and Exact-Integer Arithmetic Cost Tracking -/

/-- Binary bit-length `⌊log₂(n)⌋ + 1` of a natural number (`1` for `n = 0`). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem bitLength_def (n : ℕ) : bitLength n = Nat.log 2 n + 1 := by rw [bitLength]

theorem bitLength_mono {a b : ℕ} (h : a ≤ b) : bitLength a ≤ bitLength b := by
  rw [bitLength_def, bitLength_def]; exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- Exact-integer arithmetic trace recording total `+`, `-`, `*`, `/` operations and the maximum
absolute value of every operand and result touched. -/
structure IntCost where
  /-- Number of integer arithmetic operations executed. -/
  ops : ℕ
  /-- Maximum `Int.natAbs` over all integer operands and results touched. -/
  maxAbs : ℕ

/-- Record a single integer arithmetic operation `(a, b) ↦ res` in an `IntCost` trace. -/
def trackOp (c : IntCost) (a b res : ℤ) : IntCost :=
  ⟨c.ops + 1, max c.maxAbs (max a.natAbs (max b.natAbs res.natAbs))⟩

@[simp] theorem trackOp_ops (c : IntCost) (a b res : ℤ) :
    (trackOp c a b res).ops = c.ops + 1 := by rw [trackOp]

theorem trackOp_maxAbs_le {c : IntCost} {a b res : ℤ} {M : ℕ}
    (hc : c.maxAbs ≤ M) (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hr : res.natAbs ≤ M) :
    (trackOp c a b res).maxAbs ≤ M := max_le hc (max_le ha (max_le hb hr))

private lemma natAbs_mul_le {a b : ℤ} {A B : ℕ} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) :
    (a * b).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

/-- Compute `x - q * y` in two tracked integer operations (one multiply, one subtract). -/
def op2Sub (c : IntCost) (x q y : ℤ) : ℤ × IntCost :=
  let p := q * y; let r := x - p; (r, trackOp (trackOp c q y p) x p r)

theorem op2Sub_spec {c : IntCost} {x q y : ℤ} {Q Y X Bnd : ℕ}
    (hc : c.maxAbs ≤ Bnd) (hx : x.natAbs ≤ X) (hq : q.natAbs ≤ Q) (hy : y.natAbs ≤ Y)
    (h1 : Q ≤ Bnd) (h2 : Y ≤ Bnd) (h3 : X + Q * Y ≤ Bnd) :
    (op2Sub c x q y).1 = x - q * y ∧ (op2Sub c x q y).2.ops = c.ops + 2 ∧
    (op2Sub c x q y).2.maxAbs ≤ Bnd := by
  have hp := natAbs_mul_le hq hy
  have hr : (x - q * y).natAbs ≤ Bnd := (Int.natAbs_sub_le _ _).trans (by omega)
  exact ⟨rfl, rfl, trackOp_maxAbs_le (trackOp_maxAbs_le hc (hq.trans h1) (hy.trans h2)
    (hp.trans (by omega))) (hx.trans (by omega)) (hp.trans (by omega)) hr⟩

private def op4DivSub (c : IntCost) (a1 b1 a2 b2 d : ℤ) : ℤ × IntCost :=
  let p1 := a1 * b1; let c1 := trackOp c a1 b1 p1; let p2 := a2 * b2; let c2 := trackOp c1 a2 b2 p2
  let s := p1 - p2; let c3 := trackOp c2 p1 p2 s; let q := s / d; (q, trackOp c3 s d q)

private lemma op4DivSub_spec {c : IntCost} {a1 b1 a2 b2 d : ℤ} {A1 B1 A2 B2 D Q Bnd : ℕ}
    (hc : c.maxAbs ≤ Bnd) (ha1 : a1.natAbs ≤ A1) (hb1 : b1.natAbs ≤ B1)
    (ha2 : a2.natAbs ≤ A2) (hb2 : b2.natAbs ≤ B2) (hd : d.natAbs ≤ D)
    (hq : ((a1 * b1 - a2 * b2) / d).natAbs ≤ Q) (hA1 : A1 ≤ Bnd) (hB1 : B1 ≤ Bnd)
    (hA2 : A2 ≤ Bnd) (hB2 : B2 ≤ Bnd) (hD : D ≤ Bnd) (hQ : Q ≤ Bnd) (hsum : A1 * B1 + A2 * B2 ≤
      Bnd) :
    (op4DivSub c a1 b1 a2 b2 d).1 = (a1 * b1 - a2 * b2) / d ∧
    (op4DivSub c a1 b1 a2 b2 d).2.ops = c.ops + 4 ∧ (op4DivSub c a1 b1 a2 b2 d).2.maxAbs ≤ Bnd := by
  have hp1 := natAbs_mul_le ha1 hb1; have hp2 := natAbs_mul_le ha2 hb2
  have hs : (a1 * b1 - a2 * b2).natAbs ≤ Bnd := (Int.natAbs_sub_le _ _).trans (by omega)
  exact ⟨rfl, rfl, trackOp_maxAbs_le (trackOp_maxAbs_le (trackOp_maxAbs_le
    (trackOp_maxAbs_le hc (ha1.trans hA1) (hb1.trans hB1) (hp1.trans (by omega)))
    (ha2.trans hA2) (hb2.trans hB2) (hp2.trans (by omega)))
    (hp1.trans (by omega)) (hp2.trans (by omega)) hs) hs (hd.trans hD) (hq.trans hQ)⟩

/-- Cost trace of subtracting `q` times vector `g` from vector `f` over indices `0..n-1`. -/
def trackedVecSub (f g : ℕ → ℤ) (q : ℤ) (c0 : IntCost) : ℕ → IntCost
  | 0 => c0
  | s + 1 => (op2Sub (trackedVecSub f g q c0 s) (f s) q (g s)).2

theorem trackedVecSub_spec {f g : ℕ → ℤ} {q : ℤ} {c0 : IntCost} {n X Q Y Bnd : ℕ}
    (hc0 : c0.maxAbs ≤ Bnd) (hq : q.natAbs ≤ Q) (hQ : Q ≤ Bnd) (hY : Y ≤ Bnd)
    (hsum : X + Q * Y ≤ Bnd) (hf : ∀ s < n, (f s).natAbs ≤ X) (hg : ∀ s < n, (g s).natAbs ≤ Y) :
    (trackedVecSub f g q c0 n).ops ≤ c0.ops + 2 * n ∧ (trackedVecSub f g q c0 n).maxAbs ≤ Bnd := by
  induction n with
  | zero => exact ⟨by simp [trackedVecSub], hc0⟩
  | succ s ih =>
    obtain ⟨ho, hm⟩ := ih (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hg t (Nat.lt_succ_of_lt ht))
    have hsub := op2Sub_spec hm (hf s (Nat.lt_succ_self s)) hq (hg s (Nat.lt_succ_self s))
      hQ hY hsum
    exact ⟨by simp only [trackedVecSub, hsub.2.1]; omega, hsub.2.2⟩

theorem natAbs_le_of_cast_le {z : ℤ} {M : ℕ} (h : |(z : ℝ)| ≤ (M : ℝ)) : z.natAbs ≤ M := by
  have h1 : (z.natAbs : ℝ) ≤ (M : ℝ) := by
    rwa [show (z.natAbs : ℝ) = |(z : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
  exact_mod_cast h1

theorem abs_entry_le_norm_colVec {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (t : Fin m) (col : Fin r) : |(B t col : ℝ)| ≤ ‖B.colVec col‖ := by
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa [Matrix.colVec_apply, sq_abs] using Finset.single_le_sum
    (f := fun a : Fin m ↦ ‖(B a col : ℝ)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)

theorem norm_le_of_norm_sq_le_nat {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (h : x ^ 2 ≤ (M : ℝ)) :
    x ≤ (M : ℝ) :=
  (sq_le_sq₀ hx (Nat.cast_nonneg M)).mp (h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero M))

/-! ## Gram–Schmidt Orthogonality Helpers and Bareiss Gram-Minor Recurrence -/

section GSOHelpers

private lemma sub_gsoVec_mem_span_gsoVec {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin d → E) (i : Fin d) :
    b i - gsoVec b i ∈ Submodule.span ℝ (gsoVec b '' Set.Iio i) := by
  rw [show b i - gsoVec b i = ∑ j ∈ Finset.Iio i, gsoMu b i j • gsoVec b j by
    rw [gsoVec_eq_sub_sum]; abel]
  exact Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)

private lemma span_gsoVec_Iio {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin d → E) (i : Fin d) :
    Submodule.span ℝ (gsoVec b '' Set.Iio i) = Submodule.span ℝ (b '' Set.Iio i) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (show Set.Iic j ⊆ Set.Iio i from
        fun _ ht ↦ Set.mem_Iio.mpr (lt_of_le_of_lt (Set.mem_Iic.mp ht) hj)))
      (by simpa [gsoVec_def] using InnerProductSpace.gramSchmidt_mem_span ℝ b (le_refl j))
  · rintro _ ⟨j, hj, rfl⟩
    rw [eq_gsoVec_add_sum b j]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      (Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨t, (Finset.mem_Iio.mp ht).trans hj, rfl⟩))

private lemma gsoVec_eq_of_span_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b b' : Fin d → E} {i : Fin d}
    (hspan : Submodule.span ℝ (b' '' Set.Iio i) = Submodule.span ℝ (b '' Set.Iio i))
    (hsub : b' i - b i ∈ Submodule.span ℝ (b '' Set.Iio i)) : gsoVec b' i = gsoVec b i := by
  have hdiff : gsoVec b' i - gsoVec b i ∈ Submodule.span ℝ (gsoVec b' '' Set.Iio i) := by
    rw [show gsoVec b' i - gsoVec b i = (b' i - b i) + (b i - gsoVec b i) - (b' i - gsoVec b' i)
      by abel]
    refine Submodule.sub_mem _ ?_ (sub_gsoVec_mem_span_gsoVec b' i)
    rw [span_gsoVec_Iio, hspan]
    exact Submodule.add_mem _ hsub (span_gsoVec_Iio b i ▸ sub_gsoVec_mem_span_gsoVec b i)
  have horth : ∀ j < i, inner ℝ (gsoVec b i) (gsoVec b' j) = 0 := fun j hj ↦ by
    have hmem : gsoVec b' j ∈ Submodule.span ℝ (gsoVec b '' Set.Iio i) := by
      rw [span_gsoVec_Iio, ← hspan, ← span_gsoVec_Iio]; exact Submodule.subset_span ⟨j, hj, rfl⟩
    refine Submodule.span_induction (p := fun x _ ↦ inner ℝ (gsoVec b i) x = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hmem
    rintro _ ⟨t, ht, rfl⟩; exact gsoVec_orthogonal b ht.ne'
  have hzero : inner ℝ (gsoVec b' i - gsoVec b i) (gsoVec b' i - gsoVec b i) = 0 := by
    refine Submodule.span_induction (p := fun x _ ↦ inner ℝ (gsoVec b' i - gsoVec b i) x = 0)
      ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hdiff
    rintro _ ⟨j, hj, rfl⟩; rw [inner_sub_left, gsoVec_orthogonal b' hj.ne', horth j hj, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

theorem colVec_mul_transvection {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    {j i : Fin r} (hji : j ≠ i) (q : ℤ) (t : Fin r) :
    (B * (Matrix.GeneralLinearGroup.transvection j i hji (-q) : Matrix (Fin r) (Fin r) ℤ)).colVec
        t = if t = i then B.colVec i - (q : ℝ) • B.colVec j else B.colVec t := by
  ext a; change ((B * Matrix.transvection j i (-q)) a t : ℝ) = _
  split_ifs with ht
  · subst ht; simp [Matrix.mul_transvection_apply_same, sub_eq_add_neg]
  · simp [Matrix.transvection, Matrix.mul_apply, Matrix.single, Ne.symm ht, Matrix.one_apply]

theorem gsoVec_mul_transvection {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    {j i : Fin r} (hji : j < i) (q : ℤ) :
    gsoVec (B * (Matrix.GeneralLinearGroup.transvection j i hji.ne (-q) :
      Matrix (Fin r) (Fin r) ℤ)).colVec = gsoVec B.colVec := by
  set b := B.colVec; set b' := (B * (Matrix.GeneralLinearGroup.transvection j i hji.ne (-q) :
    Matrix (Fin r) (Fin r) ℤ)).colVec
  have hb' : ∀ t, b' t = if t = i then b i - (q : ℝ) • b j else b t :=
    colVec_mul_transvection B hji.ne q
  ext t : 1; refine gsoVec_eq_of_span_eq (le_antisymm ?_ ?_) ?_
  · rw [Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩; rw [hb' s]; split_ifs with hsi
    · subst hsi; exact Submodule.sub_mem _ (Submodule.subset_span ⟨s, hs, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji.trans hs, rfl⟩))
    · exact Submodule.subset_span ⟨s, hs, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩; by_cases hsi : s = i
    · subst hsi; rw [show b s = b' s + (q : ℝ) • b' j by simp [hb' s, hb' j, hji.ne]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨s, hs, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji.trans hs, rfl⟩))
    · rw [show b s = b' s by simp [hb' s, hsi]]; exact Submodule.subset_span ⟨s, hs, rfl⟩
  · rw [hb' t]; split_ifs with hti
    · subst hti
      rw [show b t - (q : ℝ) • b j - b t = (-(q : ℝ)) • b j by rw [sub_sub_cancel_left, neg_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩)
    · rw [sub_self]; exact Submodule.zero_mem _

theorem gsoMu_mul_transvection {m r : ℕ} {B : Matrix (Fin m) (Fin r) ℤ}
    (hB : LinearIndependent ℝ B.colVec) {j i : Fin r} (hji : j < i) (q : ℤ) (a c : Fin r) :
    gsoMu (B * (Matrix.GeneralLinearGroup.transvection j i hji.ne (-q) :
      Matrix (Fin r) (Fin r) ℤ)).colVec a c =
      if a = i then (if c = j then gsoMu B.colVec i j - (q : ℝ)
        else if j < c then gsoMu B.colVec i c
        else gsoMu B.colVec i c - (q : ℝ) * gsoMu B.colVec j c)
      else gsoMu B.colVec a c := by
  rw [gsoMu_def, gsoVec_mul_transvection B hji q, colVec_mul_transvection B hji.ne q a]
  by_cases hai : a = i
  · subst hai; simp only [↓reduceIte, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      sub_div, mul_div_assoc]; rw [← gsoMu_def, ← gsoMu_def]; split_ifs with hcj hjc
    · subst hcj; rw [gsoMu_self hB, mul_one]
    · rw [gsoMu_eq_zero_of_lt B.colVec hjc, mul_zero, sub_zero]
    · rfl
  · simp only [hai, ↓reduceIte, ← gsoMu_def]

theorem colVec_mul_swap {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (k l : Fin r) :
    (B * (Matrix.GeneralLinearGroup.swap ℤ k l : Matrix (Fin r) (Fin r) ℤ)).colVec =
      B.colVec ∘ Equiv.swap k l := by
  ext a i; change ((B * Matrix.swap ℤ k l) i a : ℝ) = (B i (Equiv.swap k l a) : ℝ)
  by_cases hak : a = k
  · subst hak; simp
  · by_cases hal : a = l
    · subst hal; simp
    · simp [Matrix.mul_swap_of_ne hak hal, Equiv.swap_apply_of_ne_of_ne hak hal]

theorem gsoVec_swap_of_lt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin d → E) {k : Fin d} (hk : k.1 + 1 < d) {t : Fin d} (ht : t < k) :
    gsoVec (b ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) t = gsoVec b t := by
  have hne : ∀ j : Fin d, j ≤ t → j ≠ k ∧ j ≠ ⟨k.1 + 1, hk⟩ := fun j hj ↦
    ⟨(hj.trans_lt ht).ne, Fin.ne_of_val_ne (by dsimp; have : j.1 < k.1 := hj.trans_lt ht; omega)⟩
  refine gsoVec_eq_of_span_eq ?_ (by
    simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne (hne t le_rfl).1 (hne t le_rfl).2,
      sub_self]; exact Submodule.zero_mem _)
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Function.comp]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ by
    rw [Equiv.swap_apply_of_ne_of_ne (hne j hj.le).1 (hne j hj.le).2]

theorem gsoVec_swap_of_gt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin d → E) {k : Fin d} (hk : k.1 + 1 < d) {t : Fin d} (ht : ⟨k.1 + 1, hk⟩ < t) :
    gsoVec (b ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) t = gsoVec b t := by
  let σ := Equiv.swap k ⟨k.1 + 1, hk⟩; have hkt : k < t := lt_trans (Nat.lt_succ_self k.1) ht
  have hmem : ∀ j < t, σ j < t := fun j hj ↦ by
    by_cases h1 : j = k
    · subst h1; simpa [σ] using ht
    · by_cases h2 : j = ⟨k.1 + 1, hk⟩
      · subst h2; simpa [σ] using hkt
      · simpa [σ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
  refine gsoVec_eq_of_span_eq ?_ (by simp [Function.comp,
    Equiv.swap_apply_of_ne_of_ne hkt.ne' ht.ne'])
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Function.comp]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨σ j, hmem j hj, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨σ j, hmem j hj, by simp [σ,
    hx]⟩⟩

/-! ### Bareiss Gram-Minor Recurrence -/

/-- Bordered Gram minor `det(G_{(0..l-1, i), (0..l-1, j)})` used in Bareiss updates. -/
def gramMinor {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (l : ℕ) (hl : l ≤ r)
    (i j : Fin r) : ℤ :=
  (Matrix.of fun a b : Fin (l + 1) ↦
    (Bᵀ * B) (if h : a.1 < l then ⟨a.1, lt_of_lt_of_le h hl⟩ else i)
             (if h : b.1 < l then ⟨b.1, lt_of_lt_of_le h hl⟩ else j)).det

private noncomputable def gsoProj {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (l : ℕ) (hl : l ≤ r)
    (i : Fin r) : EuclideanSpace ℝ (Fin m) :=
  B.colVec i - ∑ t : Fin l, gsoMu B.colVec i (Fin.castLE hl t) • gsoVec B.colVec (Fin.castLE hl t)

private lemma gsoProj_orthogonal {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (l : ℕ) (hl : l ≤ r) (i : Fin r) (t : Fin l) :
    inner ℝ (gsoProj B l hl i) (gsoVec B.colVec (Fin.castLE hl t)) = 0 := by
  rw [gsoProj, inner_sub_left, sum_inner,
    Finset.sum_eq_single t (fun s _ hst ↦ by
      rw [inner_smul_left, RCLike.conj_to_real,
        gsoVec_orthogonal B.colVec (fun h ↦ hst (Fin.castLE_injective hl h)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ t) h),
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, gsoMu_def,
    div_mul_cancel₀ _ (gsoVec_norm_sq_pos hB _).ne', sub_self]

private lemma norm_gsoProj_le {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (l : ℕ) (hl : l ≤ r) (i : Fin r) :
    ‖gsoProj B l hl i‖ ≤ ‖B.colVec i‖ := by
  let s := ∑ t : Fin l, gsoMu B.colVec i (Fin.castLE hl t) • gsoVec B.colVec (Fin.castLE hl t)
  have horth : inner ℝ (gsoProj B l hl i) s = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun t _ ↦ by
      rw [inner_smul_right, gsoProj_orthogonal B hB l hl i t, mul_zero]
  have hpyth : ‖B.colVec i‖ ^ 2 = ‖gsoProj B l hl i‖ ^ 2 + ‖s‖ ^ 2 := by
    rw [show B.colVec i = gsoProj B l hl i + s by simp [gsoProj, s], norm_add_sq_real, horth,
      mul_zero, add_zero]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖s‖])

private lemma gsoProj_self_eq_gsoVec {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (i : Fin r) :
    gsoProj B i.1 (Nat.le_of_lt i.2) i = gsoVec B.colVec i := by
  rw [gsoProj, gsoVec_eq_sub_sum]; congr 1
  exact Finset.sum_bij (fun t _ ↦ Fin.castLE (Nat.le_of_lt i.2) t)
    (fun t _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr t.2)) (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
    (fun a ha ↦ ⟨⟨a.1, Fin.lt_def.mp (Finset.mem_Iio.mp ha)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

theorem det_gramPrefix_pos {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (k : ℕ) (hk : k ≤ r) : 0 < (B.gramPrefix k hk).det := by
  have hR : (0 : ℝ) < ((B.gramPrefix k hk).det : ℝ) := by
    rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq]
    exact Finset.prod_pos fun _ _ ↦ gsoVec_norm_sq_pos hB _
  exact_mod_cast hR

theorem det_gramPrefix_succ_real {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    ((B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) =
      ((B.gramPrefix j.1 (Nat.le_of_lt j.2)).det : ℝ) * ‖gsoVec B.colVec j‖ ^ 2 := by
  rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq B (j.1 + 1) _,
    Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq B j.1 _, Fin.prod_univ_castSucc]; rfl

theorem det_gramPrefix_congr {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) {a b : ℕ}
    (ha : a ≤ r) (hb : b ≤ r) (h : a = b) : (B.gramPrefix a ha).det = (B.gramPrefix b hb).det := by
  subst h; rfl

private lemma gramMinor_cast_real {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (l : ℕ) (hl : l ≤ r) (i j : Fin r) :
    (gramMinor B l hl i j : ℝ) =
      ((B.gramPrefix l hl).det : ℝ) * inner ℝ (gsoProj B l hl i) (gsoProj B l hl j) := by
  let M : Matrix (Fin (l + 1)) (Fin (l + 1)) ℤ := Matrix.of fun a b ↦
    (Bᵀ * B) (if h : a.1 < l then ⟨a.1, lt_of_lt_of_le h hl⟩ else i)
             (if h : b.1 < l then ⟨b.1, lt_of_lt_of_le h hl⟩ else j)
  let mkR : Fin r → Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := fun idx ↦ Matrix.of fun a b ↦
    if hab : a < b then
      have ha : a.1 < r :=
        lt_of_lt_of_le (lt_of_lt_of_le (Fin.lt_def.mp hab) (Nat.le_of_lt_succ b.2)) hl
      if hb : b.1 < l then gsoMu B.colVec ⟨b.1, lt_of_lt_of_le hb hl⟩ ⟨a.1, ha⟩
      else gsoMu B.colVec idx ⟨a.1, ha⟩
    else if a = b then 1 else 0
  let D : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := Matrix.diagonal fun a ↦
    if ha : a.1 < l then ‖gsoVec B.colVec ⟨a.1, lt_of_lt_of_le ha hl⟩‖ ^ 2
    else inner ℝ (gsoProj B l hl i) (gsoProj B l hl j)
  have hcol : ∀ (idx : Fin r) (b : Fin (l + 1)),
      B.colVec (if h : b.1 < l then ⟨b.1, lt_of_lt_of_le h hl⟩ else idx) =
        (∑ t : Fin l, mkR idx t.castSucc b • gsoVec B.colVec (Fin.castLE hl t)) +
        mkR idx (Fin.last l) b • gsoProj B l hl idx := fun idx b ↦ by
    by_cases hb : b.1 < l
    · simp only [hb, ↓reduceDIte]
      have hblt : b < Fin.last l := Fin.lt_def.mpr hb
      rw [show mkR idx (Fin.last l) b = 0 by simp [mkR, not_lt_of_gt hblt, hblt.ne'],
        zero_smul, add_zero]
      let b' : Fin r := ⟨b.1, lt_of_lt_of_le hb hl⟩
      rw [eq_gsoVec_add_sum B.colVec b',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b.1, hb⟩ : Fin l)),
        show mkR idx (⟨b.1, hb⟩ : Fin l).castSucc b = 1 by
          have heq : (⟨b.1, hb⟩ : Fin l).castSucc = b := Fin.ext rfl; simp [mkR, heq], one_smul]
      congr 1
      have hterm : ∀ t ∈ Finset.univ.erase (⟨b.1, hb⟩ : Fin l),
          mkR idx t.castSucc b • gsoVec B.colVec (Fin.castLE hl t) =
          if t.1 < b.1 then gsoMu B.colVec b' (Fin.castLE hl t) • gsoVec B.colVec (Fin.castLE hl t)
          else 0 := fun t ht ↦ by
        split_ifs with htb
        · have hlt : t.castSucc < b := Fin.lt_def.mpr htb; simp [mkR, hlt, hb, b', Fin.castLE]
        · have hne : t.1 ≠ b.1 := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
          have hgt : b < t.castSucc := Fin.lt_def.mpr (by dsimp; omega)
          simp [mkR, not_lt_of_gt hgt, hgt.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]; symm
      exact Finset.sum_bij (fun (t : Fin l) _ ↦ Fin.castLE hl t)
        (fun _ ht ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_filter.mp ht).2))
        (fun _ _ _ _ h ↦ Fin.castLE_injective hl h)
        (fun a ha ↦ have ha' : a.1 < b.1 := Fin.lt_def.mp (Finset.mem_Iio.mp ha)
          ⟨⟨a.1, lt_trans ha' hb⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne ha'.ne, Finset.mem_univ _⟩, ha'⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · have hblast : b = Fin.last l := Fin.ext (by dsimp; omega)
      subst hblast; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [show mkR idx (Fin.last l) (Fin.last l) = 1 by simp [mkR], one_smul, gsoProj]
      have hsum : ∑ t : Fin l, mkR idx t.castSucc (Fin.last l) • gsoVec B.colVec (Fin.castLE hl t) =
          ∑ t : Fin l, gsoMu B.colVec idx (Fin.castLE hl t) • gsoVec B.colVec (Fin.castLE hl t) :=
        Finset.sum_congr rfl fun t _ ↦ by
          have hlt : t.castSucc < Fin.last l := Fin.lt_def.mpr t.2; simp [mkR, hlt, Fin.castLE]
      rw [hsum]; abel
  have hM_eq : M.map (Int.cast : ℤ → ℝ) = (mkR i)ᵀ * D * mkR j := by
    ext p q
    rw [Matrix.map_apply, show (M p q : ℝ) = inner ℝ
        (B.colVec (if h : p.1 < l then ⟨p.1, lt_of_lt_of_le h hl⟩ else i))
        (B.colVec (if h : q.1 < l then ⟨q.1, lt_of_lt_of_le h hl⟩ else j)) by
      simp [M, Matrix.inner_colVec], hcol i p, hcol j q,
      inner_add_left, inner_add_right, inner_add_right]
    have hc1 : inner ℝ (∑ t : Fin l, mkR i t.castSucc p • gsoVec B.colVec (Fin.castLE hl t))
        (mkR j (Fin.last l) q • gsoProj B l hl j) = 0 := by
      rw [sum_inner]; exact Finset.sum_eq_zero fun t _ ↦ by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm,
          gsoProj_orthogonal B hB l hl j t, mul_zero, mul_zero]
    have hc2 : inner ℝ (mkR i (Fin.last l) p • gsoProj B l hl i)
        (∑ t : Fin l, mkR j t.castSucc q • gsoVec B.colVec (Fin.castLE hl t)) = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun t _ ↦ by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          gsoProj_orthogonal B hB l hl i t, mul_zero, mul_zero]
    rw [hc1, hc2, add_zero, zero_add, sum_inner, Finset.sum_congr rfl fun t _ ↦ by
      rw [inner_sum, Finset.sum_eq_single t (fun s _ hst ↦ by
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            gsoVec_orthogonal B.colVec (fun h ↦ hst (Fin.castLE_injective hl h).symm),
            mul_zero, mul_zero]) (fun h ↦ absurd (Finset.mem_univ t) h),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq],
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [Fin.castLE]; ring
    · ring
  have hdet_mkR : ∀ idx : Fin r, (mkR idx).det = 1 := fun idx ↦ by
    rw [Matrix.det_of_isUpperTriangular fun a b hba ↦ by
      change b < a at hba; simp [mkR, not_lt_of_gt hba, hba.ne']]
    exact Finset.prod_eq_one fun a _ ↦ by simp [mkR]
  change (M.det : ℝ) = _
  rw [Int.cast_det M, hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_mkR i,
    hdet_mkR j, one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
  rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq B l hl]; rfl

private lemma gramMinor_diag_eq {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (i : Fin r) :
    gramMinor B i.1 (Nat.le_of_lt i.2) i i =
      (B.gramPrefix (i.1 + 1) (Nat.succ_le_of_lt i.2)).det := by
  have hR : (gramMinor B i.1 (Nat.le_of_lt i.2) i i : ℝ) =
      ((B.gramPrefix (i.1 + 1) (Nat.succ_le_of_lt i.2)).det : ℝ) := by
    rw [gramMinor_cast_real B hB i.1 (Nat.le_of_lt i.2) i i, gsoProj_self_eq_gsoVec,
      real_inner_self_eq_norm_sq, det_gramPrefix_succ_real]
  exact_mod_cast hR

theorem gramMinor_offdiag_cast_real {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (i j : Fin r) :
    (gramMinor B j.1 (Nat.le_of_lt j.2) i j : ℝ) =
      ((B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) * gsoMu B.colVec i j := by
  rw [gramMinor_cast_real B hB j.1 (Nat.le_of_lt j.2) i j, gsoProj_self_eq_gsoVec, gsoProj,
    inner_sub_left, sum_inner, Finset.sum_eq_zero (fun t _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real,
        gsoVec_orthogonal B.colVec (Fin.ne_of_val_ne (by dsimp [Fin.castLE]; omega)), mul_zero]),
    sub_zero, det_gramPrefix_succ_real, gsoMu_def]
  field_simp [norm_ne_zero_iff.mpr (gsoVec_ne_zero hB j)]

private lemma gramMinor_succ_identity {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (l : ℕ) (hl : l < r) (i j : Fin r) :
    (B.gramPrefix l (Nat.le_of_lt hl)).det * gramMinor B (l + 1) (Nat.succ_le_of_lt hl) i j =
      (B.gramPrefix (l + 1) (Nat.succ_le_of_lt hl)).det * gramMinor B l (Nat.le_of_lt hl) i j -
        gramMinor B l (Nat.le_of_lt hl) i ⟨l, hl⟩ * gramMinor B l (Nat.le_of_lt hl) j ⟨l, hl⟩ := by
  have hR : (((B.gramPrefix l (Nat.le_of_lt hl)).det *
      gramMinor B (l + 1) (Nat.succ_le_of_lt hl) i j : ℤ) : ℝ) =
      (((B.gramPrefix (l + 1) (Nat.succ_le_of_lt hl)).det * gramMinor B l (Nat.le_of_lt hl) i j -
        gramMinor B l (Nat.le_of_lt hl) i ⟨l, hl⟩ *
          gramMinor B l (Nat.le_of_lt hl) j ⟨l, hl⟩ : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    let fl : Fin r := ⟨l, hl⟩
    have hlast : Fin.castLE (Nat.succ_le_of_lt hl) (Fin.last l) = fl := Fin.ext rfl
    have hstep : ∀ idx : Fin r, gsoProj B l (Nat.le_of_lt hl) idx =
        gsoProj B (l + 1) (Nat.succ_le_of_lt hl) idx +
          gsoMu B.colVec idx fl • gsoVec B.colVec fl := fun idx ↦ by
      simp only [gsoProj, Fin.sum_univ_castSucc, hlast]; abel
    have hinner : inner ℝ (gsoProj B l (Nat.le_of_lt hl) i) (gsoProj B l (Nat.le_of_lt hl) j) =
        inner ℝ (gsoProj B (l + 1) (Nat.succ_le_of_lt hl) i)
          (gsoProj B (l + 1) (Nat.succ_le_of_lt hl) j) +
        gsoMu B.colVec i fl * gsoMu B.colVec j fl * ‖gsoVec B.colVec fl‖ ^ 2 := by
      conv_lhs => rw [hstep i, hstep j]
      have ho1 : inner ℝ (gsoProj B (l + 1) (Nat.succ_le_of_lt hl) i) (gsoVec B.colVec fl) = 0 := by
        simpa [hlast] using gsoProj_orthogonal B hB (l + 1) (Nat.succ_le_of_lt hl) i (Fin.last l)
      have ho2 : inner ℝ (gsoVec B.colVec fl) (gsoProj B (l + 1) (Nat.succ_le_of_lt hl) j) = 0 := by
        rw [real_inner_comm]
        simpa [hlast] using gsoProj_orthogonal B hB (l + 1) (Nat.succ_le_of_lt hl) j (Fin.last l)
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, ho1, mul_zero,
        add_zero, inner_smul_left, RCLike.conj_to_real, ho2, mul_zero, zero_add, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
    rw [gramMinor_cast_real B hB (l + 1) (Nat.succ_le_of_lt hl) i j,
      gramMinor_cast_real B hB l (Nat.le_of_lt hl) i j, gramMinor_offdiag_cast_real B hB i fl,
      gramMinor_offdiag_cast_real B hB j fl, hinner,
      show ((B.gramPrefix (fl.1 + 1) (Nat.succ_le_of_lt fl.2)).det : ℝ) =
        ((B.gramPrefix l (Nat.le_of_lt hl)).det : ℝ) * ‖gsoVec B.colVec fl‖ ^ 2 from
        det_gramPrefix_succ_real B fl]; ring
  exact_mod_cast hR

private lemma gramMinor_natAbs_le {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) {M_d M_b : ℕ}
    (hMd : ∀ k (hk : k ≤ r), (B.gramPrefix k hk).det ≤ (M_d : ℤ))
    (hMb : ∀ t : Fin r, ‖B.colVec t‖ ^ 2 ≤ (M_b : ℝ))
    (l : ℕ) (hl : l ≤ r) (i j : Fin r) : (gramMinor B l hl i j).natAbs ≤ M_d * M_b := by
  refine natAbs_le_of_cast_le ?_
  rw [gramMinor_cast_real B hB l hl i j, abs_mul,
    abs_of_pos (by exact_mod_cast det_gramPrefix_pos B hB l hl)]
  have hd_le : ((B.gramPrefix l hl).det : ℝ) ≤ (M_d : ℝ) := by exact_mod_cast hMd l hl
  have hp : ∀ idx, ‖gsoProj B l hl idx‖ ≤ Real.sqrt (M_b : ℝ) := fun idx ↦
    (norm_gsoProj_le B hB l hl idx).trans
      (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hMb idx))
  have hcs : |inner ℝ (gsoProj B l hl i) (gsoProj B l hl j)| ≤ (M_b : ℝ) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hp i) (hp j) (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg M_b)))
  exact (mul_le_mul hd_le hcs (abs_nonneg _) (Nat.cast_nonneg M_d)).trans_eq (by push_cast; rfl)

end GSOHelpers

/-! ## Exact-Integer LLL Algorithm (Incremental Bareiss) -/

section IntLLL

/-- State of the exact-integer LLL basis reduction algorithm on an `m × r` integer matrix. -/
structure IntLLLState (m r : ℕ) where
  /-- Current integer basis matrix. -/
  B : Matrix (Fin m) (Fin r) ℤ
  /-- Exact leading principal Gram determinants `d l = det(gramPrefix B l)` for `l ≤ k`. -/
  d : Fin (r + 1) → ℤ
  /-- Exact scaled Gram–Schmidt coefficients `lam i j = d (j + 1) * μ_{i, j}` for `j < i < k`. -/
  lam : Fin r → Fin r → ℤ
  /-- Current LLL loop index (`0 ≤ k ≤ r`). -/
  k : ℕ
  /-- Cumulative integer arithmetic operation count (`+`, `-`, `*`, `/`). -/
  ops : ℕ
  /-- Maximum `Int.natAbs` over all integer operands and results touched so far. -/
  maxAbs : ℕ
  /-- Number of adjacent basis swaps executed so far. -/
  swaps : ℕ

/-! ### Exact-Integer Bareiss Row Update -/

private def trackedDot {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (i j : Fin r) :
    ℕ → ℤ × IntCost
  | 0 => (0, ⟨0, 0⟩)
  | s + 1 =>
    let (acc, c) := trackedDot B i j s
    if hs : s < m then
      let a := B ⟨s, hs⟩ i; let b := B ⟨s, hs⟩ j; let p := a * b
      (acc + p, trackOp (trackOp c a b p) acc p (acc + p))
    else (acc, c)

private def bareissLoop {r : ℕ} (d : Fin (r + 1) → ℤ) (lam : Fin r → Fin r → ℤ)
    (i j : Fin r) (u0 : ℤ) (c0 : IntCost) : ℕ → ℤ × IntCost
  | 0 => (u0, c0)
  | l + 1 =>
    let (u, c) := bareissLoop d lam i j u0 c0 l
    if hl : l < r then
      op4DivSub c (d ⟨l + 1, Nat.succ_lt_succ hl⟩) u (lam i ⟨l, hl⟩) (lam j ⟨l, hl⟩)
        (d ⟨l, Nat.lt_succ_of_lt hl⟩)
    else (u, c)

/-- Exact-integer Bareiss computation of row `i` (`lam i j` for `j < i` and `d (i + 1)`). -/
def computeRow {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (i : Fin r) :
    ℕ → (Fin (r + 1) → ℤ) × (Fin r → Fin r → ℤ) × IntCost →
      (Fin (r + 1) → ℤ) × (Fin r → Fin r → ℤ) × IntCost
  | 0, acc => acc
  | j + 1, acc =>
    let (d, lam, c) := computeRow B i j acc
    if hj : j ≤ i.1 then
      let jf : Fin r := ⟨j, Nat.lt_of_le_of_lt hj i.2⟩
      let (u0, cDot) := trackedDot B i jf m
      let (u, cEnd) := bareissLoop d lam i jf u0 ⟨c.ops + cDot.ops, max c.maxAbs cDot.maxAbs⟩ j
      if j < i.1 then (d, fun a b ↦ if a = i ∧ b = jf then u else lam a b, cEnd)
      else (fun a ↦ if a = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ then u else d a, lam, cEnd)
    else (d, lam, c)

section RowProofs
variable {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (hB : LinearIndependent ℝ B.colVec)
  {M_d M Bnd : ℕ} (hMd1 : 1 ≤ M_d) (hMdM : M_d ≤ M) (hBnd : 2 * M ^ 4 ≤ Bnd)
  (hMd : ∀ k (hk : k ≤ r), (B.gramPrefix k hk).det ≤ (M_d : ℤ))
  (hMb : ∀ t : Fin r, ‖B.colVec t‖ ^ 2 ≤ (M : ℝ))

include hMb in
private lemma trackedDot_spec (i j : Fin r) (s : ℕ) (hs : s ≤ m) :
    (trackedDot B i j s).1 = ∑ t : Fin s, B (Fin.castLE hs t) i * B (Fin.castLE hs t) j ∧
    (trackedDot B i j s).2.ops ≤ 2 * s ∧ (trackedDot B i j s).2.maxAbs ≤ M := by
  have hpart : ∀ k (hk : k ≤ m),
      (∑ t : Fin k, B (Fin.castLE hk t) i * B (Fin.castLE hk t) j).natAbs ≤ M := fun k hk ↦ by
    refine natAbs_le_of_cast_le ?_
    have htri : |(∑ t : Fin k, (B (Fin.castLE hk t) i : ℝ) * (B (Fin.castLE hk t) j : ℝ))| ≤
        ∑ t : Fin m, |(B t i : ℝ)| * |(B t j : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]
      let emb : Fin k ↪ Fin m := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
      rw [show (∑ t : Fin k, |(B (Fin.castLE hk t) i : ℝ)| * |(B (Fin.castLE hk t) j : ℝ)|) =
          ∑ t ∈ Finset.univ.map emb, |(B t i : ℝ)| * |(B t j : ℝ)| by rw [Finset.sum_map]; rfl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun t ↦ |(B t i : ℝ)|) (fun t ↦ |(B t j : ℝ)|)
    simp_rw [sq_abs] at hcs
    have hnorm : ∀ col, ∑ t : Fin m, (B t col : ℝ) ^ 2 = ‖B.colVec col‖ ^ 2 := fun col ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [Matrix.colVec_apply]
    rw [hnorm i, hnorm j] at hcs
    simpa [Int.cast_sum, Int.cast_mul] using htri.trans
      ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg M)).mp
        (hcs.trans (by nlinarith [hMb i, hMb j, sq_nonneg ‖B.colVec i‖, sq_nonneg ‖B.colVec j‖])))
  have hentry : ∀ (t : Fin m) (col : Fin r), (B t col).natAbs ≤ M := fun t col ↦
    natAbs_le_of_cast_le ((abs_entry_le_norm_colVec B t col).trans
      (norm_le_of_norm_sq_le_nat (norm_nonneg _) (hMb col)))
  have hprod : ∀ t : Fin m, (B t i * B t j).natAbs ≤ M := fun t ↦
    natAbs_le_of_cast_le (by
      rw [Int.cast_mul, abs_mul]
      exact (mul_le_mul (abs_entry_le_norm_colVec B t i) (abs_entry_le_norm_colVec B t j)
        (abs_nonneg _) (norm_nonneg _)).trans
        ((sq_le_sq₀ (by positivity) (Nat.cast_nonneg M)).mp
          (by rw [mul_pow]; nlinarith [hMb i, hMb j, sq_nonneg ‖B.colVec i‖,
            sq_nonneg ‖B.colVec j‖])))
  induction s with
  | zero => exact ⟨by simp [trackedDot], by simp [trackedDot], by simp [trackedDot]⟩
  | succ s ih =>
    have hs' : s < m := Nat.lt_of_succ_le hs
    obtain ⟨hv, ho, hm⟩ := ih (Nat.le_of_succ_le hs); simp only [trackedDot, hs', ↓reduceDIte]
    have hsum : (trackedDot B i j s).1 + B ⟨s, hs'⟩ i * B ⟨s, hs'⟩ j =
        ∑ t : Fin (s + 1), B (Fin.castLE hs t) i * B (Fin.castLE hs t) j := by
      rw [hv, Fin.sum_univ_castSucc]; rfl
    exact ⟨hsum, by simp only [trackOp]; omega, trackOp_maxAbs_le (trackOp_maxAbs_le hm
      (hentry ⟨s, hs'⟩ i) (hentry ⟨s, hs'⟩ j) (hprod ⟨s, hs'⟩))
      (hv ▸ hpart s (Nat.le_of_succ_le hs)) (hprod ⟨s, hs'⟩) (hsum ▸ hpart (s + 1) hs)⟩

include hB hMd1 hMdM hBnd hMd hMb in
private lemma bareissLoop_spec (d : Fin (r + 1) → ℤ) (lam : Fin r → Fin r → ℤ) (i j : Fin r)
    (t : ℕ) (ht : t ≤ r)
    (hd : ∀ l (hl : l ≤ t), d ⟨l, Nat.lt_succ_of_le (hl.trans ht)⟩ =
      (B.gramPrefix l (hl.trans ht)).det)
    (hlam : ∀ l (hl : l < t),
      lam i ⟨l, lt_of_lt_of_le hl ht⟩ =
        gramMinor B l (Nat.le_of_lt (lt_of_lt_of_le hl ht)) i ⟨l, lt_of_lt_of_le hl ht⟩ ∧
      lam j ⟨l, lt_of_lt_of_le hl ht⟩ =
        gramMinor B l (Nat.le_of_lt (lt_of_lt_of_le hl ht)) j ⟨l, lt_of_lt_of_le hl ht⟩)
    (c0 : IntCost) (hc0 : c0.maxAbs ≤ Bnd) :
    (bareissLoop d lam i j ((Bᵀ * B) i j) c0 t).1 = gramMinor B t ht i j ∧
    (bareissLoop d lam i j ((Bᵀ * B) i j) c0 t).2.ops ≤ c0.ops + 4 * t ∧
    (bareissLoop d lam i j ((Bᵀ * B) i j) c0 t).2.maxAbs ≤ Bnd := by
  have hM1 : 1 ≤ M := hMd1.trans hMdM
  have hM2_le : M ^ 2 ≤ Bnd := by
    have := Nat.pow_le_pow_right hM1 (show 2 ≤ 4 by norm_num); omega
  have hM_le : M ≤ Bnd := (Nat.le_self_pow two_ne_zero M).trans hM2_le
  have hgm : ∀ l (hl : l ≤ r) (a b : Fin r), (gramMinor B l hl a b).natAbs ≤ M ^ 2 := fun l hl a b ↦
    (gramMinor_natAbs_le B hB hMd hMb l hl a b).trans
      (by rw [sq]; exact Nat.mul_le_mul_right M hMdM)
  induction t with
  | zero => exact ⟨by simp [bareissLoop, gramMinor], by simp [bareissLoop], hc0⟩
  | succ t ih =>
    have htr : t < r := Nat.lt_of_succ_le ht
    obtain ⟨hu, hops, hmax⟩ := ih (Nat.le_of_succ_le ht) (fun l hl ↦ hd l (Nat.le_succ_of_le hl))
      (fun l hl ↦ hlam l (Nat.lt_succ_of_le hl.le))
    simp only [bareissLoop, htr, ↓reduceDIte]
    have hdl := hd t (Nat.le_succ t); have hdl1 := hd (t + 1) le_rfl
    obtain ⟨hli, hlj⟩ := hlam t (Nat.lt_succ_self t)
    have hdl_pos := det_gramPrefix_pos B hB t (Nat.le_of_lt htr)
    have hq_eq : (d ⟨t + 1, Nat.succ_lt_succ htr⟩ * (bareissLoop d lam i j ((Bᵀ * B) i j) c0 t).1 -
        lam i ⟨t, htr⟩ * lam j ⟨t, htr⟩) / d ⟨t, Nat.lt_succ_of_lt htr⟩ =
        gramMinor B (t + 1) ht i j := by
      rw [hdl, hdl1, hu, hli, hlj, ← gramMinor_succ_identity B hB t htr i j,
        Int.mul_ediv_cancel_left _ hdl_pos.ne']
    have h1 := op4DivSub_spec (A1 := M ^ 2) (B1 := M ^ 2) (A2 := M ^ 2) (B2 := M ^ 2)
      (D := M) (Q := M ^ 2) (Bnd := Bnd) hmax
      (by have := hMd (t + 1) ht; have := det_gramPrefix_pos B hB (t + 1) ht
          rw [hdl1]; exact (show _ ≤ M by omega).trans (Nat.le_self_pow two_ne_zero M))
      (hu ▸ hgm t (Nat.le_of_lt htr) i j) (hli ▸ hgm t (Nat.le_of_lt htr) i ⟨t, htr⟩)
      (hlj ▸ hgm t (Nat.le_of_lt htr) j ⟨t, htr⟩)
      (by have := hMd t (Nat.le_of_lt htr); rw [hdl]; omega)
      (hq_eq ▸ hgm (t + 1) ht i j) hM2_le hM2_le hM2_le hM2_le hM_le hM2_le
      (by linarith [show M ^ 2 * M ^ 2 + M ^ 2 * M ^ 2 = 2 * M ^ 4 by ring])
    exact ⟨hq_eq ▸ h1.1, by omega, h1.2.2⟩

include hB hMd1 hMdM hBnd hMd hMb in
theorem computeRow_spec (i : Fin r) (t : ℕ) (ht : t ≤ i.1 + 1)
    (d₀ : Fin (r + 1) → ℤ) (lam₀ : Fin r → Fin r → ℤ) (c₀ : IntCost)
    (hd₀ : ∀ l (hl : l ≤ i.1), d₀ ⟨l, Nat.lt_succ_of_le (hl.trans (Nat.le_of_lt i.2))⟩ =
      (B.gramPrefix l (hl.trans (Nat.le_of_lt i.2))).det)
    (hlam₀ : ∀ a b : Fin r, a.1 < i.1 → b < a →
      (lam₀ a b : ℝ) = (d₀ ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu B.colVec a b)
    (hc₀ : c₀.maxAbs ≤ Bnd) :
    let res := computeRow B i t (d₀, lam₀, c₀)
    (∀ l (hl : l ≤ i.1), res.1 ⟨l, Nat.lt_succ_of_le (hl.trans (Nat.le_of_lt i.2))⟩ =
      (B.gramPrefix l (hl.trans (Nat.le_of_lt i.2))).det) ∧
    (t = i.1 + 1 → res.1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ =
      (B.gramPrefix (i.1 + 1) (Nat.succ_le_of_lt i.2)).det) ∧
    (∀ a b : Fin r, a.1 < i.1 → b < a → res.2.1 a b = lam₀ a b) ∧
    (∀ b : Fin r, b.1 < t → b < i → res.2.1 i b = gramMinor B b.1 (Nat.le_of_lt b.2) i b) ∧
    res.2.2.ops ≤ c₀.ops + t * (2 * m + 4 * r) ∧ res.2.2.maxAbs ≤ Bnd := by
  have hM1 : 1 ≤ M := hMd1.trans hMdM
  have hM_Bnd : M ≤ Bnd :=
    ((Nat.le_self_pow (by norm_num : 4 ≠ 0) M).trans (by omega)).trans hBnd
  have hlam₀_gm : ∀ a b : Fin r, a.1 < i.1 → b < a →
      lam₀ a b = gramMinor B b.1 (Nat.le_of_lt b.2) a b := fun a b ha hba ↦ by
    have hR : (lam₀ a b : ℝ) = (gramMinor B b.1 (Nat.le_of_lt b.2) a b : ℝ) := by
      rw [hlam₀ a b ha hba, gramMinor_offdiag_cast_real B hB a b,
        hd₀ (b.1 + 1) (by have : b.1 < a.1 := hba; omega)]
    exact_mod_cast hR
  induction t with
  | zero => exact ⟨hd₀, fun h ↦ by omega, fun _ _ _ _ ↦ rfl, fun _ hb _ ↦ by omega,
      by simp [computeRow], hc₀⟩
  | succ j ih =>
    have hji : j ≤ i.1 := Nat.le_of_succ_le_succ ht
    obtain ⟨hd_p, _, hlam_p, hlam_i, hops_p, hmax_p⟩ := ih (Nat.le_of_succ_le ht)
    simp only [computeRow, hji, ↓reduceDIte]
    set res0 := computeRow B i j (d₀, lam₀, c₀); let jf : Fin r := ⟨j, Nat.lt_of_le_of_lt hji i.2⟩
    obtain ⟨hdot_v, hdot_o, hdot_m⟩ := trackedDot_spec B hMb i jf m le_rfl
    have hdot_eq : (trackedDot B i jf m).1 = (Bᵀ * B) i jf := by
      rw [hdot_v]; simp [Matrix.mul_apply]
    have hbl := bareissLoop_spec B hB hMd1 hMdM hBnd hMd hMb res0.1 res0.2.1 i jf j
      (Nat.le_of_lt jf.2) (fun l hl ↦ hd_p l (hl.trans hji))
      (fun l hl ↦ ⟨hlam_i ⟨l, lt_of_lt_of_le hl (Nat.le_of_lt jf.2)⟩ hl
        (Fin.lt_def.mpr (lt_of_lt_of_le hl hji)),
        if hji_lt : j < i.1 then by
          rw [hlam_p jf ⟨l, lt_of_lt_of_le hl (Nat.le_of_lt jf.2)⟩ hji_lt (Fin.lt_def.mpr hl)]
          exact hlam₀_gm jf ⟨l, lt_of_lt_of_le hl (Nat.le_of_lt jf.2)⟩ hji_lt (Fin.lt_def.mpr hl)
        else by
          have hjeq : jf = i := Fin.ext (by dsimp [jf]; omega)
          simpa [hjeq] using hlam_i ⟨l, lt_of_lt_of_le hl (Nat.le_of_lt jf.2)⟩ hl
            (Fin.lt_def.mpr (lt_of_lt_of_le hl hji))⟩)
      ⟨res0.2.2.ops + (trackedDot B i jf m).2.ops,
        max res0.2.2.maxAbs (trackedDot B i jf m).2.maxAbs⟩
      (max_le hmax_p (hdot_m.trans hM_Bnd))
    rw [← hdot_eq] at hbl
    have hops_e : (bareissLoop res0.1 res0.2.1 i jf (trackedDot B i jf m).1
        ⟨res0.2.2.ops + (trackedDot B i jf m).2.ops,
          max res0.2.2.maxAbs (trackedDot B i jf m).2.maxAbs⟩ j).2.ops ≤
        c₀.ops + (j + 1) * (2 * m + 4 * r) := by
      have hjr : j ≤ r := Nat.le_of_lt jf.2; nlinarith [hbl.2.1]
    split_ifs with hlt
    · refine ⟨hd_p, fun h ↦ by omega, fun a b hai hba ↦ ?_, fun b hbt hbi ↦ ?_, hops_e, hbl.2.2⟩
      · simp [Fin.ne_of_val_ne (by omega : a.1 ≠ i.1), hlam_p a b hai hba]
      · by_cases hbj : b = jf
        · subst hbj; simpa [jf] using hbl.1
        · have hne : b ≠ ⟨j, Nat.lt_of_le_of_lt hji i.2⟩ := hbj
          have hblt : b.1 < j := by have : b.1 ≠ j := fun h ↦ hbj (Fin.ext h); omega
          simp [hne, hlam_i b hblt hbi]
    · have hjeq : j = i.1 := by omega
      have hjfeq : jf = i := Fin.ext hjeq
      refine ⟨fun l hl ↦ ?_, fun _ ↦ ?_, hlam_p, fun b _ hbi ↦ hlam_i b (by
        have : b.1 < i.1 := hbi; omega) hbi, hops_e, hbl.2.2⟩
      · have hne : (⟨l, Nat.lt_succ_of_le (hl.trans (Nat.le_of_lt i.2))⟩ : Fin (r + 1)) ≠
            ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [hne, hd_p l hl]
      · simp only [↓reduceIte]
        have h1 := hbl.1; dsimp only [jf] at h1; rw [h1]
        simpa [hjfeq, hjeq] using gramMinor_diag_eq B hB i

end RowProofs

end IntLLL

end Papers.arxiv_1008_3596
