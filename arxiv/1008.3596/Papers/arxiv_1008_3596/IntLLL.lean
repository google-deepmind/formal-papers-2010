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

public import Papers.arxiv_1008_3596.IntLLLBareiss

/-!
# Exact-Integer LLL Basis Reduction Algorithm

Verified exact-integer LLL basis reduction algorithm (Lenstra–Lenstra–Lovász 1982, Section 1,
with incremental Bareiss updates): size reduction (`intLLLReduce`, `intLLLReduceCol`), Lovász
exchange check, adjacent-swap potential decrease, main loop (`intLLL`), and full correctness,
arithmetic-operation, and integer-magnitude bounds (`intLLL_spec`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1008_3596

open ZLattice
open scoped Matrix

section IntLLL

/-! ### Exact-Integer Size-Reduction Step -/

private lemma natAbs_mul_le {a b : ℤ} {A B : ℕ} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) :
    (a * b).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

private lemma int_ediv_round_bounds (lj dk1 : ℤ) (hdk : 0 < dk1) :
    let q := (2 * lj + dk1) / (2 * dk1)
    2 * (lj - q * dk1).natAbs ≤ dk1.natAbs ∧
    2 * q.natAbs * dk1.natAbs ≤ 2 * lj.natAbs + dk1.natAbs := by
  dsimp only; set q := (2 * lj + dk1) / (2 * dk1); set rem := (2 * lj + dk1) % (2 * dk1)
  have hdiv : 2 * dk1 * q + rem = 2 * lj + dk1 := Int.mul_ediv_add_emod (2 * lj + dk1) (2 * dk1)
  have hr0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have hr1 : rem < 2 * dk1 := Int.emod_lt_of_pos _ (by omega)
  set p := q * dk1; have hp : 2 * p + rem = 2 * lj + dk1 := by linarith
  have h2 : 2 * p.natAbs ≤ 2 * lj.natAbs + dk1.natAbs := by omega
  rw [show p.natAbs = q.natAbs * dk1.natAbs from Int.natAbs_mul q dk1] at h2
  exact ⟨by omega, by linarith⟩

/-- Exact-integer size-reduction of column `k` against column `j` (`j < k`). -/
def intLLLReduce {m r : ℕ} (st : IntLLLState m r) (k j : Fin r) : IntLLLState m r :=
  let dk1 := st.d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩; let lj := st.lam k j
  let a1 := 2 * lj; let c1 := trackOp ⟨st.ops, st.maxAbs⟩ 2 lj a1
  let a2 := a1 + dk1; let c2 := trackOp c1 a1 dk1 a2
  let b1 := 2 * dk1; let c3 := trackOp c2 2 dk1 b1
  let q := a2 / b1; let c4 := trackOp c3 a2 b1 q
  let c5 := trackedVecSub (fun s ↦ if h : s < m then st.B ⟨s, h⟩ k else 0)
    (fun s ↦ if h : s < m then st.B ⟨s, h⟩ j else 0) q c4 m
  let (lj', c7) := op2Sub c5 lj q dk1
  let c8 := trackedVecSub (fun s ↦ if h : s < r then st.lam k ⟨s, h⟩ else 0)
    (fun s ↦ if h : s < r then st.lam j ⟨s, h⟩ else 0) q c7 j.1
  let B' : Matrix (Fin m) (Fin r) ℤ := Matrix.of fun t col ↦
    if col = k then st.B t k - q * st.B t j else st.B t col
  let lam' : Fin r → Fin r → ℤ := fun a b ↦
    if a = k then (if b = j then lj' else if b < j then st.lam k b - q * st.lam j b else st.lam k b)
    else st.lam a b
  { st with B := B', lam := lam', ops := c8.ops, maxAbs := c8.maxAbs }

/-- Size-reduce column `k` against columns `t - 1, t - 2, ..., 0`. -/
def intLLLReduceCol {m r : ℕ} (st : IntLLLState m r) (k : Fin r) : ℕ → IntLLLState m r
  | 0 => st
  | t + 1 =>
    if htk : t < k.1 then intLLLReduceCol (intLLLReduce st k ⟨t, lt_trans htk k.2⟩) k t else st

private lemma lam_natAbs_le_of_norm {m r : ℕ} {B : Matrix (Fin m) (Fin r) ℤ}
    (hB : LinearIndependent ℝ B.colVec) {M_d L M : ℕ}
    (hMd : ∀ l (hl : l ≤ r), (B.gramPrefix l hl).det ≤ (M_d : ℤ))
    (hMdM : M_d ≤ M) (i j : Fin r) (hi : ‖B.colVec i‖ ≤ (L : ℝ))
    {v : ℤ} (hv : (v : ℝ) = ((B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) *
      gsoMu B.colVec i j) : v.natAbs ≤ M ^ 2 * L := by
  refine natAbs_le_of_cast_le ?_
  have hd_pos := det_gramPrefix_pos B hB j.1 (Nat.le_of_lt j.2)
  have hdj_eq : ((B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) * gsoMu B.colVec i j =
      ((B.gramPrefix j.1 (Nat.le_of_lt j.2)).det : ℝ) * inner ℝ (B.colVec i) (gsoVec B.colVec j)
        := by
    rw [det_gramPrefix_succ_real B j, gsoMu_def]
    field_simp [norm_ne_zero_iff.mpr (gsoVec_ne_zero hB j)]
  rw [hv, hdj_eq, abs_mul, abs_of_pos (by exact_mod_cast hd_pos)]
  have hd_le : ((B.gramPrefix j.1 (Nat.le_of_lt j.2)).det : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (hMd j.1 (Nat.le_of_lt j.2)).trans (by exact_mod_cast hMdM)
  have hgj : ‖gsoVec B.colVec j‖ ≤ (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((B.gramPrefix j.1 (Nat.le_of_lt j.2)).det : ℝ) := by exact_mod_cast hd_pos
    have h2 : ((B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (hMd (j.1 + 1) (Nat.succ_le_of_lt j.2)).trans (by exact_mod_cast hMdM)
    have hratio := det_gramPrefix_succ_real B j
    exact norm_le_of_norm_sq_le_nat (norm_nonneg _) (by nlinarith [sq_nonneg ‖gsoVec B.colVec j‖])
  exact (mul_le_mul hd_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hi hgj (norm_nonneg _) (Nat.cast_nonneg L)))
    (abs_nonneg _) (Nat.cast_nonneg M)).trans_eq (by push_cast; ring)

section ReduceProofs
variable {m r : ℕ} (st : IntLLLState m r) (hB : LinearIndependent ℝ st.B.colVec)
  {M_d M L Bnd : ℕ} (hMd1 : 1 ≤ M_d) (hMdM : M_d ≤ M) (hL1 : 1 ≤ L)
  (k j : Fin r) (hjk : j < k)
  (hd : ∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 →
    st.d l = (st.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det)
  (hMd : ∀ l (hl : l ≤ r), (st.B.gramPrefix l hl).det ≤ (M_d : ℤ))
  (hlam : ∀ a b : Fin r, a.1 ≤ k.1 → b < a →
    (st.lam a b : ℝ) = (st.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st.B.colVec a b)

include hB hjk hd hlam in
private lemma intLLLReduce_alg :
    let dk1 := st.d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    let q := (2 * st.lam k j + dk1) / (2 * dk1)
    let st' := intLLLReduce st k j
    st'.B = st.B * (Matrix.GeneralLinearGroup.transvection j k hjk.ne (-q) :
      Matrix (Fin r) (Fin r) ℤ) ∧
    gsoVec st'.B.colVec = gsoVec st.B.colVec ∧ st'.d = st.d ∧ st'.k = st.k ∧ st'.swaps = st.swaps ∧
    (∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 →
      st'.d l = (st'.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det) ∧
    (∀ a b : Fin r, a.1 ≤ k.1 → b < a →
      (st'.lam a b : ℝ) = (st'.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st'.B.colVec a b) ∧
    |gsoMu st'.B.colVec k j| ≤ 1 / 2 ∧
    (∀ b : Fin r, j < b → gsoMu st'.B.colVec k b = gsoMu st.B.colVec k b) ∧
    (∀ a b : Fin r, a ≠ k → gsoMu st'.B.colVec a b = gsoMu st.B.colVec a b) ∧
    (∀ a : Fin r, a ≠ k → st'.B.colVec a = st.B.colVec a) := by
  dsimp only
  set dk1 := st.d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩; set lj := st.lam k j
  set q := (2 * lj + dk1) / (2 * dk1)
  have hdk1_pos : 0 < dk1 := by
    dsimp [dk1]; rw [hd _ (by have : j.1 < k.1 := hjk; dsimp; omega)]
    exact det_gramPrefix_pos st.B hB (j.1 + 1) (Nat.succ_le_of_lt j.2)
  have hB'_eq : (intLLLReduce st k j).B =
      st.B * (Matrix.GeneralLinearGroup.transvection j k hjk.ne (-q) :
        Matrix (Fin r) (Fin r) ℤ) := by
    ext t col; change (if col = k then st.B t k - q * st.B t j else st.B t col) =
      (st.B * Matrix.transvection j k (-q)) t col
    split_ifs with hcol
    · subst hcol; simp [Matrix.mul_transvection_apply_same]; ring
    · simp [Matrix.transvection, Matrix.mul_apply, Matrix.single, Ne.symm hcol, Matrix.one_apply]
  have hgso : gsoVec (intLLLReduce st k j).B.colVec = gsoVec st.B.colVec :=
    hB'_eq ▸ gsoVec_mul_transvection st.B hjk q
  have hmu := fun a b ↦ hB'_eq ▸ gsoMu_mul_transvection hB hjk q a b
  refine ⟨hB'_eq, hgso, rfl, rfl, rfl, fun l hl ↦ ?_, fun a b ha hba ↦ ?_, ?_,
    fun b hjb ↦ by rw [hmu k b]; simp [hjb, hjb.ne'],
    fun a b hak ↦ by rw [hmu a b]; simp [hak],
    fun a hak ↦ by rw [hB'_eq, colVec_mul_transvection st.B hjk.ne q a]; simp [hak]⟩
  · have hR : ((st.d l : ℤ) : ℝ) =
        (((intLLLReduce st k j).B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det : ℝ) := by
      rw [hd l hl, Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq,
        Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq, hgso]
    exact_mod_cast hR
  · rw [hmu a b]
    have hlj' : ∀ c, (op2Sub c lj q dk1).1 = lj - q * dk1 := fun c ↦
      (op2Sub_spec (Bnd := c.maxAbs + lj.natAbs + q.natAbs + dk1.natAbs + q.natAbs * dk1.natAbs)
        (by omega) le_rfl le_rfl le_rfl (by omega) (by omega) (by omega)).1
    dsimp only [intLLLReduce]; rw [hlj']
    by_cases hak : a = k
    · subst hak; simp only [↓reduceIte]
      by_cases hbj : b = j
      · subst hbj; simp only [↓reduceIte, Int.cast_sub, Int.cast_mul]
        rw [hlam a b le_rfl hba]; ring
      · by_cases hlt : b < j
        · simp only [hbj, ↓reduceIte, hlt, not_lt_of_gt hlt, Int.cast_sub, Int.cast_mul]
          rw [hlam a b le_rfl hba, hlam j b (Nat.le_of_lt hjk) hlt]; ring
        · have hgt : j < b := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hbj)
          simp only [hbj, ↓reduceIte, hlt, hgt]; exact hlam a b le_rfl hba
    · simp only [hak, ↓reduceIte]; exact hlam a b ha hba
  · rw [hmu k j]; simp only [↓reduceIte]
    have hdkR : (0 : ℝ) < (dk1 : ℝ) := by exact_mod_cast hdk1_pos
    have hdiff : gsoMu st.B.colVec k j - (q : ℝ) = ((lj - q * dk1 : ℤ) : ℝ) / (dk1 : ℝ) := by
      have := hlam k j le_rfl hjk; push_cast; field_simp [hdkR.ne']; linarith
    rw [hdiff, abs_div, abs_of_pos hdkR, div_le_iff₀ hdkR]
    have h2 : ((2 * (lj - q * dk1).natAbs : ℕ) : ℝ) ≤ (dk1.natAbs : ℝ) := by
      exact_mod_cast (int_ediv_round_bounds lj dk1 hdk1_pos).1
    rw [Nat.cast_mul, Nat.cast_ofNat, ← Int.cast_natCast (lj - q * dk1).natAbs, Int.natCast_natAbs,
      Int.cast_abs, ← Int.cast_natCast dk1.natAbs, Int.natCast_natAbs, Int.cast_abs,
      abs_of_pos hdkR] at h2
    linarith

include hB hMd1 hMdM hL1 hjk hd hMd hlam in
private lemma intLLLReduce_q_and_norm
    (hnorm_j : ‖st.B.colVec j‖ ^ 2 ≤ (M : ℝ)) (hnorm_k : ‖st.B.colVec k‖ ≤ (L : ℝ)) :
    let dk1 := st.d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    let q := (2 * st.lam k j + dk1) / (2 * dk1)
    q.natAbs ≤ 2 * M * L ∧ ‖(intLLLReduce st k j).B.colVec k‖ ≤ ((3 * M * L : ℕ) : ℝ) := by
  dsimp only; have hM1 : 1 ≤ M := hMd1.trans hMdM
  set dk1 := st.d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩; set lj := st.lam k j
  set q := (2 * lj + dk1) / (2 * dk1)
  have hdk1_pos : 0 < dk1 := by
    dsimp [dk1]; rw [hd _ (by have : j.1 < k.1 := hjk; dsimp; omega)]
    exact det_gramPrefix_pos st.B hB (j.1 + 1) (Nat.succ_le_of_lt j.2)
  have hdkR : (0 : ℝ) < (dk1 : ℝ) := by exact_mod_cast hdk1_pos
  have hmu_b : |gsoMu st.B.colVec k j| ≤ Real.sqrt (M_d : ℝ) * (L : ℝ) := by
    rw [gsoMu_def, abs_div, abs_of_pos (gsoVec_norm_sq_pos hB j)]
    have hgj_pos : 0 < ‖gsoVec st.B.colVec j‖ := norm_pos_iff.mpr (gsoVec_ne_zero hB j)
    have hgj_inv : 1 / ‖gsoVec st.B.colVec j‖ ≤ Real.sqrt (M_d : ℝ) := by
      have hratio := det_gramPrefix_succ_real st.B j
      have h1 : (1 : ℝ) ≤ ((st.B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) := by
        exact_mod_cast det_gramPrefix_pos st.B hB (j.1 + 1) (Nat.succ_le_of_lt j.2)
      have h2 : ((st.B.gramPrefix j.1 (Nat.le_of_lt j.2)).det : ℝ) ≤ (M_d : ℝ) := by
        exact_mod_cast hMd j.1 (Nat.le_of_lt j.2)
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg M_d), div_le_iff₀ (sq_pos_of_pos hgj_pos)]
      nlinarith [sq_nonneg ‖gsoVec st.B.colVec j‖]
    calc |inner ℝ (st.B.colVec k) (gsoVec st.B.colVec j)| / ‖gsoVec st.B.colVec j‖ ^ 2
        ≤ (‖st.B.colVec k‖ * ‖gsoVec st.B.colVec j‖) / ‖gsoVec st.B.colVec j‖ ^ 2 :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
      _ = ‖st.B.colVec k‖ * (1 / ‖gsoVec st.B.colVec j‖) := by field_simp [hgj_pos.ne']
      _ ≤ (L : ℝ) * Real.sqrt (M_d : ℝ) :=
        mul_le_mul hnorm_k hgj_inv (by positivity) (Nat.cast_nonneg L)
      _ = Real.sqrt (M_d : ℝ) * (L : ℝ) := mul_comm _ _
  have hqR : |(q : ℝ)| ≤ Real.sqrt (M_d : ℝ) * (L : ℝ) + 1 / 2 := by
    have h2 : ((2 * q.natAbs * dk1.natAbs : ℕ) : ℝ) ≤ ((2 * lj.natAbs + dk1.natAbs : ℕ) : ℝ) := by
      exact_mod_cast (int_ediv_round_bounds lj dk1 hdk1_pos).2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h2
    rw [← Int.cast_natCast q.natAbs, Int.natCast_natAbs, Int.cast_abs,
      ← Int.cast_natCast dk1.natAbs, Int.natCast_natAbs, Int.cast_abs,
      ← Int.cast_natCast lj.natAbs, Int.natCast_natAbs, Int.cast_abs, abs_of_pos hdkR,
      hlam k j le_rfl hjk, abs_mul, abs_of_pos hdkR] at h2
    nlinarith
  have hsqrt_M : Real.sqrt (M : ℝ) ≤ (M : ℝ) :=
    norm_le_of_norm_sq_le_nat (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (Nat.cast_nonneg M)])
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMdM_R : (M_d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMdM
  refine ⟨natAbs_le_of_cast_le ?_, ?_⟩
  · have hs : Real.sqrt (M_d : ℝ) ≤ (M : ℝ) := (Real.sqrt_le_sqrt hMdM_R).trans hsqrt_M
    calc |(q : ℝ)| ≤ (M : ℝ) * (L : ℝ) + 1 / 2 := hqR.trans (by gcongr)
      _ ≤ ((2 * M * L : ℕ) : ℝ) := by push_cast; nlinarith
  · rw [(intLLLReduce_alg st hB k j hjk hd hlam).1, colVec_mul_transvection st.B hjk.ne q k]
    simp only [↓reduceIte]
    have hbj : ‖st.B.colVec j‖ ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hnorm_j
    have hprod : Real.sqrt (M_d : ℝ) * Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg M_d)]
      conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg M)]
      exact Real.sqrt_le_sqrt
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hMdM_R (Nat.cast_nonneg M))
    calc ‖st.B.colVec k - (q : ℝ) • st.B.colVec j‖
        ≤ ‖st.B.colVec k‖ + |(q : ℝ)| * ‖st.B.colVec j‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using
            norm_sub_le (st.B.colVec k) ((q : ℝ) • st.B.colVec j)
      _ ≤ (L : ℝ) + (Real.sqrt (M_d : ℝ) * (L : ℝ) + 1 / 2) * Real.sqrt (M : ℝ) := by gcongr
      _ = (L : ℝ) + (Real.sqrt (M_d : ℝ) * Real.sqrt (M : ℝ)) * (L : ℝ) +
            (1 / 2) * Real.sqrt (M : ℝ) := by ring
      _ ≤ (L : ℝ) + (M : ℝ) * (L : ℝ) + (1 / 2) * (M : ℝ) := by gcongr
      _ ≤ ((3 * M * L : ℕ) : ℝ) := by push_cast; nlinarith

include hB hMd1 hMdM hL1 hjk hd hMd hlam in
private lemma intLLLReduce_cost
    (hred_j : ∀ b : Fin r, b < j → |gsoMu st.B.colVec j b| ≤ 1 / 2)
    (hnorm_j : ‖st.B.colVec j‖ ^ 2 ≤ (M : ℝ)) (hnorm_k : ‖st.B.colVec k‖ ≤ (L : ℝ))
    (hBnd : 3 * M ^ 2 * L ≤ Bnd) (hmax0 : st.maxAbs ≤ Bnd) :
    (intLLLReduce st k j).ops ≤ st.ops + (6 + 2 * m + 2 * r) ∧
    (intLLLReduce st k j).maxAbs ≤ Bnd := by
  have hM1 : 1 ≤ M := hMd1.trans hMdM
  set dk1 := st.d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩; set lj := st.lam k j
  set q := (2 * lj + dk1) / (2 * dk1)
  have hdk1_eq : dk1 = (st.B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det :=
    hd _ (by have : j.1 < k.1 := hjk; dsimp; omega)
  have hdk1_pos : 0 < dk1 := hdk1_eq ▸ det_gramPrefix_pos st.B hB (j.1 + 1) (Nat.succ_le_of_lt j.2)
  have hdk1_abs : dk1.natAbs ≤ M := by
    have := hMd (j.1 + 1) (Nat.succ_le_of_lt j.2); rw [hdk1_eq]; omega
  have hlj_abs : lj.natAbs ≤ M ^ 2 * L :=
    lam_natAbs_le_of_norm hB hMd hMdM k j hnorm_k (hdk1_eq ▸ hlam k j le_rfl hjk)
  have hq_nat : q.natAbs ≤ 2 * M * L :=
    (intLLLReduce_q_and_norm st hB hMd1 hMdM hL1 k j hjk hd hMd hlam hnorm_j hnorm_k).1
  have h2ML : 2 * M * L ≤ Bnd := by nlinarith
  have hM_le : M ≤ Bnd := by nlinarith [Nat.mul_le_mul hM1 hL1]
  have hM2L_sum : M ^ 2 * L + 2 * M * L * M ≤ Bnd := by nlinarith
  let c4 := trackOp (trackOp (trackOp (trackOp ⟨st.ops, st.maxAbs⟩ 2 lj (2 * lj))
    (2 * lj) dk1 (2 * lj + dk1)) 2 dk1 (2 * dk1)) (2 * lj + dk1) (2 * dk1) q
  have hc4_max : c4.maxAbs ≤ Bnd := by
    have h2 : (2 : ℕ) ≤ Bnd := by nlinarith [Nat.mul_le_mul hM1 hL1]
    have ha1 : (2 * lj).natAbs ≤ Bnd := (natAbs_mul_le (le_refl 2) hlj_abs).trans (by nlinarith)
    have ha2 : (2 * lj + dk1).natAbs ≤ Bnd :=
      (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (natAbs_mul_le (le_refl 2) hlj_abs)
        hdk1_abs).trans (by nlinarith))
    have hb1 : (2 * dk1).natAbs ≤ Bnd := (natAbs_mul_le (le_refl 2) hdk1_abs).trans (by nlinarith)
    exact trackOp_maxAbs_le (trackOp_maxAbs_le (trackOp_maxAbs_le
      (trackOp_maxAbs_le hmax0 h2 (by nlinarith) ha1) ha1 (hdk1_abs.trans hM_le) ha2)
      h2 (hdk1_abs.trans hM_le) hb1) ha2 hb1 (hq_nat.trans h2ML)
  have hc5 := trackedVecSub_spec (f := fun s : ℕ ↦ if h : s < m then st.B ⟨s, h⟩ k else 0)
    (g := fun s : ℕ ↦ if h : s < m then st.B ⟨s, h⟩ j else 0)
    (n := m) (X := L) (Q := 2 * M * L) (Y := M) hc4_max hq_nat h2ML hM_le
    (by nlinarith [Nat.le_self_pow two_ne_zero M])
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte]
      exact natAbs_le_of_cast_le ((abs_entry_le_norm_colVec st.B ⟨s, hs⟩ k).trans hnorm_k))
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte]
      exact natAbs_le_of_cast_le ((abs_entry_le_norm_colVec st.B ⟨s, hs⟩ j).trans
        (norm_le_of_norm_sq_le_nat (norm_nonneg _) hnorm_j)))
  have hc7 := op2Sub_spec hc5.2 hlj_abs hq_nat hdk1_abs h2ML hM_le hM2L_sum
  have hc8 := trackedVecSub_spec (f := fun s : ℕ ↦ if h : s < r then st.lam k ⟨s, h⟩ else 0)
    (g := fun s : ℕ ↦ if h : s < r then st.lam j ⟨s, h⟩ else 0)
    (n := j.1) (X := M ^ 2 * L) (Q := 2 * M * L) (Y := M) hc7.2.2 hq_nat h2ML hM_le hM2L_sum
    (fun s hs ↦ by
      have hsr : s < r := lt_trans hs j.2; simp only [hsr, ↓reduceDIte]
      let l : Fin r := ⟨s, hsr⟩; have hlj : l < j := Fin.lt_def.mpr hs
      have hjk1 : j.1 < k.1 := hjk
      have hdl_eq := hd ⟨l.1 + 1, Nat.succ_lt_succ l.2⟩ (by dsimp [l]; omega)
      exact lam_natAbs_le_of_norm hB hMd hMdM k l hnorm_k
        (hdl_eq ▸ hlam k l le_rfl (hlj.trans hjk)))
    (fun s hs ↦ by
      have hsr : s < r := lt_trans hs j.2; simp only [hsr, ↓reduceDIte]
      let l : Fin r := ⟨s, hsr⟩; have hlj : l < j := Fin.lt_def.mpr hs
      have hjk1 : j.1 < k.1 := hjk
      have hdl_eq := hd ⟨l.1 + 1, Nat.succ_lt_succ l.2⟩ (by dsimp [l]; omega)
      refine natAbs_le_of_cast_le ?_; rw [hlam j l (Nat.le_of_lt hjk) hlj, abs_mul]
      have hdl_pos : (0 : ℝ) < (st.d ⟨l.1 + 1, Nat.succ_lt_succ l.2⟩ : ℝ) := by
        rw [hdl_eq]; exact_mod_cast det_gramPrefix_pos st.B hB (l.1 + 1) _
      have hdl : (st.d ⟨l.1 + 1, Nat.succ_lt_succ l.2⟩ : ℝ) ≤ (M : ℝ) := by
        rw [hdl_eq]; exact_mod_cast (hMd (l.1 + 1) _).trans (by exact_mod_cast hMdM)
      rw [abs_of_pos hdl_pos]
      have hred_l := hred_j l hlj; nlinarith [abs_nonneg (gsoMu st.B.colVec j l)])
  have hjr : j.1 ≤ r := Nat.le_of_lt j.2
  have hc4_ops : c4.ops = st.ops + 4 := by simp [c4]
  exact ⟨hc8.1.trans (by have := hc7.2.1; have := hc5.1; omega), hc8.2⟩

end ReduceProofs

private structure RedColOut {m r : ℕ} (M_d M : ℕ) (st st' : IntLLLState m r) (k : Fin r) :
    Prop where
  gl : ∃ U : GL (Fin r) ℤ, st'.B = st.B * (U : Matrix (Fin r) (Fin r) ℤ)
  gso : gsoVec st'.B.colVec = gsoVec st.B.colVec
  d_same : st'.d = st.d
  k_same : st'.k = st.k
  sw_same : st'.swaps = st.swaps
  d_eq : ∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 →
    st'.d l = (st'.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det
  Md_le : ∀ l (hl : l ≤ r), (st'.B.gramPrefix l hl).det ≤ (M_d : ℤ)
  lam_eq : ∀ a b : Fin r, a.1 ≤ k.1 → b < a →
    (st'.lam a b : ℝ) = (st'.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st'.B.colVec a b
  red_k : ∀ b : Fin r, b < k → |gsoMu st'.B.colVec k b| ≤ 1 / 2
  mu_oth : ∀ a b : Fin r, a ≠ k → gsoMu st'.B.colVec a b = gsoMu st.B.colVec a b
  col_oth : ∀ i : Fin r, i ≠ k → st'.B.colVec i = st.B.colVec i
  ops_le : st'.ops ≤ st.ops + r * (6 + 2 * m + 2 * r)
  maxAbs_le : st'.maxAbs ≤ (3 * M) ^ (r + 4)

private lemma norm_sq_le_of_sizeRed {m r : ℕ} {B : Matrix (Fin m) (Fin r) ℤ}
    (hB : LinearIndependent ℝ B.colVec) {M_d M : ℕ} (hrMd : r * M_d ≤ M) (i : Fin r)
    (hMd : ∀ l (hl : l ≤ r), (B.gramPrefix l hl).det ≤ (M_d : ℤ))
    (hred : ∀ b : Fin r, b < i → |gsoMu B.colVec i b| ≤ 1 / 2) : ‖B.colVec i‖ ^ 2 ≤ (M : ℝ) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ by have := i.2; omega)
  have horth_sq : ‖B.colVec i‖ ^ 2 = ‖gsoVec B.colVec i‖ ^ 2 +
      ∑ b ∈ Finset.Iio i, gsoMu B.colVec i b ^ 2 * ‖gsoVec B.colVec b‖ ^ 2 := by
    rw [eq_gsoVec_add_sum B.colVec i, norm_add_sq_real]
    have hcross : inner ℝ (gsoVec B.colVec i)
        (∑ b ∈ Finset.Iio i, gsoMu B.colVec i b • gsoVec B.colVec b) = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun b hb ↦ by
        rw [inner_smul_right, gsoVec_orthogonal _ (Finset.mem_Iio.mp hb).ne', mul_zero]
    rw [hcross, mul_zero, add_zero]; congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [inner_sum, Finset.sum_eq_single b (fun c _ hcb ↦ by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          gsoVec_orthogonal _ hcb.symm, mul_zero, mul_zero]) (fun h ↦ absurd hb h),
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
  have hg_le : ∀ j : Fin r, ‖gsoVec B.colVec j‖ ^ 2 ≤ (M_d : ℝ) := fun j ↦ by
    have hr := det_gramPrefix_succ_real B j
    have h1 : (1 : ℝ) ≤ ((B.gramPrefix j.1 (Nat.le_of_lt j.2)).det : ℝ) := by
      exact_mod_cast det_gramPrefix_pos B hB j.1 (Nat.le_of_lt j.2)
    have h2 : ((B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) ≤ (M_d : ℝ) := by
      exact_mod_cast hMd (j.1 + 1) (Nat.succ_le_of_lt j.2)
    nlinarith [sq_nonneg ‖gsoVec B.colVec j‖]
  have hcard : (Finset.Iio i).card ≤ r - 1 := by
    have hc : (Finset.Iio i).card < Fintype.card (Fin r) :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ by simpa using h (Finset.mem_univ i)⟩
    rw [Fintype.card_fin] at hc; omega
  have hsum_le : ∑ b ∈ Finset.Iio i, gsoMu B.colVec i b ^ 2 * ‖gsoVec B.colVec b‖ ^ 2 ≤
      ((r - 1 : ℕ) : ℝ) * (M_d : ℝ) := by
    calc ∑ b ∈ Finset.Iio i, gsoMu B.colVec i b ^ 2 * ‖gsoVec B.colVec b‖ ^ 2
        ≤ ∑ _b ∈ Finset.Iio i, (M_d : ℝ) := Finset.sum_le_sum fun b hb ↦ by
          have hm : gsoMu B.colVec i b ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _)
              (hred b (Finset.mem_Iio.mp hb)) 2).trans (by norm_num)
          nlinarith [hg_le b, sq_nonneg (gsoMu B.colVec i b), sq_nonneg ‖gsoVec B.colVec b‖]
      _ = ((Finset.Iio i).card : ℝ) * (M_d : ℝ) := by simp
      _ ≤ ((r - 1 : ℕ) : ℝ) * (M_d : ℝ) := by gcongr
  have hrm : (M_d : ℝ) + ((r - 1 : ℕ) : ℝ) * (M_d : ℝ) = (r : ℝ) * (M_d : ℝ) := by
    rw [Nat.cast_sub hr1]; push_cast; ring
  have hrMdR : (r : ℝ) * (M_d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrMd
  rw [horth_sq]; linarith [hg_le i]

private lemma intLLLReduceCol_spec {m r : ℕ} (st : IntLLLState m r)
    (hB : LinearIndependent ℝ st.B.colVec) {M_d M : ℕ} (hMd1 : 1 ≤ M_d) (hrMd : r * M_d ≤ M)
    (k : Fin r)
    (hd : ∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 →
      st.d l = (st.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det)
    (hMd : ∀ l (hl : l ≤ r), (st.B.gramPrefix l hl).det ≤ (M_d : ℤ))
    (hlam : ∀ a b : Fin r, a.1 ≤ k.1 → b < a →
      (st.lam a b : ℝ) = (st.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st.B.colVec a b)
    (hred : ∀ a b : Fin r, a.1 < k.1 → b < a → |gsoMu st.B.colVec a b| ≤ 1 / 2)
    (hnorm : ∀ i : Fin r, ‖st.B.colVec i‖ ^ 2 ≤ (M : ℝ))
    (hmax0 : st.maxAbs ≤ (3 * M) ^ (r + 4)) :
    RedColOut M_d M st (intLLLReduceCol st k k.1) k ∧
    ∀ i : Fin r, ‖(intLLLReduceCol st k k.1).B.colVec i‖ ^ 2 ≤ (M : ℝ) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ by have := k.2; omega)
  have hMdM : M_d ≤ M := (Nat.le_mul_of_pos_left M_d hr1).trans hrMd
  have hM1 : 1 ≤ M := hMd1.trans hMdM
  suffices h : ∀ (t : ℕ) (ht : t ≤ k.1) (s : IntLLLState m r)
      (hsB : LinearIndependent ℝ s.B.colVec),
      (∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 →
        s.d l = (s.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det) →
      (∀ l (hl : l ≤ r), (s.B.gramPrefix l hl).det ≤ (M_d : ℤ)) →
      (∀ a b : Fin r, a.1 ≤ k.1 → b < a →
        (s.lam a b : ℝ) = (s.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu s.B.colVec a b) →
      (∀ a b : Fin r, a.1 < k.1 → b < a → |gsoMu s.B.colVec a b| ≤ 1 / 2) →
      (∀ b : Fin r, t ≤ b.1 → b < k → |gsoMu s.B.colVec k b| ≤ 1 / 2) →
      (∀ i : Fin r, i ≠ k → ‖s.B.colVec i‖ ^ 2 ≤ (M : ℝ)) →
      ‖s.B.colVec k‖ ≤ (((3 * M) ^ (k.1 - t) * M : ℕ) : ℝ) →
      s.maxAbs ≤ (3 * M) ^ (r + 4) →
      RedColOut M_d M s (intLLLReduceCol s k t) k ∧
      (intLLLReduceCol s k t).ops ≤ s.ops + t * (6 + 2 * m + 2 * r) by
    have hres := (h k.1 le_rfl st hB hd hMd hlam hred
      (fun b hb hbk ↦ by have : b.1 < k.1 := hbk; omega) (fun i _ ↦ hnorm i)
      (by simpa using norm_le_of_norm_sq_le_nat (norm_nonneg _) (hnorm k)) hmax0).1
    refine ⟨hres, fun i ↦ ?_⟩
    by_cases hik : i = k
    · subst hik; obtain ⟨U, hU⟩ := hres.gl
      exact norm_sq_le_of_sizeRed (hU ▸ Matrix.linearIndependent_colVec_mul_gl hB U) hrMd i
        hres.Md_le hres.red_k
    · rw [hres.col_oth i hik]; exact hnorm i
  intro t; induction t with
  | zero =>
    intro _ s _ hd_s hMd_s hlam_s _ hred_k _ _ hmax_s
    exact ⟨⟨⟨1, by simp [intLLLReduceCol]⟩, rfl, rfl, rfl, rfl, hd_s, hMd_s, hlam_s,
      fun b hbk ↦ hred_k b (Nat.zero_le _) hbk, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl,
      by simp [intLLLReduceCol], hmax_s⟩, by simp [intLLLReduceCol]⟩
  | succ t ih =>
    intro ht s hsB hd_s hMd_s hlam_s hred_s hred_k hnorm_oth hnorm_k hmax_s
    have htk : t < k.1 := Nat.lt_of_succ_le ht
    let jf : Fin r := ⟨t, lt_trans htk k.2⟩; have hjk : jf < k := Fin.lt_def.mpr htk
    simp only [intLLLReduceCol, htk, ↓reduceDIte]; set s1 := intLLLReduce s k jf
    obtain ⟨hB1, hg1, hd1_eq, hk1, hsw1, hd1, hlam1, hmu_kj, hmu_gt, hmu_oth, hcol_oth⟩ :=
      intLLLReduce_alg s hsB k jf hjk hd_s hlam_s
    have hMd1' : ∀ l (hl : l ≤ r), (s1.B.gramPrefix l hl).det ≤ (M_d : ℤ) := fun l hl ↦ by
      have hdet : (s1.B.gramPrefix l hl).det = (s.B.gramPrefix l hl).det := by
        have hR : ((s1.B.gramPrefix l hl).det : ℝ) = ((s.B.gramPrefix l hl).det : ℝ) := by
          rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq,
            Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq, hg1]
        exact_mod_cast hR
      rw [hdet]; exact hMd_s l hl
    let L := (3 * M) ^ (k.1 - (t + 1)) * M
    have hL1 : 1 ≤ L := Nat.mul_pos (pow_pos (by positivity) _) hM1
    have hBnd : 3 * M ^ 2 * L ≤ (3 * M) ^ (r + 4) := by
      calc 3 * M ^ 2 * L = 3 * M ^ 3 * (3 * M) ^ (k.1 - (t + 1)) := by dsimp [L]; ring
        _ ≤ (3 * M) ^ 3 * (3 * M) ^ (k.1 - (t + 1)) :=
            Nat.mul_le_mul_right _ (by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num))
        _ = (3 * M) ^ (k.1 - (t + 1) + 3) := by rw [← pow_add]; ring
        _ ≤ (3 * M) ^ (r + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnorm1 : ‖s1.B.colVec k‖ ≤ (((3 * M) ^ (k.1 - t) * M : ℕ) : ℝ) := by
      have hqn := (intLLLReduce_q_and_norm s hsB hMd1 hMdM hL1 k jf hjk hd_s hMd_s hlam_s
        (hnorm_oth jf hjk.ne) hnorm_k).2
      have heq : 3 * M * L = (3 * M) ^ (k.1 - t) * M := by
        dsimp [L]; rw [show k.1 - t = k.1 - (t + 1) + 1 by omega, pow_succ]; ring
      rwa [heq] at hqn
    obtain ⟨hops1, hmax1⟩ := intLLLReduce_cost s hsB hMd1 hMdM hL1 k jf hjk hd_s hMd_s hlam_s
      (fun b hbj ↦ hred_s jf b htk hbj) (hnorm_oth jf hjk.ne) hnorm_k hBnd hmax_s
    let U1 := Matrix.GeneralLinearGroup.transvection jf k hjk.ne
      (-((2 * s.lam k jf + s.d ⟨jf.1 + 1, Nat.succ_lt_succ jf.2⟩) /
        (2 * s.d ⟨jf.1 + 1, Nat.succ_lt_succ jf.2⟩)))
    have hs1B : LinearIndependent ℝ s1.B.colVec :=
      hB1 ▸ Matrix.linearIndependent_colVec_mul_gl hsB U1
    obtain ⟨h2, hops2⟩ := ih (Nat.le_of_succ_le ht) s1 hs1B hd1 hMd1' hlam1
      (fun a b ha hba ↦ by rw [hmu_oth a b (Fin.ne_of_val_ne (by omega))]; exact hred_s a b ha hba)
      (fun b htb hbk ↦ if hbj : b = jf then hbj ▸ hmu_kj else by
        have hlt : jf < b := Fin.lt_def.mpr (by
          have : b.1 ≠ t := fun h ↦ hbj (Fin.ext h); dsimp [jf]; omega)
        rw [hmu_gt b hlt]; exact hred_k b (by have : t < b.1 := hlt; omega) hbk)
      (fun i hik ↦ by rw [hcol_oth i hik]; exact hnorm_oth i hik) hnorm1 hmax1
    obtain ⟨U2, hU2⟩ := h2.gl
    have hops_t : (intLLLReduceCol s1 k t).ops ≤ s.ops + (t + 1) * (6 + 2 * m + 2 * r) := by
      nlinarith
    have hops_r : (intLLLReduceCol s1 k t).ops ≤ s.ops + r * (6 + 2 * m + 2 * r) :=
      hops_t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    exact ⟨⟨⟨U1 * U2, by rw [hU2, hB1, Units.val_mul, Matrix.mul_assoc]⟩, h2.gso.trans hg1,
      h2.d_same.trans hd1_eq, h2.k_same.trans hk1, h2.sw_same.trans hsw1, h2.d_eq, h2.Md_le,
      h2.lam_eq, h2.red_k, fun a b hak ↦ (h2.mu_oth a b hak).trans (hmu_oth a b hak),
      fun i hik ↦ (h2.col_oth i hik).trans (hcol_oth i hik), hops_r, h2.maxAbs_le⟩, hops_t⟩

/-! ### Lovász Check, Adjacent Swap Potential Decrease, and Main Loop (`intLLL`) -/

private def lovaszCheck {m r : ℕ} (st : IntLLLState m r) (k : Fin r) (hk : 1 ≤ k.1) :
    Bool × IntCost :=
  let dk := st.d ⟨k.1, Nat.lt_succ_of_lt k.2⟩; let dkm1 := st.d ⟨k.1 - 1, by omega⟩
  let dk1 := st.d ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩; let lkk := st.lam k ⟨k.1 - 1, by omega⟩
  let t1 := dk1 * dkm1; let c1 := trackOp ⟨st.ops, st.maxAbs⟩ dk1 dkm1 t1
  let t2 := lkk * lkk; let c2 := trackOp c1 lkk lkk t2
  let t3 := t1 + t2; let c3 := trackOp c2 t1 t2 t3
  let lhs := 4 * t3; let c4 := trackOp c3 4 t3 lhs
  let t4 := dk * dk; let c5 := trackOp c4 dk dk t4
  let rhs := 3 * t4; (decide (lhs < rhs), trackOp c5 3 t4 rhs)

private lemma lovaszCheck_spec {m r : ℕ} (st : IntLLLState m r)
    (hB : LinearIndependent ℝ st.B.colVec) {M_d M : ℕ} (hMd1 : 1 ≤ M_d) (hrMd : r * M_d ≤ M)
    (k : Fin r) (hk : 1 ≤ k.1)
    (hd : ∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 →
      st.d l = (st.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det)
    (hMd : ∀ l (hl : l ≤ r), (st.B.gramPrefix l hl).det ≤ (M_d : ℤ))
    (hlam : ∀ a b : Fin r, a.1 ≤ k.1 → b < a →
      (st.lam a b : ℝ) = (st.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st.B.colVec a b)
    (hnorm : ‖st.B.colVec k‖ ^ 2 ≤ (M : ℝ)) (hmax0 : st.maxAbs ≤ (3 * M) ^ (r + 4)) :
    let res := lovaszCheck st k hk
    (res.1 = true ↔ 4 * (st.d ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ * st.d ⟨k.1 - 1, by omega⟩ +
      st.lam k ⟨k.1 - 1, by omega⟩ * st.lam k ⟨k.1 - 1, by omega⟩) <
      3 * (st.d ⟨k.1, Nat.lt_succ_of_lt k.2⟩ * st.d ⟨k.1, Nat.lt_succ_of_lt k.2⟩)) ∧
    res.2.ops = st.ops + 6 ∧ res.2.maxAbs ≤ (3 * M) ^ (r + 4) := by
  have hr1 : 1 ≤ r := by have := k.2; omega
  have hMdM : M_d ≤ M := (Nat.le_mul_of_pos_left M_d hr1).trans hrMd
  have hM1 : 1 ≤ M := hMd1.trans hMdM
  have hBnd_M6 : 8 * M ^ 6 ≤ (3 * M) ^ (r + 4) := by
    calc 8 * M ^ 6 ≤ 3 ^ 6 * M ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (3 * M) ^ 6 := by rw [mul_pow]
      _ ≤ (3 * M) ^ (r + 4) := Nat.pow_le_pow_right (by omega) (by have := k.2; omega)
  have hM3_le : M ^ 3 ≤ (3 * M) ^ (r + 4) :=
    ((Nat.pow_le_pow_right hM1 (show 3 ≤ 6 by norm_num)).trans (by omega)).trans hBnd_M6
  have hM_le : M ≤ (3 * M) ^ (r + 4) := (Nat.le_self_pow (by norm_num) M).trans hM3_le
  have h4_le : 4 ≤ (3 * M) ^ (r + 4) :=
    (by nlinarith [Nat.pow_le_pow_left hM1 6] : 4 ≤ 8 * M ^ 6).trans hBnd_M6
  have hd_abs : ∀ l : Fin (r + 1), l.1 ≤ k.1 + 1 → (st.d l).natAbs ≤ M := fun l hl ↦ by
    have h1 := hMd l.1 (Nat.le_of_lt_succ l.2)
    have h2 := det_gramPrefix_pos st.B hB l.1 (Nat.le_of_lt_succ l.2)
    rw [hd l hl]; omega
  let km1 : Fin r := ⟨k.1 - 1, by omega⟩
  have hlkk : (st.lam k km1).natAbs ≤ M ^ 3 :=
    (lam_natAbs_le_of_norm hB hMd hMdM k km1 (norm_le_of_norm_sq_le_nat (norm_nonneg _) hnorm)
      (by rw [← hd ⟨km1.1 + 1, Nat.succ_lt_succ km1.2⟩ (by dsimp [km1]; omega)]
          exact hlam k km1 le_rfl (Fin.lt_def.mpr (by dsimp [km1]; omega)))).trans_eq (by ring)
  have hM2_6 : M * M ≤ M ^ 6 := by
    rw [← sq]; exact Nat.pow_le_pow_right hM1 (by norm_num)
  have ht1 : (st.d ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ * st.d ⟨k.1 - 1, by omega⟩).natAbs ≤ M ^ 6 :=
    (natAbs_mul_le (hd_abs _ le_rfl) (hd_abs _ (by dsimp; omega))).trans hM2_6
  have ht2 : (st.lam k km1 * st.lam k km1).natAbs ≤ M ^ 6 :=
    (natAbs_mul_le hlkk hlkk).trans_eq (by ring)
  have ht3 : (st.d ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ * st.d ⟨k.1 - 1, by omega⟩ +
      st.lam k km1 * st.lam k km1).natAbs ≤ 2 * M ^ 6 := (Int.natAbs_add_le _ _).trans (by omega)
  have ht4 : (st.d ⟨k.1, Nat.lt_succ_of_lt k.2⟩ * st.d ⟨k.1, Nat.lt_succ_of_lt k.2⟩).natAbs ≤
      M ^ 6 :=
    (natAbs_mul_le (hd_abs _ (by dsimp; omega)) (hd_abs _ (by dsimp; omega))).trans hM2_6
  refine ⟨by simp [lovaszCheck], by simp [lovaszCheck], ?_⟩
  dsimp only [lovaszCheck]
  exact trackOp_maxAbs_le (trackOp_maxAbs_le (trackOp_maxAbs_le (trackOp_maxAbs_le
    (trackOp_maxAbs_le (trackOp_maxAbs_le hmax0 ((hd_abs _ le_rfl).trans hM_le)
      ((hd_abs _ (by dsimp; omega)).trans hM_le) (ht1.trans (by omega)))
      (hlkk.trans hM3_le) (hlkk.trans hM3_le) (ht2.trans (by omega)))
    (ht1.trans (by omega)) (ht2.trans (by omega)) (ht3.trans (by omega)))
    h4_le (ht3.trans (by omega)) ((natAbs_mul_le (le_refl 4) ht3).trans (by omega)))
    ((hd_abs _ (by dsimp; omega)).trans hM_le) ((hd_abs _ (by dsimp; omega)).trans hM_le)
      (ht4.trans (by omega)))
    ((by omega : 3 ≤ 4).trans h4_le) (ht4.trans (by omega))
    ((natAbs_mul_le (le_refl 3) ht4).trans (by omega))

private lemma lovasz_of_int_ineq {m r : ℕ} {B : Matrix (Fin m) (Fin r) ℤ}
    (hB : LinearIndependent ℝ B.colVec) (k : Fin r) (hk : 1 ≤ k.1)
    {dk dkm1 dk1 lkk : ℤ}
    (hdk : dk = (B.gramPrefix k.1 (Nat.le_of_lt k.2)).det)
    (hdkm1 : dkm1 = (B.gramPrefix (k.1 - 1) (by omega)).det)
    (hdk1 : dk1 = (B.gramPrefix (k.1 + 1) (Nat.succ_le_of_lt k.2)).det)
    (hlkk : (lkk : ℝ) = (dk : ℝ) * gsoMu B.colVec k ⟨k.1 - 1, by omega⟩)
    (hpass : 3 * (dk * dk) ≤ 4 * (dk1 * dkm1 + lkk * lkk)) :
    (3 / 4 - gsoMu B.colVec k ⟨k.1 - 1, by omega⟩ ^ 2) *
      ‖gsoVec B.colVec ⟨k.1 - 1, by omega⟩‖ ^ 2 ≤ ‖gsoVec B.colVec k‖ ^ 2 := by
  let km1 : Fin r := ⟨k.1 - 1, by omega⟩
  have hkm1_eq : km1.1 + 1 = k.1 := by dsimp [km1]; omega
  have hdk_pos : (0 : ℝ) < (dk : ℝ) := by
    rw [hdk]; exact_mod_cast det_gramPrefix_pos B hB k.1 (Nat.le_of_lt k.2)
  have hdkm1_pos : (0 : ℝ) < (dkm1 : ℝ) := by
    rw [hdkm1]; exact_mod_cast det_gramPrefix_pos B hB (k.1 - 1) (by omega)
  have hkm1_n : (dk : ℝ) = (dkm1 : ℝ) * ‖gsoVec B.colVec km1‖ ^ 2 := by
    have h1 := det_gramPrefix_succ_real B km1
    rw [det_gramPrefix_congr B (Nat.succ_le_of_lt km1.2) (Nat.le_of_lt k.2) hkm1_eq] at h1
    rw [hdk, hdkm1]; exact h1
  have hk_n : (dk1 : ℝ) = (dk : ℝ) * ‖gsoVec B.colVec k‖ ^ 2 := by
    rw [hdk1, hdk]; exact det_gramPrefix_succ_real B k
  have hpassR : (3 : ℝ) * ((dk : ℝ) * (dk : ℝ)) ≤
      4 * ((dk1 : ℝ) * (dkm1 : ℝ) + (lkk : ℝ) * (lkk : ℝ)) := by exact_mod_cast hpass
  rw [hlkk, hk_n] at hpassR
  exact le_of_mul_le_mul_left (by nlinarith [hkm1_n]) (mul_pos hdk_pos hdkm1_pos)

private lemma swap_gramPrefix_and_pot {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ)
    (hB : LinearIndependent ℝ B.colVec) (k : Fin r) (hk : 1 ≤ k.1)
    {dk dkm1 dk1 lkk : ℤ}
    (hdk : dk = (B.gramPrefix k.1 (Nat.le_of_lt k.2)).det)
    (hdkm1 : dkm1 = (B.gramPrefix (k.1 - 1) (by omega)).det)
    (hdk1 : dk1 = (B.gramPrefix (k.1 + 1) (Nat.succ_le_of_lt k.2)).det)
    (hlkk : (lkk : ℝ) = (dk : ℝ) * gsoMu B.colVec k ⟨k.1 - 1, by omega⟩)
    (hfail : 4 * (dk1 * dkm1 + lkk * lkk) < 3 * (dk * dk)) :
    let km1 : Fin r := ⟨k.1 - 1, by omega⟩
    let B' := B * (Matrix.GeneralLinearGroup.swap ℤ km1 k : Matrix (Fin r) (Fin r) ℤ)
    (∀ l : Fin (r + 1), l.1 ≠ k.1 →
      (B'.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det =
        (B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det) ∧
    4 * (B'.gramPrefix k.1 (Nat.le_of_lt k.2)).det < 3 * (B.gramPrefix k.1 (Nat.le_of_lt k.2)).det ∧
    4 * B'.lllPotential < 3 * B.lllPotential := by
  dsimp only; let km1 : Fin r := ⟨k.1 - 1, by omega⟩
  have hkm1_s : km1.1 + 1 < r := by dsimp [km1]; omega
  have hkm1_eq : km1.1 + 1 = k.1 := by dsimp [km1]; omega
  have hk_eq : (⟨km1.1 + 1, hkm1_s⟩ : Fin r) = k := Fin.ext hkm1_eq
  let B' := B * (Matrix.GeneralLinearGroup.swap ℤ km1 k : Matrix (Fin r) (Fin r) ℤ)
  have hB' : LinearIndependent ℝ B'.colVec := Matrix.linearIndependent_colVec_mul_gl hB _
  have hcol' : B'.colVec = B.colVec ∘ Equiv.swap km1 ⟨km1.1 + 1, hkm1_s⟩ := by
    rw [hk_eq]; exact colVec_mul_swap B km1 k
  have hdet_ne : ∀ l : Fin (r + 1), l.1 ≠ k.1 →
      (B'.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det =
        (B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det := fun l hlk ↦ by
    have hR : ((B'.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det : ℝ) =
        ((B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det : ℝ) := by
      rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq,
        Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq]
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · exact Finset.prod_congr rfl fun j _ ↦ by
          rw [hcol', gsoVec_swap_of_lt B.colVec hkm1_s (Fin.lt_def.mpr (by dsimp [km1]; omega))]
      · let i0 : Fin l.1 := ⟨k.1 - 1, by omega⟩; let i1 : Fin l.1 := ⟨k.1, hgt⟩
        have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
        have hpair : ∀ f : Fin r → ℝ, ∏ j : Fin l.1, f (Fin.castLE (Nat.le_of_lt_succ l.2) j) =
            (f km1 * f k) * ∏ j ∈ (Finset.univ.erase i0).erase i1,
              f (Fin.castLE (Nat.le_of_lt_succ l.2) j) := fun f ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase (Finset.univ.erase i0) _
              (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩), ← mul_assoc]; rfl
        rw [hpair (fun x ↦ ‖gsoVec B'.colVec x‖ ^ 2), hpair (fun x ↦ ‖gsoVec B.colVec x‖ ^ 2),
          hcol', ← hk_eq, gsoVec_swap_prod_norm_sq B.colVec hkm1_s hB]
        congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
        have h1 : j.1 ≠ k.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have h0 : j.1 ≠ k.1 - 1 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        rcases (show j.1 < k.1 - 1 ∨ k.1 < j.1 by omega) with hjl | hjg
        · rw [gsoVec_swap_of_lt B.colVec hkm1_s (Fin.lt_def.mpr hjl)]
        · rw [gsoVec_swap_of_gt B.colVec hkm1_s (Fin.lt_def.mpr (by dsimp [km1]; omega))]
    exact_mod_cast hR
  have hdk_pos : 0 < dk := hdk ▸ det_gramPrefix_pos B hB k.1 (Nat.le_of_lt k.2)
  have hmul : dk * (B'.gramPrefix k.1 (Nat.le_of_lt k.2)).det = dk1 * dkm1 + lkk * lkk := by
    have hR : ((dk * (B'.gramPrefix k.1 (Nat.le_of_lt k.2)).det : ℤ) : ℝ) =
        ((dk1 * dkm1 + lkk * lkk : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul]
      have h1 := det_gramPrefix_succ_real B' km1
      rw [det_gramPrefix_congr B' (Nat.succ_le_of_lt km1.2) (Nat.le_of_lt k.2) hkm1_eq] at h1
      have h2 := hdet_ne ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
      have h3 := det_gramPrefix_succ_real B km1
      rw [det_gramPrefix_congr B (Nat.succ_le_of_lt km1.2) (Nat.le_of_lt k.2) hkm1_eq] at h3
      rw [h1, show ((B'.gramPrefix km1.1 (Nat.le_of_lt km1.2)).det : ℝ) = (dkm1 : ℝ) by
          rw [hdkm1]; exact_mod_cast h2,
        hcol', gsoVec_swap_norm_sq_left B.colVec hkm1_s, hk_eq, hlkk, hdk1,
        det_gramPrefix_succ_real B k, hdk, h3, hdkm1]; ring
    exact_mod_cast hR
  have hdrop : 4 * (B'.gramPrefix k.1 (Nat.le_of_lt k.2)).det <
      3 * (B.gramPrefix k.1 (Nat.le_of_lt k.2)).det := by rw [← hdk]; nlinarith
  refine ⟨hdet_ne, hdrop, ?_⟩
  change 4 * ∏ j : Fin r, (B'.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat <
      3 * ∏ j : Fin r, (B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ km1),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ km1)]
  have hrest : ∏ j ∈ Finset.univ.erase km1,
      (B'.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat =
      ∏ j ∈ Finset.univ.erase km1, (B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat :=
    Finset.prod_congr rfl fun j hj ↦ congrArg Int.toNat (hdet_ne ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp at h; dsimp [km1]; omega))))
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase km1,
      (B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat :=
    Finset.prod_pos fun j _ ↦ Int.pos_iff_toNat_pos.mp (det_gramPrefix_pos B hB _ _)
  have hlt : 4 * (B'.gramPrefix (km1.1 + 1) (Nat.succ_le_of_lt km1.2)).det.toNat <
      3 * (B.gramPrefix (km1.1 + 1) (Nat.succ_le_of_lt km1.2)).det.toNat := by
    rw [det_gramPrefix_congr B' (Nat.succ_le_of_lt km1.2) (Nat.le_of_lt k.2) hkm1_eq,
      det_gramPrefix_congr B (Nat.succ_le_of_lt km1.2) (Nat.le_of_lt k.2) hkm1_eq]
    have := det_gramPrefix_pos B' hB' k.1 (Nat.le_of_lt k.2)
    have := det_gramPrefix_pos B hB k.1 (Nat.le_of_lt k.2); omega
  rw [hrest, ← mul_assoc, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hlt hrest_pos

private structure LLLInv {m r : ℕ} (B₀ : Matrix (Fin m) (Fin r) ℤ) (M_d M : ℕ)
    (st : IntLLLState m r) : Prop where
  gl : ∃ U : GL (Fin r) ℤ, st.B = B₀ * (U : Matrix (Fin r) (Fin r) ℤ)
  k_le : st.k ≤ r
  d_eq : ∀ l : Fin (r + 1), l.1 ≤ st.k →
    st.d l = (st.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det
  Md_le : ∀ l (hl : l ≤ r), (st.B.gramPrefix l hl).det ≤ (M_d : ℤ)
  lam_eq : ∀ a b : Fin r, a.1 < st.k → b < a →
    (st.lam a b : ℝ) = (st.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st.B.colVec a b
  sizeRed : ∀ a b : Fin r, a.1 < st.k → b < a → |gsoMu st.B.colVec a b| ≤ 1 / 2
  lovasz : ∀ a : Fin r, (ha : a.1 + 1 < st.k) →
    (3 / 4 - gsoMu st.B.colVec ⟨a.1 + 1, lt_of_lt_of_le ha k_le⟩ a ^ 2) *
      ‖gsoVec st.B.colVec a‖ ^ 2 ≤
      ‖gsoVec st.B.colVec ⟨a.1 + 1, lt_of_lt_of_le ha k_le⟩‖ ^ 2
  norm_le : ∀ i : Fin r, ‖st.B.colVec i‖ ^ 2 ≤ (M : ℝ)
  maxAbs_le : st.maxAbs ≤ (3 * M) ^ (r + 4)
  pot_bound : 4 ^ st.swaps * st.B.lllPotential ≤ 3 ^ st.swaps * B₀.lllPotential
  ops_bound : st.ops ≤ (2 * st.swaps + st.k) * (r * (6 + 4 * m + 6 * r) + 6)

private def intLLLLoop {m r : ℕ} (B₀ : Matrix (Fin m) (Fin r) ℤ)
    (hB₀ : LinearIndependent ℝ B₀.colVec) {M_d M : ℕ} (hMd1 : 1 ≤ M_d) (hrMd : r * M_d ≤ M)
    (st : IntLLLState m r) (hinv : LLLInv B₀ M_d M st) :
    { res : IntLLLState m r // LLLInv B₀ M_d M res ∧ res.k = r } :=
  if hk : st.k < r then
    let kf : Fin r := ⟨st.k, hk⟩
    let rowRes := computeRow st.B kf (st.k + 1) (st.d, st.lam, ⟨st.ops, st.maxAbs⟩)
    let st0 : IntLLLState m r :=
      { st with d := rowRes.1, lam := rowRes.2.1, ops := rowRes.2.2.ops, maxAbs :=
        rowRes.2.2.maxAbs }
    let st1 := intLLLReduceCol st0 kf st.k
    have hB : LinearIndependent ℝ st.B.colVec := by
      obtain ⟨U, hU⟩ := hinv.gl; exact hU ▸ Matrix.linearIndependent_colVec_mul_gl hB₀ U
    have hMdM : M_d ≤ M := (Nat.le_mul_of_pos_left M_d (by omega : 0 < r)).trans hrMd
    have hM1 : 1 ≤ M := hMd1.trans hMdM
    have hBnd4 : 2 * M ^ 4 ≤ (3 * M) ^ (r + 4) := by
      calc 2 * M ^ 4 ≤ 3 ^ 4 * M ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (3 * M) ^ 4 := by rw [mul_pow]
        _ ≤ (3 * M) ^ (r + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hRow := computeRow_spec st.B hB hMd1 hMdM hBnd4 hinv.Md_le hinv.norm_le kf (st.k +
      1) le_rfl
      st.d st.lam ⟨st.ops, st.maxAbs⟩ (fun l hl ↦ hinv.d_eq ⟨l, _⟩ hl) hinv.lam_eq hinv.maxAbs_le
    have hd0 : ∀ l : Fin (r + 1), l.1 ≤ kf.1 + 1 →
        st0.d l = (st0.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det := fun l hl ↦
      if hlk : l.1 ≤ st.k then hRow.1 l.1 hlk else by
        have hleq : l = ⟨st.k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext (show l.1 = st.k + 1 by
          change l.1 ≤ st.k + 1 at hl; omega)
        subst hleq; exact hRow.2.1 rfl
    have hlam0 : ∀ a b : Fin r, a.1 ≤ kf.1 → b < a →
        (st0.lam a b : ℝ) = (st0.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * gsoMu st0.B.colVec a b :=
      fun a b ha hba ↦ by
        have hba' : b.1 < a.1 := hba
        have ha' : a.1 ≤ st.k := ha
        have hdb : st0.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ =
            (st.B.gramPrefix (b.1 + 1) (Nat.succ_le_of_lt b.2)).det :=
          hd0 ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ (show b.1 + 1 ≤ st.k + 1 by omega)
        by_cases hak : a.1 < st.k
        · change (rowRes.2.1 a b : ℝ) = _
          rw [hRow.2.2.1 a b hak hba, hinv.lam_eq a b hak hba, hdb,
            hinv.d_eq ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ (show b.1 + 1 ≤ st.k by omega)]
        · have haeq : a = kf := Fin.ext (show a.1 = st.k by omega)
          subst haeq; change (rowRes.2.1 kf b : ℝ) = _
          rw [hRow.2.2.2.1 b (Nat.lt_succ_of_lt hba) hba, hdb,
            gramMinor_offdiag_cast_real st.B hB kf b]
    have hR1_pair := intLLLReduceCol_spec st0 hB hMd1 hrMd kf hd0 hinv.Md_le hlam0
      hinv.sizeRed hinv.norm_le hRow.2.2.2.2.2
    have hR1 := hR1_pair.1
    have hnorm1 := hR1_pair.2
    have hB1 : LinearIndependent ℝ st1.B.colVec := by
      obtain ⟨U1, hU1⟩ := hR1.gl; exact hU1 ▸ Matrix.linearIndependent_colVec_mul_gl hB U1
    have hpot1 : st1.B.lllPotential = st.B.lllPotential := by
      change ∏ j : Fin r, (st1.B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat =
          ∏ j : Fin r, (st.B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det.toNat
      refine Finset.prod_congr rfl fun j _ ↦ congrArg Int.toNat ?_
      have hR : ((st1.B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) =
          ((st.B.gramPrefix (j.1 + 1) (Nat.succ_le_of_lt j.2)).det : ℝ) := by
        rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq,
          Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq, hR1.gso]
      exact_mod_cast hR
    have hops1 : st1.ops ≤ st.ops + r * (6 + 4 * m + 6 * r) := by
      have h1 := hR1.ops_le; have h2 := hRow.2.2.2.2.1
      have hst0 : st0.ops = rowRes.2.2.ops := rfl
      have hk1r : st.k + 1 ≤ r := hk; nlinarith
    let testRes : Bool × IntCost := if hk1 : 1 ≤ st.k then lovaszCheck st1 kf hk1
      else (false, ⟨st1.ops, st1.maxAbs⟩)
    have hT_cost : testRes.2.ops ≤ st1.ops + 6 ∧ testRes.2.maxAbs ≤ (3 * M) ^ (r + 4) := by
      dsimp only [testRes]; split_ifs with hk1
      · have hT := lovaszCheck_spec st1 hB1 hMd1 hrMd kf hk1 hR1.d_eq hR1.Md_le hR1.lam_eq
          (hnorm1 kf) hR1.maxAbs_le
        exact ⟨by omega, hT.2.2⟩
      · exact ⟨by dsimp; omega, hR1.maxAbs_le⟩
    if hsw : testRes.1 = true then
      have hk1 : 1 ≤ st.k := by
        by_contra h; dsimp only [testRes] at hsw; simp [h] at hsw
      have hT := lovaszCheck_spec st1 hB1 hMd1 hrMd kf hk1 hR1.d_eq hR1.Md_le hR1.lam_eq
        (hnorm1 kf) hR1.maxAbs_le
      have hsw' : (lovaszCheck st1 kf hk1).1 = true := by
        dsimp only [testRes] at hsw; simpa [hk1] using hsw
      let km1 : Fin r := ⟨st.k - 1, by omega⟩
      let Usw : GL (Fin r) ℤ := Matrix.GeneralLinearGroup.swap ℤ km1 kf
      let st3 : IntLLLState m r :=
        { B := st1.B * (Usw : Matrix (Fin r) (Fin r) ℤ), d := st1.d, lam := st1.lam,
          k := st.k - 1, ops := testRes.2.ops, maxAbs := testRes.2.maxAbs, swaps := st.swaps + 1 }
      have hkm1_s : km1.1 + 1 < r := by dsimp [km1]; omega
      have hkm1_eq : km1.1 + 1 = st.k := by dsimp [km1]; omega
      have hk_eq : (⟨km1.1 + 1, hkm1_s⟩ : Fin r) = kf := Fin.ext hkm1_eq
      have hSw := swap_gramPrefix_and_pot st1.B hB1 kf hk1
        (hR1.d_eq ⟨st.k, Nat.lt_succ_of_lt hk⟩ (by dsimp [kf]; omega))
        (hR1.d_eq ⟨st.k - 1, by omega⟩ (by dsimp [kf]; omega))
        (hR1.d_eq ⟨st.k + 1, Nat.succ_lt_succ hk⟩ (by dsimp [kf]; omega))
        (by
          have h1 := hR1.lam_eq kf km1 le_rfl (Fin.lt_def.mpr (by dsimp [km1, kf]; omega))
          have h2 : (⟨km1.1 + 1, Nat.succ_lt_succ km1.2⟩ : Fin (r + 1)) =
              ⟨st.k, Nat.lt_succ_of_lt hk⟩ := Fin.ext hkm1_eq
          rwa [h2] at h1) (hT.1.mp hsw')
      have hpot_lt : st3.B.lllPotential < st.B.lllPotential := by
        have h1 : 4 * st3.B.lllPotential < 3 * st1.B.lllPotential := hSw.2.2
        rw [hpot1] at h1; omega
      have hcol3 : st3.B.colVec = st1.B.colVec ∘ Equiv.swap km1 ⟨km1.1 + 1, hkm1_s⟩ := by
        rw [hk_eq]; exact colVec_mul_swap st1.B km1 kf
      have hg3_lt : ∀ t < km1, gsoVec st3.B.colVec t = gsoVec st1.B.colVec t := fun t ht ↦ by
        rw [hcol3]; exact gsoVec_swap_of_lt st1.B.colVec hkm1_s ht
      have hmu3_lt : ∀ a b : Fin r, a.1 < st.k - 1 → b < a →
          gsoMu st3.B.colVec a b = gsoMu st1.B.colVec a b := fun a b ha hba ↦ by
        have ha1 : a ≠ km1 := Fin.ne_of_val_ne (by dsimp [km1]; omega)
        have ha2 : a ≠ ⟨km1.1 + 1, hkm1_s⟩ := Fin.ne_of_val_ne (by dsimp [km1]; omega)
        rw [gsoMu_def, gsoMu_def, hcol3, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha1 ha2,
          ← hcol3, hg3_lt b (Fin.lt_def.mpr (by have : b.1 < a.1 := hba; dsimp [km1]; omega))]
      have hinv3 : LLLInv B₀ M_d M st3 :=
        { gl := by
            obtain ⟨U0, hU0⟩ := hinv.gl; obtain ⟨U1, hU1⟩ := hR1.gl
            exact ⟨U0 * U1 * Usw, by
              rw [show st3.B = st1.B * (Usw : Matrix (Fin r) (Fin r) ℤ) from rfl,
                show st1.B = st.B * (U1 : Matrix (Fin r) (Fin r) ℤ) from hU1, hU0]
              simp only [Units.val_mul, Matrix.mul_assoc]⟩
          k_le := by change st.k - 1 ≤ r; omega
          d_eq := fun l hl ↦ by
            change st1.d l = (st3.B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det
            rw [hSw.1 l (by change l.1 ≤ st.k - 1 at hl; dsimp [kf]; omega),
              hR1.d_eq l (by change l.1 ≤ st.k - 1 at hl; dsimp [kf]; omega)]
          Md_le := fun l hl ↦ by
            by_cases hlk : l = st.k
            · subst hlk
              have h1 : (st1.B.gramPrefix st.k hl).det ≤ (M_d : ℤ) := hR1.Md_le st.k hl
              have h2 : 4 * (st3.B.gramPrefix st.k hl).det <
                  3 * (st1.B.gramPrefix st.k hl).det := hSw.2.1
              omega
            · rw [hSw.1 ⟨l, Nat.lt_succ_of_le hl⟩ hlk]; exact hR1.Md_le l hl
          lam_eq := fun a b ha hba ↦ by
            change (st1.lam a b : ℝ) = (st1.d ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ : ℝ) * _
            rw [hmu3_lt a b ha hba]
            exact hR1.lam_eq a b (by change a.1 < st.k - 1 at ha; dsimp [kf]; omega) hba
          sizeRed := fun a b ha hba ↦ by
            rw [hmu3_lt a b ha hba,
              hR1.mu_oth a b (Fin.ne_of_val_ne (by change a.1 < st.k - 1 at ha; dsimp [kf]; omega))]
            exact hinv.sizeRed a b (by change a.1 < st.k - 1 at ha; omega) hba
          lovasz := fun a ha ↦ by
            change a.1 + 1 < st.k - 1 at ha
            rw [hg3_lt a (Fin.lt_def.mpr (by dsimp [km1]; omega)),
              hg3_lt ⟨a.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp [km1]; omega)),
              hmu3_lt ⟨a.1 + 1, by omega⟩ a ha (Fin.lt_def.mpr (by dsimp; omega)), hR1.gso,
              hR1.mu_oth ⟨a.1 + 1, by omega⟩ a (Fin.ne_of_val_ne (by dsimp [kf]; omega))]
            exact hinv.lovasz a (by omega)
          norm_le := fun i ↦ by
            rw [hcol3]; exact hnorm1 (Equiv.swap km1 ⟨km1.1 + 1, hkm1_s⟩ i)
          maxAbs_le := hT_cost.2
          pot_bound := by
            change 4 ^ (st.swaps + 1) * st3.B.lllPotential ≤ 3 ^ (st.swaps + 1) * B₀.lllPotential
            rw [pow_succ, pow_succ]
            have h1 : 4 * st3.B.lllPotential < 3 * st1.B.lllPotential := hSw.2.2
            rw [hpot1] at h1
            calc 4 ^ st.swaps * 4 * st3.B.lllPotential
                = 4 ^ st.swaps * (4 * st3.B.lllPotential) := by ring
              _ ≤ 4 ^ st.swaps * (3 * st.B.lllPotential) := Nat.mul_le_mul_left _ h1.le
              _ = 3 * (4 ^ st.swaps * st.B.lllPotential) := by ring
              _ ≤ 3 * (3 ^ st.swaps * B₀.lllPotential) := Nat.mul_le_mul_left _ hinv.pot_bound
              _ = 3 ^ st.swaps * 3 * B₀.lllPotential := by ring
          ops_bound := by
            have hprog : 2 * (st.swaps + 1) + (st.k - 1) = 2 * st.swaps + st.k + 1 := by omega
            change testRes.2.ops ≤ (2 * (st.swaps + 1) + (st.k - 1)) * _
            rw [hprog]; nlinarith [hinv.ops_bound, hT_cost.1] }
      intLLLLoop B₀ hB₀ hMd1 hrMd st3 hinv3
    else
      let st3 : IntLLLState m r :=
        { st1 with k := st.k + 1, ops := testRes.2.ops, maxAbs := testRes.2.maxAbs }
      have hinv3 : LLLInv B₀ M_d M st3 :=
        { gl := by
            obtain ⟨U0, hU0⟩ := hinv.gl; obtain ⟨U1, hU1⟩ := hR1.gl
            exact ⟨U0 * U1, by
              rw [show st3.B = st1.B from rfl,
                show st1.B = st.B * (U1 : Matrix (Fin r) (Fin r) ℤ) from hU1, hU0]
              simp only [Units.val_mul, Matrix.mul_assoc]⟩
          k_le := hk
          d_eq := hR1.d_eq
          Md_le := hR1.Md_le
          lam_eq := fun a b ha hba ↦ hR1.lam_eq a b (Nat.le_of_lt_succ ha) hba
          sizeRed := fun a b ha hba ↦ by
            by_cases hak : a = kf
            · subst hak; exact hR1.red_k b hba
            · rw [show st3.B = st1.B from rfl, hR1.mu_oth a b hak]
              have hne : a.1 ≠ st.k := fun h ↦ hak (Fin.ext h)
              exact hinv.sizeRed a b (by change a.1 < st.k + 1 at ha; omega) hba
          lovasz := fun a ha ↦ by
            by_cases ha1 : a.1 + 1 < st.k
            · rw [show st3.B = st1.B from rfl, hR1.gso,
                hR1.mu_oth ⟨a.1 + 1, by omega⟩ a (Fin.ne_of_val_ne (by dsimp [kf]; omega))]
              exact hinv.lovasz a ha1
            · have hk1 : 1 ≤ st.k := by change a.1 + 1 < st.k + 1 at ha; omega
              have hT := lovaszCheck_spec st1 hB1 hMd1 hrMd kf hk1 hR1.d_eq hR1.Md_le hR1.lam_eq
                (hnorm1 kf) hR1.maxAbs_le
              have hsw' : ¬(lovaszCheck st1 kf hk1).1 = true := by
                dsimp only [testRes] at hsw; simpa [hk1] using hsw
              have hpass : 3 * (st1.d ⟨st.k, Nat.lt_succ_of_lt hk⟩ * st1.d ⟨st.k,
                Nat.lt_succ_of_lt hk⟩) ≤
                  4 * (st1.d ⟨st.k + 1, Nat.succ_lt_succ hk⟩ * st1.d ⟨st.k - 1, by omega⟩ +
                    st1.lam kf ⟨st.k - 1, by omega⟩ * st1.lam kf ⟨st.k - 1, by omega⟩) := by
                have hnot := mt hT.1.mpr hsw'; dsimp only [kf] at hnot ⊢; omega
              have ha' : a.1 + 1 < st.k + 1 := ha
              have haeq : a = ⟨st.k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hsuc : (⟨a.1 + 1, by omega⟩ : Fin r) = kf :=
                Fin.ext (by change a.1 + 1 = st.k; omega)
              change (3 / 4 - gsoMu st1.B.colVec ⟨a.1 + 1, _⟩ a ^ 2) *
                ‖gsoVec st1.B.colVec a‖ ^ 2 ≤ ‖gsoVec st1.B.colVec ⟨a.1 + 1, _⟩‖ ^ 2
              rw [hsuc, haeq]
              let km1 : Fin r := ⟨st.k - 1, by omega⟩
              exact lovasz_of_int_ineq hB1 kf hk1
                (hR1.d_eq ⟨st.k, Nat.lt_succ_of_lt hk⟩ (by dsimp [kf]; omega))
                (hR1.d_eq ⟨st.k - 1, by omega⟩ (by dsimp [kf]; omega))
                (hR1.d_eq ⟨st.k + 1, Nat.succ_lt_succ hk⟩ (by dsimp [kf]; omega))
                (by
                  have h1 := hR1.lam_eq kf km1 le_rfl (Fin.lt_def.mpr (by dsimp [km1, kf]; omega))
                  have h2 : (⟨km1.1 + 1, Nat.succ_lt_succ km1.2⟩ : Fin (r + 1)) =
                      ⟨st.k, Nat.lt_succ_of_lt hk⟩ := Fin.ext (by dsimp [km1]; omega)
                  rwa [h2] at h1) hpass
          norm_le := hnorm1
          maxAbs_le := hT_cost.2
          pot_bound := by
            change 4 ^ st1.swaps * st1.B.lllPotential ≤ 3 ^ st1.swaps * B₀.lllPotential
            rw [hR1.sw_same, hpot1]; exact hinv.pot_bound
          ops_bound := by
            change testRes.2.ops ≤ (2 * st1.swaps + (st.k + 1)) * _
            rw [hR1.sw_same]; nlinarith [hinv.ops_bound, hT_cost.1] }
      intLLLLoop B₀ hB₀ hMd1 hrMd st3 hinv3
  else ⟨st, hinv, by have := hinv.k_le; omega⟩
termination_by (st.B.lllPotential, r - st.k)
decreasing_by
  · exact Prod.Lex.left _ _ hpot_lt
  · change Prod.Lex _ _ (st1.B.lllPotential, r - (st.k + 1)) (st.B.lllPotential, r - st.k)
    rw [hpot1]; exact Prod.Lex.right _ (by omega)

private def intLLLRun {m r : ℕ} (B₀ : Matrix (Fin m) (Fin r) ℤ)
    (hB₀ : LinearIndependent ℝ B₀.colVec) :
    let M_d := max 1 (Finset.univ.sup fun l : Fin (r + 1) ↦
      (B₀.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det.toNat)
    let M_b := max 1 (Finset.univ.sup fun j : Fin r ↦ ((B₀ᵀ * B₀) j j).toNat)
    { res : IntLLLState m r // LLLInv B₀ M_d (M_b + r * M_d + 1) res ∧ res.k = r } :=
  let M_d := max 1 (Finset.univ.sup fun l : Fin (r + 1) ↦
    (B₀.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det.toNat)
  let M_b := max 1 (Finset.univ.sup fun j : Fin r ↦ ((B₀ᵀ * B₀) j j).toNat)
  let M := M_b + r * M_d + 1
  let stInit : IntLLLState m r :=
    { B := B₀, d := fun l ↦ if l.1 = 0 then 1 else 0, lam := fun _ _ ↦ 0,
      k := 0, ops := 0, maxAbs := 1, swaps := 0 }
  have hinv0 : LLLInv B₀ M_d M stInit :=
    { gl := ⟨1, by simp [stInit]⟩
      k_le := Nat.zero_le r
      d_eq := fun l hl ↦ by
        have hl0 : l.1 = 0 := Nat.eq_zero_of_le_zero hl
        have h1 : (B₀.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det = 1 := by
          rw [det_gramPrefix_congr B₀ _ (Nat.zero_le r) hl0]
          have hR : ((B₀.gramPrefix 0 (Nat.zero_le r)).det : ℝ) = 1 := by
            rw [Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq]; simp
          exact_mod_cast hR
        simp [stInit, hl0, h1]
      Md_le := fun k hk ↦ by
        have hp := det_gramPrefix_pos B₀ hB₀ k hk
        have hle : (B₀.gramPrefix k hk).det.toNat ≤ M_d :=
          (Finset.le_sup (f := fun l : Fin (r + 1) ↦
            (B₀.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det.toNat)
            (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)))).trans (le_max_right _ _)
        change (B₀.gramPrefix k hk).det ≤ (M_d : ℤ); omega
      lam_eq := fun _ _ ha _ ↦ absurd ha (Nat.not_lt_zero _)
      sizeRed := fun _ _ ha _ ↦ absurd ha (Nat.not_lt_zero _)
      lovasz := fun _ ha ↦ absurd ha (Nat.not_lt_zero _)
      norm_le := fun t ↦ by
        have hsq : ‖B₀.colVec t‖ ^ 2 = (((B₀ᵀ * B₀) t t : ℤ) : ℝ) := by
          rw [← real_inner_self_eq_norm_sq, Matrix.inner_colVec]
        have hnn : 0 ≤ (B₀ᵀ * B₀) t t := by
          have : (0 : ℝ) ≤ (((B₀ᵀ * B₀) t t : ℤ) : ℝ) := hsq ▸ sq_nonneg _; exact_mod_cast this
        have hle : ((B₀ᵀ * B₀) t t).toNat ≤ M_b :=
          (Finset.le_sup (f := fun j : Fin r ↦ ((B₀ᵀ * B₀) j j).toNat)
            (Finset.mem_univ t)).trans (le_max_right _ _)
        rw [show stInit.B = B₀ from rfl, hsq]
        exact_mod_cast (show (B₀ᵀ * B₀) t t ≤ (M : ℤ) by omega)
      maxAbs_le := Nat.one_le_pow _ _ (by omega)
      pot_bound := by simp [stInit]
      ops_bound := by simp [stInit] }
  intLLLLoop B₀ hB₀ (le_max_left _ _) (by omega) stInit hinv0

/-- Exact-integer LLL basis reduction algorithm (Lenstra–Lenstra–Lovász 1982, Section 1, with
incremental Bareiss updates) on an `m × r` integer matrix `B₀` with linearly independent columns. -/
def intLLL {m r : ℕ} (B₀ : Matrix (Fin m) (Fin r) ℤ)
    (hB₀ : LinearIndependent ℝ B₀.colVec) : IntLLLState m r := (intLLLRun B₀ hB₀).1

/-- Full correctness and exact arithmetic/bit-magnitude complexity specification of `intLLL`. -/
theorem intLLL_spec {m r : ℕ} (B₀ : Matrix (Fin m) (Fin r) ℤ)
    (hB₀ : LinearIndependent ℝ B₀.colVec) :
    let res := intLLL B₀ hB₀
    let M_d := max 1 (Finset.univ.sup fun l : Fin (r + 1) ↦
      (B₀.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det.toNat)
    let M_b := max 1 (Finset.univ.sup fun j : Fin r ↦ ((B₀ᵀ * B₀) j j).toNat)
    let M := M_b + r * M_d + 1
    (∃ U : GL (Fin r) ℤ, res.B = B₀ * (U : Matrix (Fin r) (Fin r) ℤ)) ∧
    IsLovaszReduced (3 / 4) res.B.colVec ∧
    4 ^ res.swaps ≤ 3 ^ res.swaps * B₀.lllPotential ∧
    res.ops ≤ (2 * res.swaps + r) * (r * (6 + 4 * m + 6 * r) + 6) ∧
    res.maxAbs ≤ (3 * M) ^ (r + 4) := by
  obtain ⟨hinv, hkr⟩ := (intLLLRun B₀ hB₀).2
  refine ⟨hinv.gl, ?_, ?_, ?_, hinv.maxAbs_le⟩
  · rw [isLovaszReduced_iff]
    exact ⟨fun a b hba ↦ hinv.sizeRed a b (by rw [hkr]; exact a.2) hba,
      fun a ha ↦ hinv.lovasz a (by rw [hkr]; exact ha)⟩
  · obtain ⟨U, hU⟩ := hinv.gl
    have hpos := Matrix.lllPotential_pos (hU ▸ Matrix.linearIndependent_colVec_mul_gl hB₀ U)
    exact (Nat.le_mul_of_pos_right _ hpos).trans hinv.pot_bound
  · have h := hinv.ops_bound; rwa [hkr] at h

end IntLLL

end Papers.arxiv_1008_3596
