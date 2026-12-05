module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1011_0706.PlaneFrames
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Space-Transformation Invariance of Cayley–Klein Plane Dot Products

Proof that the symbolically cancelled plane dot product `Papers.arxiv_1011_0706.planeDot` is
invariant under
every generalized orthogonal transformation (`IsGeneralizedOrthogonal.planeDot_mul`) across all
elliptic, parabolic, and hyperbolic characteristic tuples $k \in \{-1, 0, 1\}^n$, together with
block-level Gram preservation helpers (`isGeneralizedOrthogonal_topLeft`, `block_gram_preserve`) and
self-normalization of generalized Stiefel plane frames (`IsPlaneFrame.planeDot_self_eq_one`).

## Main declarations

- `Papers.arxiv_1011_0706.isGeneralizedOrthogonal_topLeft`: restriction of a block-cut
  generalized orthogonal
  matrix to a leading principal submatrix.
- `Papers.arxiv_1011_0706.block_gram_preserve`: diagonal parabolic-block Gram preservation for
  generalized
  orthogonal matrices.
- `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.planeDot_mul`: left-invariance
  `planeDot k (G * X) (G * Y) = planeDot k X Y`.
- `Papers.arxiv_1011_0706.IsPlaneFrame.planeDot_self_eq_one`: self-normalization `planeDot k X X
  = 1` for
  every plane frame $X$.

## Source correspondence

- Section 2, invariance of `planeDot` (`main.tex` lines 160–162).

## Formalization notes

In `arXiv:1011.0706v1`, printed Equation (8) (`main.tex` line 133) omits the $p = 0$ weight factor
$K_{i_0}$; the invariance theorem `IsGeneralizedOrthogonal.planeDot_mul` and normalization theorem
`IsPlaneFrame.planeDot_self_eq_one` hold for the repaired $p = 0, \dots, m$ definition `planeDot`
from `Papers/arxiv_1011_0706/PlaneFrames.lean`.-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open scoped Matrix

variable {m n : ℕ}

private lemma planeWeight_ne_zero_structure {hm : m ≤ n} {k : Fin n → ℝ}
    {I : Fin (m + 1) ↪o Fin (n + 1)} (hw : planeWeight k I ≠ 0) :
    let m' : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    let a : ℕ := (blockMin k m' : ℕ)
    (∀ p : Fin (m + 1), (p : ℕ) < a → (I p : ℕ) = (p : ℕ)) ∧
      (∀ p : Fin (m + 1), a ≤ (p : ℕ) → zeroCount k (I p) = zeroCount k m') := by
  intro m' a
  have hzc_all : ∀ p : Fin (m + 1),
      zeroCount k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩ = zeroCount k (I p) := by
    intro p
    have hp_ne : relChar k ⟨p, _⟩ (I p) ≠ 0 := fun h0 ↦ by
      rw [planeWeight_def] at hw
      exact hw (Finset.prod_eq_zero (Finset.mem_univ p) h0)
    exact (relChar_ne_zero_iff_zeroCount_eq (orderEmb_id_le I p)).mp hp_ne
  refine ⟨fun p hpa ↦ ?_, fun p hap ↦ ?_⟩
  · have ha_le : a ≤ m := blockMin_le k m'
    let q : Fin (m + 1) := ⟨a - 1, by omega⟩
    have hq_lt_bm : (⟨q, Nat.lt_of_le_of_lt (orderEmb_id_le I q) (I q).isLt⟩ : Fin (n + 1)) <
        blockMin k m' := by simp [Fin.lt_def, q]; omega
    have hIq_lt : I q < blockMin k m' := (zeroCount_lt_iff_lt_blockMin k (I q) m').mp
      ((hzc_all q).symm.trans_lt ((zeroCount_lt_iff_lt_blockMin k _ m').mpr hq_lt_bm))
    have hpq : p ≤ q := by simp [Fin.le_def, q]; omega
    have h1 := orderEmb_id_le I p
    have h2 := orderEmb_add_le I hpq
    have h3 : (I q : ℕ) < a := hIq_lt
    have hq_val : (q : ℕ) = a - 1 := rfl
    have hdiff : (q : ℕ) - (p : ℕ) = a - 1 - (p : ℕ) := by rw [hq_val]
    omega
  · rw [← hzc_all p]
    exact le_antisymm (zeroCount_mono k (Nat.le_of_lt_succ p.isLt))
      ((zeroCount_blockMin k m').symm.trans_le (zeroCount_mono k hap))

private lemma planeWeight_eq_blockSign_prod {hm : m ≤ n} {k : Fin n → ℝ} (hk : IsCharTuple k)
    {I : Fin (m + 1) ↪o Fin (n + 1)}
    (hL : ∀ p : Fin (m + 1), (p : ℕ) < (blockMin k ⟨m, Nat.lt_succ_of_le hm⟩ : ℕ) →
      (I p : ℕ) = (p : ℕ))
    (hB : ∀ p : Fin (m + 1), (blockMin k ⟨m, Nat.lt_succ_of_le hm⟩ : ℕ) ≤ (p : ℕ) →
      zeroCount k (I p) = zeroCount k ⟨m, Nat.lt_succ_of_le hm⟩) :
    planeWeight k I =
      (∏ p : Fin (m + 1),
        if (blockMin k ⟨m, Nat.lt_succ_of_le hm⟩ : ℕ) ≤ (p : ℕ)
        then blockSign k (Fin.castLE (Nat.succ_le_succ hm) p) else 1) *
      (∏ p : Fin (m + 1),
        if (blockMin k ⟨m, Nat.lt_succ_of_le hm⟩ : ℕ) ≤ (p : ℕ)
        then blockSign k (I p) else 1) := by
  let m' : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  rw [planeWeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hap : (blockMin k m' : ℕ) ≤ (p : ℕ)
  · have hite1 : (if (blockMin k m' : ℕ) ≤ (p : ℕ)
        then blockSign k (Fin.castLE (Nat.succ_le_succ hm) p) else 1) =
        blockSign k (Fin.castLE (Nat.succ_le_succ hm) p) := by simp [hap]
    have hite2 : (if (blockMin k m' : ℕ) ≤ (p : ℕ) then blockSign k (I p) else 1) =
        blockSign k (I p) := by simp [hap]
    change relChar k (Fin.castLE (Nat.succ_le_succ hm) p) (I p) = _
    rw [hite1, hite2]
    have hp_zc : zeroCount k (Fin.castLE (Nat.succ_le_succ hm) p) = zeroCount k m' :=
      le_antisymm (zeroCount_mono k (Nat.le_of_lt_succ p.isLt))
        ((zeroCount_blockMin k m').symm.trans_le (zeroCount_mono k hap))
    have hsym := symRelChar_eq_blockSign_mul hk (hp_zc.trans (hB p hap).symm)
    have hle : Fin.castLE (Nat.succ_le_succ hm) p ≤ I p := orderEmb_id_le I p
    have hsym' : symRelChar k (Fin.castLE (Nat.succ_le_succ hm) p) (I p) =
        relChar k (Fin.castLE (Nat.succ_le_succ hm) p) (I p) := by
      rw [symRelChar_def]; split_ifs with hge
      · have heq : I p = Fin.castLE (Nat.succ_le_succ hm) p := le_antisymm hge hle
        rw [heq]
      · rfl
    exact hsym'.symm.trans hsym
  · have hite1 : (if (blockMin k m' : ℕ) ≤ (p : ℕ)
        then blockSign k (Fin.castLE (Nat.succ_le_succ hm) p) else 1) = 1 := by simp [hap]
    have hite2 : (if (blockMin k m' : ℕ) ≤ (p : ℕ) then blockSign k (I p) else 1) = 1 := by
      simp [hap]
    change relChar k (Fin.castLE (Nat.succ_le_succ hm) p) (I p) = _
    rw [hite1, hite2, mul_one]
    have hpI : Fin.castLE (Nat.succ_le_succ hm) p = I p :=
      Fin.ext (hL p (Nat.lt_of_not_ge hap)).symm
    rw [hpI, relChar_self]

theorem isGeneralizedOrthogonal_topLeft {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G)
    {q : ℕ} (hq : q ≤ n)
    (hcut : ∀ r : Fin (n + 1), q + 1 ≤ (r : ℕ) →
      zeroCount k ⟨q, Nat.lt_succ_of_le hq⟩ < zeroCount k r) :
    IsGeneralizedOrthogonal (initChar hq k)
      (G.submatrix (Fin.castLE (Nat.succ_le_succ hq)) (Fin.castLE (Nat.succ_le_succ hq))) := by
  rw [isGeneralizedOrthogonal_def] at hG ⊢
  let emb := Fin.castLE (Nat.succ_le_succ hq)
  refine ⟨fun r j hrj h0 ↦ hG.1 (emb r) (emb j) (by simpa [emb] using hrj)
    (by rwa [relChar_initChar] at h0), fun i j ↦ ?_⟩
  have hcol := hG.2 (emb i) (emb j)
  have hmin : min (emb i) (emb j) = emb (min i j) := by
    rcases le_total i j with hij | hji <;>
      [rw [min_eq_left hij, min_eq_left (by simpa [emb] using hij)];
       rw [min_eq_right hji, min_eq_right (by simpa [emb] using hji)]]
  have hij_iff : (emb i = emb j) ↔ (i = j) :=
    ⟨fun e ↦ Fin.castLE_injective _ e, congrArg emb⟩
  change (∑ r, (if r ≤ min i j then relChar (initChar hq k) r (min i j)
      else relChar (initChar hq k) (min i j) r) *
      G (emb r) (emb i) * G (emb r) (emb j)) = if i = j then 1 else 0
  rw [← if_congr hij_iff rfl rfl, ← hcol, hmin]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hle_iff : (emb r ≤ emb (min i j)) ↔ (r ≤ min i j) := by simp [emb]
    rw [if_congr hle_iff rfl rfl]; split_ifs <;> simp [emb]
  · intro r _ hr
    have hge : q + 1 ≤ (r : ℕ) := by
      by_contra hlt
      exact hr (Finset.mem_image.mpr ⟨⟨r, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    have hzc_lt : zeroCount k (emb (min i j)) < zeroCount k r :=
      (zeroCount_mono k (Nat.le_of_lt_succ (min i j).isLt)).trans_lt (hcut r hge)
    have hsym0 : symRelChar k (emb (min i j)) r = 0 := symRelChar_eq_zero_of_ne (ne_of_lt hzc_lt)
    rw [symRelChar_def] at hsym0
    change (if r ≤ emb (min i j) then relChar k r (emb (min i j))
        else relChar k (emb (min i j)) r) * G r (emb i) * G r (emb j) = 0
    rw [hsym0, zero_mul, zero_mul]

theorem block_gram_preserve {k : Fin n → ℝ} (hk : IsCharTuple k)
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G) (c : ℕ) :
    let GB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun r s ↦ if zeroCount k r = c ∧ zeroCount k s = c then G r s else 0
    let EB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal fun r ↦ if zeroCount k r = c then blockSign k r else 0
    GBᵀ * EB * GB = EB ∧ GB * EB * GBᵀ = EB := by
  intro GB EB
  let efun : Fin (n + 1) → ℝ := fun r ↦ if zeroCount k r = c then blockSign k r else 1
  let Efull : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal efun
  have hEfull_sq : Efull * Efull = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext r
    simp only [efun]; split_ifs <;> [simpa [sq] using blockSign_sq_eq_one hk r; norm_num]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s ↦ if zeroCount k r = c ∧ zeroCount k s = c then G r s
      else if zeroCount k r ≠ c ∧ r = s then 1 else 0
  have horth := (isPlaneFrame_iff_blockSign (hm := le_rfl) hk G).mp
    hG.isPlaneFrame_id |>.2
  have hid_cast : Fin.castLE (Nat.succ_le_succ (le_rfl : n ≤ n)) = id := by ext; simp
  simp only [hid_cast, id_eq] at horth
  have hE_U_E : ∀ i r, (Efull * Uᵀ * Efull) i r = efun i * U r i * efun r := fun i r ↦ by
    simp only [Efull, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hleft_inv : (Efull * Uᵀ * Efull) * U = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hE_U_E]
    by_cases hi : zeroCount k i = c
    · by_cases hj : zeroCount k j = c
      · have hsum : (∑ r, efun i * U r i * efun r * U r j) =
            blockSign k i *
              ∑ r, (if zeroCount k r = c then blockSign k r * G r i * G r j else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : zeroCount k r = c
          · simp only [efun, U, Matrix.of_apply, hi, hj, hr, and_self, ↓reduceIte]; ring
          · have hri : r ≠ i := fun e ↦ hr (e ▸ hi)
            simp only [efun, U, Matrix.of_apply, hr, ↓reduceIte, hri, and_false, false_and]
            ring
        have horth_ij : (∑ r, if zeroCount k r = c then blockSign k r * G r i * G r j else 0) =
            if i = j then blockSign k i else 0 := by
          simpa only [hi] using horth i j (hi.trans hj.symm)
        rw [hsum, horth_ij]
        by_cases hij : i = j <;> [(subst hij; simpa [sq] using blockSign_sq_eq_one hk i);
          simp [hij]]
      · refine (Finset.sum_eq_zero fun r _ ↦ ?_).trans
          (by simp [show i ≠ j from fun e ↦ hj (e ▸ hi)])
        by_cases hr : zeroCount k r = c
        · have hU : U r j = 0 := by simp [U, hr, hj]
          rw [hU, mul_zero]
        · have hU : U r i = 0 := by
            have hri : r ≠ i := fun e ↦ hr (e ▸ hi)
            simp [U, hr, hri]
          rw [hU, mul_zero, zero_mul, zero_mul]
    · rw [Finset.sum_eq_single i]
      · have hU : U i i = 1 := by simp [U, hi]
        have he : efun i = 1 := by simp [efun, hi]
        rw [hU, he]
        by_cases hij : i = j
        · subst hij; simp [hU]
        · have hUij : U i j = 0 := by simp [U, hi, hij]
          simp [hUij, hij]
      · intro r _ hri
        have hU : U r i = 0 := by simp [U, hi, hri]
        rw [hU, mul_zero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hright_inv : U * (Efull * Uᵀ * Efull) = 1 := mul_eq_one_comm.mpr hleft_inv
  have hU_gram1 : Uᵀ * Efull * U = Efull := by
    calc Uᵀ * Efull * U = Efull * ((Efull * Uᵀ * Efull) * U) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Efull Efull, hEfull_sq,
              Matrix.one_mul]
      _ = Efull := by rw [hleft_inv, Matrix.mul_one]
  have hU_gram2 : U * Efull * Uᵀ = Efull := by
    calc U * Efull * Uᵀ = (U * (Efull * Uᵀ * Efull)) * Efull := by
            simp only [Matrix.mul_assoc, hEfull_sq, Matrix.mul_one]
      _ = Efull := by rw [hright_inv, Matrix.one_mul]
  have hrestrict : ∀ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (∀ r s, (zeroCount k r = c ∧ zeroCount k s = c → W r s = V r s) ∧
        (¬ (zeroCount k r = c ∧ zeroCount k s = c) → W r s = 0) ∧
        (zeroCount k r = c ∧ zeroCount k s ≠ c → V r s = 0)) →
      V * Efull * Vᵀ = Efull → W * EB * Wᵀ = EB := fun V W hVW hV ↦ by
    ext i j
    have hentry := congrFun (congrFun hV i) j
    by_cases hij : zeroCount k i = c ∧ zeroCount k j = c
    · have hWE : (W * EB * Wᵀ) i j = (V * Efull * Vᵀ) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp_rw [EB, Efull, Matrix.mul_diagonal, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : zeroCount k r = c
        · have hWi : W i r = V i r := (hVW i r).1 ⟨hij.1, hr⟩
          have hWj : W j r = V j r := (hVW j r).1 ⟨hij.2, hr⟩
          simp [hr, efun, hWi, hWj]
        · have hWi : W i r = 0 := (hVW i r).2.1 (by tauto)
          have hVi : V i r = 0 := (hVW i r).2.2 ⟨hij.1, hr⟩
          simp [hr, hWi, hVi]
      have hEE : Efull i j = EB i j := by
        simp [Efull, EB, efun, Matrix.diagonal_apply, hij.1]
      exact hWE.trans (hentry.trans hEE)
    · have h0 : (W * EB * Wᵀ) i j = 0 := by
        rw [Matrix.mul_apply]
        simp_rw [EB, Matrix.mul_diagonal, Matrix.transpose_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : zeroCount k r = c
        · by_cases hi : zeroCount k i = c
          · have hj : zeroCount k j ≠ c := fun hj ↦ hij ⟨hi, hj⟩
            rw [(hVW j r).2.1 (by tauto), mul_zero]
          · rw [(hVW i r).2.1 (by tauto), zero_mul, zero_mul]
        · simp [hr]
      rw [h0]
      change 0 = EB i j
      simp only [EB, Matrix.diagonal_apply]
      split_ifs with heq hc
      · exact absurd ⟨hc, heq ▸ hc⟩ hij
      · rfl
      · rfl
  refine ⟨?_, hrestrict U GB (fun r s ↦ ⟨fun h ↦ by simp [GB, U, h],
    fun h ↦ by simp [GB, h], fun ⟨hr, hs⟩ ↦ by simp [U, hr, hs]⟩) hU_gram2⟩
  simpa using hrestrict Uᵀ GBᵀ
    (fun r s ↦ ⟨fun h ↦ by simp [GB, U, h.2, h.1],
      fun h ↦ by
        have h' : ¬ (zeroCount k s = c ∧ zeroCount k r = c) := fun hsr ↦ h ⟨hsr.2, hsr.1⟩
        simp [GB, h'],
      fun ⟨hr, hs⟩ ↦ by simp [U, hr, hs, show s ≠ r from fun e ↦ hs (e ▸ hr)]⟩)
    (by simpa using hU_gram1)

/-- Generalized orthogonal space transformations preserve the repaired plane dot product
`planeDot k (G * X) (G * Y) = planeDot k X Y`. -/
theorem IsGeneralizedOrthogonal.planeDot_mul {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G)
    (hk : IsCharTuple k) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeDot k (G * X) (G * Y) = planeDot k X Y := by
  by_cases hm : m ≤ n
  · let m' : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    let cMax : ℕ := zeroCount k m'
    let aFin : Fin (n + 1) := blockMin k m'
    let a : ℕ := (aFin : ℕ)
    have ha_le : a ≤ m := blockMin_le k m'
    have hG_low : ∀ r s : Fin (n + 1), zeroCount k r < zeroCount k s → G r s = 0 :=
      (isPlaneFrame_iff_blockSign (hm := le_rfl) hk G).mp hG.isPlaneFrame_id |>.1
    let Gtilde : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun r s ↦ if (r : ℕ) < a then (if r = s then 1 else 0)
        else if zeroCount k r = cMax ∧ zeroCount k s = cMax then G r s else 0
    -- Step 1: Reduce `G * X` to `Gtilde * X` up to `det G_LL = ±1` on every nonzero-weight minor.
    have hstep1 : ∃ δ : ℝ, δ ^ 2 = 1 ∧ ∀ (Z : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
        (I : Fin (m + 1) ↪o Fin (n + 1)),
        planeWeight k I ≠ 0 → planeMinor (G * Z) I = δ * planeMinor (Gtilde * Z) I := by
      let qLen : ℕ := m + 1 - a
      have haq : a + qLen = m + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le ha_le)
      let GLL : Matrix (Fin a) (Fin a) ℝ :=
        Matrix.of fun p q ↦
          G ⟨p, Nat.lt_of_lt_of_le p.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩
            ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩
      have hGLL_sq : GLL.det ^ 2 = 1 := by
        rcases Nat.eq_zero_or_pos a with ha0 | hapos
        · have : IsEmpty (Fin a) := ⟨fun x ↦ by have := x.isLt; omega⟩
          rw [Matrix.det_isEmpty, one_pow]
        · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hapos)
          have ha'_le : a' ≤ n := by omega
          have hcut : ∀ r : Fin (n + 1), a' + 1 ≤ (r : ℕ) →
              zeroCount k ⟨a', Nat.lt_succ_of_le ha'_le⟩ < zeroCount k r := fun r hr ↦ by
            have ha'_lt : (⟨a', Nat.lt_succ_of_le ha'_le⟩ : Fin (n + 1)) < aFin := by
              change a' < a; omega
            have h1 : zeroCount k ⟨a', _⟩ < cMax :=
              (zeroCount_lt_iff_lt_blockMin k _ m').mpr ha'_lt
            have h2 : cMax ≤ zeroCount k r := (zeroCount_blockMin k m').symm.trans_le
              (zeroCount_mono k (show (aFin : ℕ) ≤ (r : ℕ) by change a ≤ _; omega))
            exact lt_of_lt_of_le h1 h2
          let e : Fin a ≃ Fin (a' + 1) := finCongr ha'
          have hsub : GLL = (G.submatrix (Fin.castLE (Nat.succ_le_succ ha'_le))
              (Fin.castLE (Nat.succ_le_succ ha'_le))).submatrix e e := by
            ext p q; rfl
          rw [hsub, Matrix.det_submatrix_equiv_self]
          exact (isGeneralizedOrthogonal_topLeft hG ha'_le hcut).det_sq_eq_one (hk.initChar ha'_le)
      refine ⟨GLL.det, hGLL_sq, fun Z I hw ↦ ?_⟩
      obtain ⟨hIL, hIB⟩ := planeWeight_ne_zero_structure (hm := hm) hw
      let eqv : Fin a ⊕ Fin qLen ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr haq)
      let C_I : Matrix (Fin qLen) (Fin a) ℝ :=
        Matrix.of fun p q ↦ G (I (eqv (Sum.inr p)))
          ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩
      let M_I : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        (Matrix.fromBlocks GLL 0 C_I (1 : Matrix (Fin qLen) (Fin qLen) ℝ)).submatrix
          eqv.symm eqv.symm
      have hM_det : M_I.det = GLL.det := by
        rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      have hmul_eq : (G * Z).submatrix I id = M_I * (Gtilde * Z).submatrix I id := by
        ext p j
        obtain ⟨s, rfl⟩ := eqv.surjective p
        rw [Matrix.mul_apply, ← Equiv.sum_comp eqv]
        rcases s with pL | pB
        · have hpL_val : (eqv (Sum.inl pL) : ℕ) = (pL : ℕ) := by simp [eqv]
          have hIpL : I (eqv (Sum.inl pL)) =
              ⟨pL, Nat.lt_of_lt_of_le pL.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩ :=
            Fin.ext ((hIL _ (by rw [hpL_val]; exact pL.isLt)).trans hpL_val)
          simp only [Matrix.submatrix_apply, id_eq, hIpL, Fintype.sum_sum_type, M_I,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          have hGtilde_top : ∀ q : Fin a, (Gtilde * Z) (I (eqv (Sum.inl q))) j =
              Z ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩ j :=
            fun q ↦ by
              have hq_val : (eqv (Sum.inl q) : ℕ) = (q : ℕ) := by simp [eqv]
              have hIq : I (eqv (Sum.inl q)) =
                  ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩ :=
                Fin.ext ((hIL _ (by rw [hq_val]; exact q.isLt)).trans hq_val)
              rw [hIq, Matrix.mul_apply,
                Finset.sum_eq_single ⟨q, Nat.lt_of_lt_of_le q.isLt
                  (ha_le.trans (hm.trans (Nat.le_succ n)))⟩]
              · simp [Gtilde, q.isLt]
              · intro t _ ht; simp [Gtilde, q.isLt, ht.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
          let embA : Fin a → Fin (n + 1) :=
            fun q ↦ ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩
          have hGterm : ∀ q : Fin a, GLL pL q * (Gtilde * Z) (I (eqv (Sum.inl q))) j =
              G (embA pL) (embA q) * Z (embA q) j := fun q ↦ by
            rw [hGtilde_top q]; rfl
          have hsum_mid : (∑ q : Fin a, GLL pL q * (Gtilde * Z) (I (eqv (Sum.inl q))) j) =
              ∑ q : Fin a, G (embA pL) (embA q) * Z (embA q) j :=
            Finset.sum_congr rfl fun q _ ↦ hGterm q
          rw [hsum_mid, Matrix.mul_apply]
          have hsum_sub : (∑ q : Fin a, G (embA pL) (embA q) * Z (embA q) j) =
              ∑ x : Fin (n + 1), G (embA pL) x * Z x j := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embA))]
            · rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h with h'; exact Fin.ext h']
            · intro t _ ht
              have hge : a ≤ (t : ℕ) := by
                by_contra hlt
                exact ht (Finset.mem_image.mpr ⟨⟨t, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
              have hlt_zc : zeroCount k (embA pL) < zeroCount k t :=
                lt_of_lt_of_le ((zeroCount_lt_iff_lt_blockMin k _ m').mpr pL.isLt)
                  ((zeroCount_blockMin k m').symm.trans_le (zeroCount_mono k hge))
              have hG0 : G (embA pL) t = 0 := hG_low _ _ hlt_zc
              change G (embA pL) t * Z t j = 0
              rw [hG0, zero_mul]
          exact hsum_sub.symm
        · have hpB_ge : a ≤ (eqv (Sum.inr pB) : ℕ) := by simp [eqv]
          have hIpB_zc : zeroCount k (I (eqv (Sum.inr pB))) = cMax := hIB _ hpB_ge
          have hIpB_ge_a : ¬ (I (eqv (Sum.inr pB)) : ℕ) < a := fun hlt ↦
            ne_of_lt ((zeroCount_lt_iff_lt_blockMin k _ m').mpr hlt) hIpB_zc
          simp only [Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, M_I,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
          have h1 : (∑ x : Fin qLen, (1 : Matrix (Fin qLen) (Fin qLen) ℝ) pB x *
              (Gtilde * Z) (I (eqv (Sum.inr x))) j) =
              ∑ t : Fin (n + 1), if zeroCount k t = cMax then
                G (I (eqv (Sum.inr pB))) t * Z t j else 0 := by
            rw [Finset.sum_eq_single pB]
            · simp only [Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Gtilde, Matrix.of_apply,
                hIpB_ge_a, ↓reduceIte, hIpB_zc, true_and]
              exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
            · intro x _ hxp; simp [Matrix.one_apply_ne (Ne.symm hxp)]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : (∑ q : Fin a, C_I pB q * (Gtilde * Z) (I (eqv (Sum.inl q))) j) =
              ∑ t : Fin (n + 1), if (t : ℕ) < a then G (I (eqv (Sum.inr pB))) t * Z t j else 0 := by
            have hGtilde_top : ∀ q : Fin a, (Gtilde * Z) (I (eqv (Sum.inl q))) j =
                Z ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩ j :=
              fun q ↦ by
                have hq_val : (eqv (Sum.inl q) : ℕ) = (q : ℕ) := by simp [eqv]
                have hIq : I (eqv (Sum.inl q)) =
                    ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩ :=
                  Fin.ext ((hIL _ (by rw [hq_val]; exact q.isLt)).trans hq_val)
                rw [hIq, Matrix.mul_apply,
                  Finset.sum_eq_single ⟨q, Nat.lt_of_lt_of_le q.isLt
                    (ha_le.trans (hm.trans (Nat.le_succ n)))⟩]
                · simp [Gtilde, q.isLt]
                · intro t _ ht; simp [Gtilde, q.isLt, ht.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hGtilde_top, C_I, Matrix.of_apply]
            let embA : Fin a → Fin (n + 1) :=
              fun q ↦ ⟨q, Nat.lt_of_lt_of_le q.isLt (ha_le.trans (hm.trans (Nat.le_succ n)))⟩
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embA))]
            · rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h with h'; exact Fin.ext h']
              exact Finset.sum_congr rfl fun q _ ↦ by simp [embA, q.isLt]
            · intro t _ ht
              have hge : a ≤ (t : ℕ) := by
                by_contra hlt
                exact ht (Finset.mem_image.mpr ⟨⟨t, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
              simp [Nat.not_lt.mpr hge]
          rw [h1, h2, ← Finset.sum_add_distrib, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hta : (t : ℕ) < a
          · have hzc_ne : zeroCount k t ≠ cMax :=
              ne_of_lt ((zeroCount_lt_iff_lt_blockMin k t m').mpr hta)
            simp [hta, hzc_ne]
          · by_cases htc : zeroCount k t = cMax
            · simp [hta, htc]
            · have hgt : cMax < zeroCount k t := lt_of_le_of_ne
                ((zeroCount_blockMin k m').symm.trans_le (zeroCount_mono k (Nat.le_of_not_lt hta)))
                (Ne.symm htc)
              simp [hta, htc, hG_low _ _ (hIpB_zc.trans_lt hgt)]
      rw [planeMinor_def, planeMinor_def, hmul_eq, Matrix.det_mul, hM_det]
    obtain ⟨δ, hδ2, hminor⟩ := hstep1
    have hred : planeDot k (G * X) (G * Y) = planeDot k (Gtilde * X) (Gtilde * Y) := by
      rw [planeDot_def, planeDot_def]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hw : planeWeight k I = 0
      · simp [hw]
      · rw [hminor X I hw, hminor Y I hw]
        calc δ * planeMinor (Gtilde * X) I * (δ * planeMinor (Gtilde * Y) I) * planeWeight k I
            = δ ^ 2 *
                (planeMinor (Gtilde * X) I * planeMinor (Gtilde * Y) I * planeWeight k I) := by
                ring
          _ = _ := by rw [hδ2, one_mul]
    rw [hred]
    -- Step 2: Cauchy–Binet over `Polynomial ℝ` shows
    -- `planeDot k (Gtilde * X) (Gtilde * Y) = planeDot k X Y`.
    let d : Fin (n + 1) → Polynomial ℝ := fun r ↦
      if (r : ℕ) < a then Polynomial.X
      else if zeroCount k r = cMax then Polynomial.C (blockSign k r) else 0
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) := Matrix.diagonal d
    let εTop : ℝ := ∏ p : Fin (m + 1),
      if a ≤ (p : ℕ) then blockSign k (Fin.castLE (Nat.succ_le_succ hm) p) else 1
    have hpoly_dot : ∀ Z W : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ,
        εTop * (((Zᵀ.map Polynomial.C * D) * (Wᵀ.map Polynomial.C)ᵀ).det).coeff a =
          planeDot k Z W := fun Z W ↦ by
      have hcb := TauCeti.det_mul_transpose_eq_sum_plucker_mul
        (Zᵀ.map Polynomial.C * D).row (Wᵀ.map Polynomial.C).row
      have hmat1 : Matrix.of (Zᵀ.map Polynomial.C * D).row = Zᵀ.map Polynomial.C * D := rfl
      have hmat2 : Matrix.of (Wᵀ.map Polynomial.C).row = Wᵀ.map Polynomial.C := rfl
      rw [hmat1, hmat2, ← Set.powersetCard.ofFinEmbEquiv.sum_comp] at hcb
      rw [hcb, ← Polynomial.lcoeff_apply (R := ℝ) a, map_sum, Finset.mul_sum, planeDot_def]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hplW : TauCeti.plucker (Wᵀ.map Polynomial.C).row (Set.powersetCard.ofFinEmbEquiv I) =
          Polynomial.C (planeMinor W I) := by
        rw [TauCeti.plucker_apply, Equiv.symm_apply_apply, planeMinor_def, ← Matrix.det_transpose]
        have hM : (Matrix.of fun i j ↦ (Wᵀ.map Polynomial.C).row i (I j))ᵀ =
            Polynomial.C.mapMatrix (W.submatrix I id) := by
          ext p q; simp
        rw [hM, ← RingHom.map_det Polynomial.C]
      have hplZ : TauCeti.plucker (Zᵀ.map Polynomial.C * D).row
          (Set.powersetCard.ofFinEmbEquiv I) =
          Polynomial.C (planeMinor Z I) * ∏ p : Fin (m + 1), d (I p) := by
        rw [TauCeti.plucker_apply, Equiv.symm_apply_apply]
        have hmul_sub : (Matrix.of fun p q ↦ (Zᵀ.map Polynomial.C * D).row p (I q)) =
            (Matrix.of fun p q ↦ Polynomial.C (Z (I q) p)) * Matrix.diagonal (d ∘ I) := by
          ext p q; simp [D, Matrix.mul_diagonal]
        rw [hmul_sub, Matrix.det_mul, Matrix.det_diagonal, planeMinor_def, ← Matrix.det_transpose]
        have hM : (Matrix.of fun p q ↦ Polynomial.C (Z (I q) p))ᵀ =
            Polynomial.C.mapMatrix (Z.submatrix I id) := by
          ext p q; simp
        rw [hM, ← RingHom.map_det Polynomial.C]; rfl
      rw [hplZ, hplW]
      have hrearr : Polynomial.C (planeMinor Z I) * (∏ p, d (I p)) * Polynomial.C (planeMinor W I) =
          Polynomial.C (planeMinor Z I * planeMinor W I) * ∏ p, d (I p) := by
        rw [Polynomial.C_mul]; ring
      rw [hrearr, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      by_cases hU : ∃ p : Fin (m + 1), cMax < zeroCount k (I p)
      · rcases hU with ⟨p, hpU⟩
        have hd0 : d (I p) = 0 := by
          have hnot_lt : ¬ (I p : ℕ) < a := fun hlt ↦
            not_lt_of_gt hpU ((zeroCount_lt_iff_lt_blockMin k _ m').mpr hlt)
          simp [d, hnot_lt, ne_of_gt hpU]
        have hw0 : planeWeight k I = 0 := by
          rw [planeWeight_def]; refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
          by_contra hne
          have hzc := (relChar_ne_zero_iff_zeroCount_eq (orderEmb_id_le I p)).mp hne
          have hle : zeroCount k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.succ_le_succ hm)⟩ ≤ cMax :=
            zeroCount_mono k (Nat.le_of_lt_succ p.isLt)
          omega
        rw [Finset.prod_eq_zero (Finset.mem_univ p) hd0, Polynomial.coeff_zero, hw0]; ring
      · push Not at hU
        let SI : Finset (Fin (m + 1)) := Finset.univ.filter fun p ↦ (I p : ℕ) < a
        let cI : ℝ := ∏ p : Fin (m + 1), if a ≤ (I p : ℕ) then blockSign k (I p) else 1
        have hprod_d : (∏ p : Fin (m + 1), d (I p)) = Polynomial.C cI * Polynomial.X ^ SI.card := by
          have hd_eq : ∀ p : Fin (m + 1), d (I p) =
              Polynomial.C (if a ≤ (I p : ℕ) then blockSign k (I p) else 1) *
                (if p ∈ SI then Polynomial.X else 1) := fun p ↦ by
            by_cases hlt : (I p : ℕ) < a
            · have hpSI : p ∈ SI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              simp [d, hlt, Nat.not_le.mpr hlt, hpSI]
            · have hpSI : p ∉ SI := fun h ↦ hlt (Finset.mem_filter.mp h).2
              have hzc : zeroCount k (I p) = cMax := le_antisymm (hU p)
                ((zeroCount_blockMin k m').symm.trans_le (zeroCount_mono k (Nat.le_of_not_lt hlt)))
              simp [d, hlt, Nat.le_of_not_lt hlt, hzc, hpSI]
          simp_rw [hd_eq, Finset.prod_mul_distrib, ← map_prod Polynomial.C]
          congr 1
          rw [← Finset.prod_subset (Finset.subset_univ SI) fun p _ hp ↦ by simp [hp]]
          simp [Finset.prod_const]
        rw [hprod_d, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hcard_le : SI.card ≤ a := by
          by_cases ha0 : a = 0
          · have hSI : SI = ∅ := by ext p; simp [SI, ha0]
            rw [hSI, Finset.card_empty]; omega
          · let f : Fin (m + 1) → Fin a := fun p ↦
              if h : (I p : ℕ) < a then ⟨I p, h⟩ else ⟨0, Nat.pos_of_ne_zero ha0⟩
            have hinj : Set.InjOn f SI := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1 : (I p₁ : ℕ) < a := (Finset.mem_filter.mp hp₁).2
              have h2 : (I p₂ : ℕ) < a := (Finset.mem_filter.mp hp₂).2
              have heq' : (f p₁ : ℕ) = (f p₂ : ℕ) := congrArg Fin.val heq
              simp only [f, h1, h2, ↓reduceDIte] at heq'
              exact I.injective (Fin.ext heq')
            calc SI.card = (SI.image f).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ Fintype.card (Fin a) := Finset.card_le_univ _
              _ = a := Fintype.card_fin a
        split_ifs with hcard_eq
        · have hIL : ∀ p : Fin (m + 1), (p : ℕ) < a → (I p : ℕ) = (p : ℕ) := by
            rcases Nat.eq_zero_or_pos a with ha0 | hapos
            · intro p hp; omega
            · let q : Fin (m + 1) := ⟨a - 1, by omega⟩
              have hq_mem : q ∈ SI := by
                by_contra hq_not
                have hsub : SI ⊆ Finset.univ.filter (fun p : Fin (m + 1) ↦ (p : ℕ) < a - 1) := by
                  intro p hp
                  have hp' := (Finset.mem_filter.mp hp).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  by_contra hge
                  have hqp : q ≤ p := by simp [Fin.le_def, q]; omega
                  have hIqp : (I q : ℕ) ≤ (I p : ℕ) := I.monotone hqp
                  exact hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hIqp hp'⟩)
                have hlt_card : (Finset.univ.filter
                    (fun p : Fin (m + 1) ↦ (p : ℕ) < a - 1)).card < a := by
                  let emb1 : Fin (a - 1) → Fin (m + 1) := fun r ↦ ⟨r, by omega⟩
                  have heq_s : Finset.univ.filter (fun p : Fin (m + 1) ↦ (p : ℕ) < a - 1) =
                      Finset.univ.image emb1 := by
                    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_image]
                    exact ⟨fun h ↦ ⟨⟨p, h⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact r.isLt⟩
                  rw [heq_s, Finset.card_image_of_injective _
                    (fun _ _ h ↦ by injection h with h'; exact Fin.ext h'),
                    Finset.card_univ, Fintype.card_fin]
                  omega
                exact absurd (Finset.card_le_card hsub) (by omega)
              have hIq_lt : (I q : ℕ) < a := (Finset.mem_filter.mp hq_mem).2
              intro p hpa
              have hpq : p ≤ q := by simp [Fin.le_def, q]; omega
              have h1 := orderEmb_id_le I p
              have h2 := orderEmb_add_le I hpq
              have hq_val : (q : ℕ) = a - 1 := rfl
              have hdiff : (q : ℕ) - (p : ℕ) = a - 1 - (p : ℕ) := by rw [hq_val]
              omega
          have hIB : ∀ p : Fin (m + 1), a ≤ (p : ℕ) → zeroCount k (I p) = cMax := fun p hap ↦
            le_antisymm (hU p) ((zeroCount_blockMin k m').symm.trans_le
              (zeroCount_mono k (hap.trans (orderEmb_id_le I p))))
          have hcI_eq : cI = ∏ p : Fin (m + 1), if a ≤ (p : ℕ) then blockSign k (I p) else 1 := by
            refine Finset.prod_congr rfl fun p _ ↦ ?_
            by_cases hap : a ≤ (p : ℕ)
            · simp [hap, hap.trans (orderEmb_id_le I p)]
            · have hIp : (I p : ℕ) = (p : ℕ) := hIL p (Nat.lt_of_not_ge hap)
              simp [hap, hIp]
          rw [hcI_eq, planeWeight_eq_blockSign_prod (hm := hm) hk hIL hIB]; ring
        · have hw0 : planeWeight k I = 0 := by
            by_contra hw_ne
            obtain ⟨hIL, -⟩ := planeWeight_ne_zero_structure (hm := hm) hw_ne
            let embA : Fin a → Fin (m + 1) :=
              fun r ↦ ⟨r, Nat.lt_of_lt_of_le r.isLt (Nat.lt_succ_of_le ha_le).le⟩
            have hsub : Finset.univ.image embA ⊆ SI := by
              rintro p hp; rcases Finset.mem_image.mp hp with ⟨r, -, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hIL _ r.isLt]; exact r.isLt⟩
            have hge : a ≤ SI.card := by
              calc a = (Finset.univ.image embA).card := by
                      rw [Finset.card_image_of_injective _
                        (fun _ _ h ↦ by injection h with h'; exact Fin.ext h'),
                        Finset.card_univ, Fintype.card_fin]
                _ ≤ SI.card := Finset.card_le_card hsub
            exact hcard_eq (le_antisymm hge hcard_le)
          rw [hw0]; ring
    have hD_inv : Gtildeᵀ.map Polynomial.C * D * Gtilde.map Polynomial.C = D := by
      have hgram := (block_gram_preserve hk hG cMax).1
      ext i j
      have hLHS : (Gtildeᵀ.map Polynomial.C * D * Gtilde.map Polynomial.C) i j =
          ∑ r : Fin (n + 1), Gtilde r i • (d r * Polynomial.C (Gtilde r j)) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, D]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_eq_single r]
        · simp [Algebra.smul_def, mul_assoc]
        · intro t _ htr; simp [htr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRHS : D i j = if i = j then d i else 0 := rfl
      rw [hLHS, hRHS]
      by_cases hia : (i : ℕ) < a
      · by_cases hja : (j : ℕ) < a
        · rw [Finset.sum_eq_single i]
          · have hGi : Gtilde i i = 1 := by simp [Gtilde, hia]
            have hGj : Gtilde i j = if i = j then 1 else 0 := by simp [Gtilde, hia]
            have hdi : d i = Polynomial.X := by simp [d, hia]
            rw [hGi, hGj, hdi]; split_ifs with hij <;> simp
          · intro r _ hri
            by_cases hra : (r : ℕ) < a
            · have hGr : Gtilde r i = 0 := by
                simp only [Gtilde, Matrix.of_apply, hra, ↓reduceIte, hri, ↓reduceIte]
              simp [hGr]
            · have hzc : zeroCount k i ≠ cMax :=
                ne_of_lt ((zeroCount_lt_iff_lt_blockMin k i m').mpr hia)
              have hGr : Gtilde r i = 0 := by simp [Gtilde, hra, hzc]
              simp [hGr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hij : i ≠ j := fun e ↦ hja (e ▸ hia)
          simp only [hij, ↓reduceIte]
          have hsum0 : (∑ r : Fin (n + 1), Gtilde r i • (d r * Polynomial.C (Gtilde r j))) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases hra : (r : ℕ) < a
            · have hGr : Gtilde r j = 0 := by
                simp [Gtilde, hra, show r ≠ j from fun e ↦ hja (e ▸ hra)]
              simp [hGr]
            · have hzc : zeroCount k i ≠ cMax :=
                ne_of_lt ((zeroCount_lt_iff_lt_blockMin k i m').mpr hia)
              have hGr : Gtilde r i = 0 := by simp [Gtilde, hra, hzc]
              simp [hGr]
          exact congrArg (fun p : Polynomial ℝ ↦ p.coeff _) hsum0
      · by_cases hja : (j : ℕ) < a
        · have hij : i ≠ j := fun e ↦ hia (e.symm ▸ hja)
          simp only [hij, ↓reduceIte]
          have hsum0 : (∑ r : Fin (n + 1), Gtilde r i • (d r * Polynomial.C (Gtilde r j))) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases hra : (r : ℕ) < a
            · have hGr : Gtilde r i = 0 := by
                simp [Gtilde, hra, show r ≠ i from fun e ↦ hia (e ▸ hra)]
              simp [hGr]
            · have hzc : zeroCount k j ≠ cMax :=
                ne_of_lt ((zeroCount_lt_iff_lt_blockMin k j m').mpr hja)
              have hGr : Gtilde r j = 0 := by simp [Gtilde, hra, hzc]
              simp [hGr]
          exact congrArg (fun p : Polynomial ℝ ↦ p.coeff _) hsum0
        · have hsum_B : (∑ r : Fin (n + 1), Gtilde r i • (d r * Polynomial.C (Gtilde r j))) =
              Polynomial.C ((
                (Matrix.of fun r s ↦ if zeroCount k r = cMax ∧ zeroCount k s = cMax
                  then G r s else 0)ᵀ *
                Matrix.diagonal (fun r ↦ if zeroCount k r = cMax then blockSign k r else 0) *
                Matrix.of fun r s ↦ if zeroCount k r = cMax ∧ zeroCount k s = cMax
                  then G r s else 0) i j) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Matrix.diagonal_apply, map_sum, Polynomial.C_mul, Algebra.smul_def]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_eq_single r]
            · simp only [↓reduceIte]
              by_cases hra : (r : ℕ) < a
              · have hrc : zeroCount k r ≠ cMax :=
                  ne_of_lt ((zeroCount_lt_iff_lt_blockMin k r m').mpr hra)
                have hGr : Gtilde r i = 0 := by
                  simp [Gtilde, hra, show r ≠ i from fun e ↦ hia (e ▸ hra)]
                simp [hGr, hrc]
              · by_cases hrc : zeroCount k r = cMax
                · have hGi : Gtilde r i = if zeroCount k i = cMax then G r i else 0 := by
                    simp [Gtilde, hra, hrc]
                  have hGj : Gtilde r j = if zeroCount k j = cMax then G r j else 0 := by
                    simp [Gtilde, hra, hrc]
                  have hdr : d r = Polynomial.C (blockSign k r) := by simp [d, hra, hrc]
                  rw [hGi, hGj, hdr]
                  by_cases hi : zeroCount k i = cMax <;> by_cases hj : zeroCount k j = cMax
                  · simp only [hi, hj, ↓reduceIte, hrc, and_self, Polynomial.C_eq_algebraMap,
                      ← map_mul]; congr 1; ring
                  · simp [hi, hj, hrc]
                  · simp [hi, hj, hrc]
                  · simp [hi, hj, hrc]
                · have hdr : d r = 0 := by simp [d, hra, hrc]
                  simp [hdr, hrc]
            · intro t _ htr; simp [htr]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_B, hgram, Matrix.diagonal_apply]
          split_ifs with hij hzc
          · subst hij; simp [d, hia, hzc]
          · simp [d, hia, hzc]
          · simp
    rw [← hpoly_dot (Gtilde * X) (Gtilde * Y), ← hpoly_dot X Y]
    congr 3
    have htr1 :
        (Gtilde * X)ᵀ.map Polynomial.C = Xᵀ.map Polynomial.C * Gtildeᵀ.map Polynomial.C := by
      ext p q
      simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply, map_sum,
        Polynomial.C_mul]
      exact congrArg (fun p : Polynomial ℝ ↦ p.coeff _)
        (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
    have htr2 : ((Gtilde * Y)ᵀ.map Polynomial.C)ᵀ =
        Gtilde.map Polynomial.C * (Yᵀ.map Polynomial.C)ᵀ := by
      ext r j
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
        Polynomial.C_mul]
    rw [htr1, htr2]
    congr 1
    calc Xᵀ.map Polynomial.C * Gtildeᵀ.map Polynomial.C * D *
            (Gtilde.map Polynomial.C * (Yᵀ.map Polynomial.C)ᵀ)
        = Xᵀ.map Polynomial.C * (Gtildeᵀ.map Polynomial.C * D * Gtilde.map Polynomial.C) *
            (Yᵀ.map Polynomial.C)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Xᵀ.map Polynomial.C * D * (Yᵀ.map Polynomial.C)ᵀ := by rw [hD_inv]
  · have hemp : IsEmpty (Fin (m + 1) ↪o Fin (n + 1)) :=
      ⟨fun I ↦ hm (Nat.le_of_succ_le_succ
        (by simpa using Fintype.card_le_of_embedding I.toEmbedding))⟩
    simp [planeDot_def]

/-- Every plane frame $X$ over a characteristic tuple satisfies self-normalization
`planeDot k X X = 1`. -/
theorem IsPlaneFrame.planeDot_self_eq_one {hm : m ≤ n} {k : Fin n → ℝ}
    {X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} (hX : IsPlaneFrame hm k X) (hk : IsCharTuple k) :
    planeDot k X X = 1 := by
  obtain ⟨G, hG, rfl⟩ := hX.exists_isGeneralizedOrthogonal_firstCols hk
  have h1 : firstCols hm G = G * firstCols hm 1 := by rw [← firstCols_mul, Matrix.mul_one]
  rw [h1, hG.planeDot_mul hk, planeDot_def]
  let I₀ : Fin (m + 1) ↪o Fin (n + 1) := Fin.castLEOrderEmb (Nat.succ_le_succ hm)
  rw [Finset.sum_eq_single I₀]
  · have hm1 : planeMinor (firstCols hm 1) I₀ = 1 := by
      rw [planeMinor_def]
      have hsub :
          (firstCols hm (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).submatrix I₀ id = 1 := by
        ext p q; simp [firstCols_apply, I₀, Matrix.one_apply, Fin.castLE_inj]
      rw [hsub, Matrix.det_one]
    have hw1 : planeWeight k I₀ = 1 := by
      rw [planeWeight_def]; exact Finset.prod_eq_one fun p _ ↦ by
        simp only [I₀, Fin.castLEOrderEmb_apply]; exact relChar_self k _
    rw [hm1, hw1]; ring
  · intro I _ hI
    have hlast_gt : m < (I (Fin.last m) : ℕ) := by
      by_contra hle; exact hI (eq_castLEOrderEmb_of_last_le (hm := hm) (Nat.le_of_not_gt hle))
    have hm0 : planeMinor (firstCols hm 1) I = 0 := by
      rw [planeMinor_def]
      refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) fun q ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq, firstCols_apply]
      exact Matrix.one_apply_ne fun heq ↦ by
        have hval : (I (Fin.last m) : ℕ) = (q : ℕ) := congrArg Fin.val heq
        have := q.isLt; omega
    rw [hm0, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_1011_0706

end

end
