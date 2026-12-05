module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxuan Ye, Prakash Narayan, "Secret Key
   and Private Key Constructions for Simple Multiterminal Source Models", arXiv:1008.2122 (v1),
   https://arxiv.org/abs/1008.2122. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1008_2122.ModelOne

import PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Appendix B Lemma 2 and Degraded BSC Cascade Monotonicity

Formalization of Appendix B of Ye–Narayan (`paper-final.tex:1599-1636`): characterization of
quasiadmissible error sets (`IsUpperSet`), explicit Hamming-weight polynomial for `μ_p(Ω)`,
Lemma 2 (`0 ≤ deriv` on `[0, 1]` and `0 < deriv` on `(0, 1)` for nonempty proper upper sets),
boundary and trivial-set checks for the unqualified `>` statement on `[0, 1]` (`∅`, `Set.univ`,
and boundary endpoints `p ∈ {0, 1}` for the `(3, 1)` repetition code), degraded BSC cascade
(`BSC(p₂) = BSC(q) ∘ BSC(p₁)`), and strict monotonicity of BSC coset/ML decoding error.

## Main declarations

- `Papers.arxiv_1008_2122.isUpperSet_iff_quasiadmissible`
- `Papers.arxiv_1008_2122.multilinearExt_const_eq_sum_bscNoiseProb`
- `Papers.arxiv_1008_2122.lemma_2_repaired_nonneg`
- `Papers.arxiv_1008_2122.lemma_2_repaired_pos`
- `Papers.arxiv_1008_2122.lemma_2_literal_disproof_endpoint`
- `Papers.arxiv_1008_2122.lemma_2_literal_disproof`
- `Papers.arxiv_1008_2122.lemma_2_literal_disproof_empty`
- `Papers.arxiv_1008_2122.lemma_2_literal_disproof_univ`
- `Papers.arxiv_1008_2122.bsc_degraded_cascade`
- `Papers.arxiv_1008_2122.bsc_ml_error_strictMono_of_ne_bot`
- `Papers.arxiv_1008_2122.bsc_ml_error_syndrome_lt_of_ne_bot`
- `Papers.arxiv_1008_2122.bsc_ml_error_mono`
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators
open Finset InformationTheory Matrix ProbabilityTheory Set TauCeti

private lemma zmod2_sum_univ {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (e.symm_apply_eq.mpr h).symm ha, ite_eq_left_iff.mpr fun h ↦
    absurd (e.apply_symm_apply b).symm h]

private lemma pmf_pi_map_comp {ι : Type*} [Fintype ι]
    {α β : Type*} [Finite α] (Q : PMF α) (f : α → β) :
    (PMF.pi fun _ : ι ↦ Q).map (fun x i ↦ f (x i)) = PMF.pi fun _ : ι ↦ Q.map f := by
  classical
  let _ := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  simp_rw [PMF.pi_apply, PMF.map_apply, tsum_fintype, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (fun i ↦ f (x i)) = y
  · have hi : ∀ i, y i = f (x i) := fun i ↦ (congrFun h i).symm
    split_ifs with h'
    · exact (Finset.prod_congr rfl fun i _ ↦ by
        split_ifs with h''
        · rfl
        · exact absurd (hi i) h'').symm
    · exact absurd h.symm h'
  · have ⟨i, hi⟩ : ∃ i, y i ≠ f (x i) := by
      by_contra hall; push Not at hall; exact h (funext fun i ↦ (hall i).symm)
    split_ifs with h'
    · exact absurd h'.symm h
    · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
        split_ifs with h''
        · exact absurd h'' hi
        · rfl)).symm

private lemma pmf_pi_prod_eq_map {ι : Type*} [Fintype ι]
    {α β : Type*} (p : PMF α) (q : PMF β) :
    ((PMF.pi fun _ : ι ↦ p).prod (PMF.pi fun _ : ι ↦ q)).map
        (fun uv t ↦ (uv.1 t, uv.2 t)) =
      PMF.pi fun _ : ι ↦ p.prod q := by
  classical
  let e : (ι → α) × (ι → β) ≃ (ι → α × β) :=
    ⟨fun uv t ↦ (uv.1 t, uv.2 t), fun z ↦ (fun t ↦ (z t).1, fun t ↦ (z t).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext z
  change (((PMF.pi fun _ : ι ↦ p).prod (PMF.pi fun _ : ι ↦ q)).map e) z = _
  rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply]
  simp_rw [e, Equiv.coe_fn_symm_mk, PMF.prod_apply, Finset.prod_mul_distrib]

/-- A subset `Ω ⊆ (ι → Bool)` is an `IsUpperSet` if and only if it is quasiadmissible in the
sense of `paper-final.tex:1604-1605` (closed under replacing `0` coordinates with `1`). -/
theorem isUpperSet_iff_quasiadmissible {ι : Type*} (Ω : Set (ι → Bool)) :
    IsUpperSet Ω ↔ ∀ u v : ι → Bool, (∀ i, u i = true → v i = true) → u ∈ Ω → v ∈ Ω := by
  constructor
  · intro h u v huv hu
    refine h (fun i ↦ ?_) hu
    cases hbi : u i
    · exact Bool.false_le _
    · simp [huv i hbi]
  · intro h u v huv hu
    exact h u v (fun i hi ↦ Bool.eq_true_of_true_le (hi ▸ huv i)) hu

/-- Explicit Hamming-weight polynomial identity for $\mu_p(\Omega)$ (`paper-final.tex:1612-1613`):
`multilinearExt Ω (fun _ ↦ p)` equals $\sum_{x \in \Omega} p^{w_H(x)} (1 - p)^{n - w_H(x)}$ for
every $p \in \mathbb{R}$. -/
theorem multilinearExt_const_eq_sum_bscNoiseProb {ι : Type*} [Fintype ι]
    (Ω : Set (ι → Bool)) (p : ℝ) :
    let _ : Fintype Ω := Fintype.ofFinite Ω
    multilinearExt Ω (fun _ ↦ p) =
      ∑ x ∈ Ω.toFinset,
        p ^ hammingNorm (boolVecEquivZModTwo ι x) *
          (1 - p) ^ (Fintype.card ι - hammingNorm (boolVecEquivZModTwo ι x)) := by
  classical
  intro _
  rw [multilinearExt_eq_sum_toFinset]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← bscNoiseProb_def, bscNoiseProb_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hωi : ω i <;> simp [boolVecEquivZModTwo_apply, boolZModTwoEquiv_apply, hωi]

/-- **Lemma 2 (repaired nonnegativity)**: for every quasiadmissible (`IsUpperSet`) subset
`Ω ⊆ (ι → Bool)` and every $t \in [0, 1]$, $\frac{d\mu_p(\Omega)}{dp}\big|_{p=t} \ge 0$. -/
theorem lemma_2_repaired_nonneg {ι : Type*} [Fintype ι]
    {Ω : Set (ι → Bool)} (hΩ : IsUpperSet Ω) (t : unitInterval) :
    0 ≤ deriv (fun s : ℝ ↦ multilinearExt Ω (fun _ ↦ s)) (t : ℝ) :=
  deriv_bernoulliHomMeasure_multilinearExt_nonneg hΩ t

/-- **Lemma 2 (repaired strict positivity)**: for every nonempty proper quasiadmissible
(`IsUpperSet`) subset `Ω ⊆ (ι → Bool)` and every interior point $t \in (0, 1)$,
$\frac{d\mu_p(\Omega)}{dp}\big|_{p=t} > 0$. -/
theorem lemma_2_repaired_pos {ι : Type*} [Fintype ι]
    {Ω : Set (ι → Bool)} (hΩ : IsUpperSet Ω) (hne : Ω.Nonempty) (hproper : Ω ≠ Set.univ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < deriv (fun s : ℝ ↦ multilinearExt Ω (fun _ ↦ s)) t :=
  deriv_bernoulliHomMeasure_multilinearExt_pos hΩ hne hproper ht0 ht1

/-- **Boundary-endpoint witness for Lemma 2** (`paper-final.tex:1606-1615`): for the `(3, 1)`
binary repetition code, `lexCosetErrorSet` is nonempty, proper, and quasiadmissible (`IsUpperSet`),
yet its derivative vanishes at both $p = 0$ and $p = 1$. -/
theorem lemma_2_literal_disproof_endpoint :
    let Ω := lexCosetErrorSet (repetitionCode (ZMod 2) (Fin 3))
    IsUpperSet Ω ∧ Ω.Nonempty ∧ Ω ≠ Set.univ ∧
      deriv (fun s : ℝ ↦ multilinearExt Ω (fun _ ↦ s)) 0 = 0 ∧
      deriv (fun s : ℝ ↦ multilinearExt Ω (fun _ ↦ s)) 1 = 0 := by
  intro Ω
  have hne : repetitionCode (ZMod 2) (Fin 3) ≠ ⊥ := by
    intro hbot
    have hmem : Function.const (Fin 3) (1 : ZMod 2) ∈ repetitionCode (ZMod 2) (Fin 3) :=
      (mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  refine ⟨isUpperSet_lexCosetErrorSet _, (lexCosetErrorSet_nonempty_iff _).mpr hne,
    lexCosetErrorSet_ne_univ _, ?_, ?_⟩
  · rw [deriv_multilinearExt_lexCosetErrorSet_repetitionCode_fin_three]; norm_num
  · rw [deriv_multilinearExt_lexCosetErrorSet_repetitionCode_fin_three]; norm_num

/-- **Boundary obstruction to strict positivity on `[0, 1]` in Lemma 2**: even under the
nonemptiness and properness assumptions, strict positivity at all $p \in [0, 1]$ does not hold at
the endpoints $p \in \{0, 1\}$. -/
theorem lemma_2_literal_disproof :
    ¬ ∀ {n : ℕ} (Ω : Set (Fin n → Bool)), IsUpperSet Ω → Ω.Nonempty → Ω ≠ Set.univ →
      ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < deriv (fun s : ℝ ↦ multilinearExt Ω (fun _ ↦ s)) p := by
  intro hall
  obtain ⟨hup, hne, hprop, hd0, _⟩ := lemma_2_literal_disproof_endpoint
  have hlt := hall (lexCosetErrorSet (repetitionCode (ZMod 2) (Fin 3))) hup hne hprop 0
    ⟨le_rfl, zero_le_one⟩
  linarith

/-- **Empty-set boundary check for Lemma 2**: $\emptyset$ is quasiadmissible
(`IsUpperSet`) and has zero derivative everywhere. -/
theorem lemma_2_literal_disproof_empty (ι : Type*) [Fintype ι] :
    IsUpperSet (∅ : Set (ι → Bool)) ∧
      ∀ p : ℝ, deriv (fun s : ℝ ↦ multilinearExt (∅ : Set (ι → Bool)) (fun _ ↦ s)) p = 0 := by
  refine ⟨isUpperSet_empty, fun p ↦ ?_⟩
  have hfn : (fun s : ℝ ↦ multilinearExt (∅ : Set (ι → Bool)) (fun _ ↦ s)) = fun _ ↦ 0 :=
    funext fun s ↦ multilinearExt_empty _
  rw [hfn, deriv_const]

/-- **Full-set boundary check for Lemma 2**: `Set.univ` is quasiadmissible
(`IsUpperSet`) and has zero derivative everywhere. -/
theorem lemma_2_literal_disproof_univ (ι : Type*) [Fintype ι] :
    IsUpperSet (Set.univ : Set (ι → Bool)) ∧
      ∀ p : ℝ,
        deriv (fun s : ℝ ↦ multilinearExt (Set.univ : Set (ι → Bool)) (fun _ ↦ s)) p = 0 := by
  refine ⟨isUpperSet_univ, fun p ↦ ?_⟩
  have hfn : (fun s : ℝ ↦ multilinearExt (Set.univ : Set (ι → Bool)) (fun _ ↦ s)) = fun _ ↦ 1 :=
    funext fun s ↦ multilinearExt_univ _
  rw [hfn, deriv_const]

/-- **Degraded BSC cascade** (`paper-final.tex:1633-1635`): for $0 < p_1 < p_2 < 1 / 2$,
$q = \frac{p_2 - p_1}{1 - 2 p_1}$ satisfies $0 < q < 1 / 2$, and cascading `BSC(p₁)` with
`BSC(q)` equals `BSC(p₂)` both single-letter and over any finite block `ι`. -/
theorem bsc_degraded_cascade {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hlt : p₁ < p₂) (hp₂ : p₂ < 1 / 2) :
    let q := (p₂ - p₁) / (1 - 2 * p₁)
    ∃ (hq0 : 0 < q) (hq1 : q < 1 / 2),
      ((modelOneNoisePMF p₁ hp₁.le (by linarith)).prod
          (modelOneNoisePMF q hq0.le (by linarith))).map (fun uv ↦ uv.1 + uv.2) =
        modelOneNoisePMF p₂ (by linarith) (by linarith) ∧
      ∀ (ι : Type*) [Fintype ι],
        ((PMF.pi fun _ : ι ↦ modelOneNoisePMF p₁ hp₁.le (by linarith)).prod
            (PMF.pi fun _ : ι ↦ modelOneNoisePMF q hq0.le (by linarith))).map
            (fun uv ↦ uv.1 + uv.2) =
          PMF.pi fun _ : ι ↦ modelOneNoisePMF p₂ (by linarith) (by linarith) := by
  intro q
  have hden : 0 < 1 - 2 * p₁ := by linarith
  have hq0 : 0 < q := div_pos (by linarith) hden
  have hq1 : q < 1 / 2 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  have hsingle : ((modelOneNoisePMF p₁ hp₁.le (by linarith)).prod
        (modelOneNoisePMF q hq0.le (by linarith))).map (fun uv ↦ uv.1 + uv.2) =
      modelOneNoisePMF p₂ (by linarith) (by linarith) := by
    ext v
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [zmod2_sum_univ, PMF.prod_apply, modelOneNoisePMF_apply]
    have ha00 : (0 : ZMod 2) + 0 = 0 := by decide
    have ha01 : (0 : ZMod 2) + 1 = 1 := by decide
    have ha10 : (1 : ZMod 2) + 0 = 1 := by decide
    have ha11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hq_mul : q * (1 - 2 * p₁) = p₂ - p₁ := div_mul_cancel₀ _ hden.ne'
    have hq_id : (1 - p₁) * q + p₁ * (1 - q) = p₂ := by
      calc (1 - p₁) * q + p₁ * (1 - q)
          = q * (1 - 2 * p₁) + p₁ := by ring
        _ = (p₂ - p₁) + p₁ := by rw [hq_mul]
        _ = p₂ := by ring
    have hq_id0 : (1 - p₁) * (1 - q) + p₁ * q = 1 - p₂ := by linarith
    rcases (by fin_cases v <;> [left; right] <;> rfl : v = 0 ∨ v = 1) with rfl | rfl
    · simp only [ha00, ha01, ha10, ha11, h01, h10, ↓reduceIte, add_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), hq_id0]
    · simp only [ha00, ha01, ha10, ha11, h10, ↓reduceIte, add_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), hq_id]
  refine ⟨hq0, hq1, hsingle, fun ι _ ↦ ?_⟩
  let addPair : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1 + p.2
  rw [show (fun uv : (ι → ZMod 2) × (ι → ZMod 2) ↦ uv.1 + uv.2) =
      (fun z : ι → ZMod 2 × ZMod 2 ↦ fun t ↦ addPair (z t)) ∘
        (fun uv t ↦ (uv.1 t, uv.2 t)) from rfl,
    ← PMF.map_comp, pmf_pi_prod_eq_map, pmf_pi_map_comp]
  have hsingle' : ((modelOneNoisePMF p₁ hp₁.le (by linarith)).prod
        (modelOneNoisePMF q hq0.le (by linarith))).map addPair =
      modelOneNoisePMF p₂ (by linarith) (by linarith) := hsingle
  rw [hsingle']

/-- **Strict monotonicity of BSC coset/ML decoding error** (`paper-final.tex:1629-1633`):
for any nontrivial binary linear code `C ≠ ⊥` and $0 \le p_1 < p_2 \le 1$, `bscCosetDecodingError
C p₁ < bscCosetDecodingError C p₂` (and likewise for syndrome ML decoders when $0 < p_1 < p_2 <
1 / 2$). -/
theorem bsc_ml_error_strictMono_of_ne_bot {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ 1) (hlt : p₁ < p₂) :
    bscCosetDecodingError C p₁ < bscCosetDecodingError C p₂ :=
  bscCosetDecodingError_strictMono_of_ne_bot hC hp₁ hp₂ hlt

/-- Syndrome maximum-likelihood comparison on `BSC(p₁)` vs `BSC(p₂)` for $0 < p_1 < p_2 < 1 / 2$
and any nontrivial code `C ≠ ⊥`. -/
theorem bsc_ml_error_syndrome_lt_of_ne_bot {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hlt : p₁ < p₂) (hp₂ : p₂ < 1 / 2)
    (f₁ f₂ : (ρ → ZMod 2) → (ι → ZMod 2))
    (hf₁ : ∀ v : ι → ZMod 2, H *ᵥ f₁ (H *ᵥ v) = H *ᵥ v ∧
      ∀ v' : ι → ZMod 2, H *ᵥ v' = H *ᵥ v → bscNoiseProb ι p₁ v' ≤ bscNoiseProb ι p₁ (f₁ (H *ᵥ v)))
    (hf₂ : ∀ v : ι → ZMod 2, H *ᵥ f₂ (H *ᵥ v) = H *ᵥ v ∧
      ∀ v' : ι → ZMod 2, H *ᵥ v' = H *ᵥ v →
        bscNoiseProb ι p₂ v' ≤ bscNoiseProb ι p₂ (f₂ (H *ᵥ v))) :
    (∑ v : ι → ZMod 2, if f₁ (H *ᵥ v) ≠ v then bscNoiseProb ι p₁ v else 0) <
      ∑ v : ι → ZMod 2, if f₂ (H *ᵥ v) ≠ v then bscNoiseProb ι p₂ v else 0 := by
  rw [bscCosetDecodingError_eq_sum_of_syndrome_ml hH hp₁ (hlt.trans hp₂) f₁ hf₁,
    bscCosetDecodingError_eq_sum_of_syndrome_ml hH (hp₁.trans hlt) hp₂ f₂ hf₂]
  exact bscCosetDecodingError_strictMono_of_ne_bot hC hp₁.le (by linarith) hlt

/-- **Monotonicity of BSC coset decoding error** for any binary linear code `C` (including
`C = ⊥`) and $0 \le p_1 \le p_2 \le 1$. -/
theorem bsc_ml_error_mono {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ 1) (hle : p₁ ≤ p₂) :
    bscCosetDecodingError C p₁ ≤ bscCosetDecodingError C p₂ :=
  bscCosetDecodingError_mono C hp₁ hp₂ hle

end Papers.arxiv_1008_2122

end
