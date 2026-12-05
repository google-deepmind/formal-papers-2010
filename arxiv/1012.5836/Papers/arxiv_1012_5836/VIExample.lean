module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
W. Ross Morrow and Steven J. Skerlos, "Fixed-Point Approaches to Computing Bertrand-Nash
Equilibrium Prices Under Mixed-Logit Demand: A Technical Framework for Analysis and Efficient
Computational Methods", arXiv:1012.5836 (v1), https://arxiv.org/abs/1012.5836. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1012_5836.VIMonopolyOptimality

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Example `VIExample`: Four Distinct Variational Inequality Solutions vs. Unique $\zeta$ Fixed Point

Two-product (`J = 2`) simple-Logit monopoly classification of Example `VIExample`
(`othermethods.tex`, Section 5.1, lines 36–111) in Morrow & Skerlos (`arXiv:1012.5836v1`),
building on `Papers/arxiv_1012_5836/VIMonopolyModel.lean` and
`Papers/arxiv_1012_5836/VIMonopolyOptimality.lean`.

## Main declarations
- `Papers.arxiv_1012_5836.viSubEmb0`, `Papers.arxiv_1012_5836.viSubEmb1`: single-product
  embeddings `Fin 1 ↪ Fin 2` selecting products `0` and `1`.
- `Papers.arxiv_1012_5836.viExampleModel_subOptPrice_eq_iff`: single-product sub-equilibrium
  prices satisfy $q_1^* = q_2^* \leftrightarrow v_0 = v_1$.
- `Papers.arxiv_1012_5836.viExampleModel_isVISolution_iff`: exact classification of all
  variational inequality solutions on $[0, \varsigma]^2$ for $\alpha > 1$ as
  $\{\mathbf{p}^*, (\varsigma, \varsigma), (q_1^*, \varsigma), (\varsigma, q_2^*)\}$.
- `Papers.arxiv_1012_5836.viExampleModel_four_distinct_viSolutions_and_unique_max`: pairwise
  distinctness (`List.Nodup`) of the four variational inequality solutions, uniqueness of the
  $\mathbf{c} + \bsym{\zeta}$ fixed point $\mathbf{p}^*$, and strict monopoly profit dominance of
  $\mathbf{p}^*$ over the other three variational inequality solutions.

## Source correspondence
- `othermethods.tex`, Section 5.1 (lines 36–111):
  Example `\label{VIExample}`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

section VIExampleTwoProduct

/-- Embedding `Fin 1 ↪ Fin 2` selecting product `0`. -/
def viSubEmb0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Embedding `Fin 1 ↪ Fin 2` selecting product `1`. -/
def viSubEmb1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩

lemma viSubEmb0_def :
    viSubEmb0 = (⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) := rfl

lemma viSubEmb1_def :
    viSubEmb1 = (⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) := rfl

@[simp] lemma viSubEmb0_apply (i : Fin 1) : viSubEmb0 i = 0 := rfl
@[simp] lemma viSubEmb1_apply (i : Fin 1) : viSubEmb1 i = 1 := rfl

/-- Single-product sub-equilibrium prices `q_1^*` and `q_2^*` coincide if and only if
`v 0 = v 1`. -/
theorem viExampleModel_subOptPrice_eq_iff {c ς α : ℝ} (hς : c < ς) (hα : 0 < α)
    (v : Fin 2 → ℝ) (ϑ : ℝ) :
    viMonopolyOptPrice 1 c ς α hς hα (fun i ↦ v (viSubEmb0 i)) ϑ =
      viMonopolyOptPrice 1 c ς α hς hα (fun i ↦ v (viSubEmb1 i)) ϑ ↔ v 0 = v 1 := by
  constructor
  · intro heq
    obtain ⟨_, hqς, hroot0⟩ :=
      viMonopolyOptPrice_spec 1 c ς α hς hα (fun i ↦ v (viSubEmb0 i)) ϑ
    obtain ⟨_, _, hroot1⟩ :=
      viMonopolyOptPrice_spec 1 c ς α hς hα (fun i ↦ v (viSubEmb1 i)) ϑ
    rw [← heq] at hroot1
    simp only [viSubEmb0_apply, viSubEmb1_apply] at hqς hroot0 hroot1
    let q := viMonopolyOptPrice 1 c ς α hς hα (fun _ ↦ v 0) ϑ
    change q < ς at hqς
    change viMonopolyScalarEq c ς α (∑ _ : Fin 1, Real.exp (v 0)) ϑ q = 0 at hroot0
    change viMonopolyScalarEq c ς α (∑ _ : Fin 1, Real.exp (v 1)) ϑ q = 0 at hroot1
    simp only [Fin.sum_univ_one, viMonopolyScalarEq_def,
      max_eq_left (sub_pos.mpr hqς).le] at hroot0 hroot1
    have hpos : 0 < ς - q := sub_pos.mpr hqς
    have hdiff : ((ς - q) / α) * (ς - q) ^ α * (Real.exp (v 0) - Real.exp (v 1)) = 0 := by
      linear_combination hroot1 - hroot0
    have hfac_ne : ((ς - q) / α) * (ς - q) ^ α ≠ 0 :=
      (mul_pos (div_pos hpos hα) (Real.rpow_pos_of_pos hpos α)).ne'
    have hexp_eq : Real.exp (v 0) = Real.exp (v 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfac_ne)
    exact Real.exp_injective hexp_eq
  · intro hv
    have hfn : (fun i : Fin 1 ↦ v (viSubEmb0 i)) = fun i : Fin 1 ↦ v (viSubEmb1 i) := by
      ext i; simp [hv]
    rw [hfn]

/-- Exact classification of all variational inequality solutions on `[0, ς]^2` for `viExampleModel`
(`1 < α`): `p` solves `m.IsVISolution p` if and only if `p` is one of the four vectors
`pStar = (q*, q*)`, `(ς, ς)`, `(q_1^*, ς)`, or `(ς, q_2^*)`. -/
theorem viExampleModel_isVISolution_iff {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς) (hα : 1 < α)
    (v : Fin 2 → ℝ) (ϑ : ℝ) (p : Fin 2 → ℝ) :
    let m := viExampleModel c ς α hc hς v ϑ
    let hα0 : 0 < α := lt_trans zero_lt_one hα
    let pStar := viMonopolyOptVec 2 c ς α hς hα0 v ϑ
    let q₁ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb0 i)) ϑ
    let q₂ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb1 i)) ϑ
    m.IsVISolution p ↔ p = pStar ∨ p = (fun _ ↦ ς) ∨ p = ![q₁, ς] ∨ p = ![ς, q₂] := by
  dsimp only
  let hα0 : 0 < α := lt_trans zero_lt_one hα
  let m := viExampleModel c ς α hc hς v ϑ
  let pStar := viMonopolyOptVec 2 c ς α hς hα0 v ϑ
  let q₁ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb0 i)) ϑ
  let q₂ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb1 i)) ϑ
  obtain ⟨hςStar, hς_ne, hς_toReal⟩ := viMonopolyModel_ςStar 2 c ς α hc hς v ϑ
  have hm_util : m.IsMixedLogitUtility := viMonopolyModel_isMixedLogitUtility hc hς hα0 v ϑ
  have hm_dvl : m.HasDominatedVanishingLambda :=
    viMonopolyModel_hasDominatedVanishingLambda hc hς hα v ϑ
  constructor
  · intro hvi
    obtain ⟨hp_box, hp_ineq⟩ := m.isVISolution_iff.mp hvi
    have hp_bounds : ∀ k : Fin 2, 0 ≤ p k ∧ p k ≤ ς := by
      intro k
      have hk := (m.mem_viBox_iff_of_ne_top hς_ne).mp hp_box k
      rwa [show m.ςStar.toReal = ς from hς_toReal] at hk
    have hgrad_zero_of_lt : ∀ k : Fin 2, p k < ς → m.combinedGrad p k = 0 := by
      intro k hpk_lt
      have hmid_mem : Function.update p k ((p k + ς) / 2) ∈ m.viBox := by
        rw [m.mem_viBox_iff_of_ne_top hς_ne, show m.ςStar.toReal = ς from hς_toReal]
        intro j
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]
          exact ⟨by linarith [(hp_bounds j).1], by linarith⟩
        · simpa [Function.update_of_ne hjk] using hp_bounds j
      have hineq1 := hp_ineq _ hmid_mem
      have hdot1 : dotProduct (m.combinedGrad p) (p - Function.update p k ((p k + ς) / 2)) =
          m.combinedGrad p k * ((p k - ς) / 2) := by
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.sum_eq_single k]
        · simp only [Function.update_self]; ring
        · intro j _ hjk; simp [Function.update_of_ne hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hdot1] at hineq1
      have hgrad_nonpos : m.combinedGrad p k ≤ 0 := by
        by_contra hpos
        have hneg : m.combinedGrad p k * ((p k - ς) / 2) < 0 :=
          mul_neg_of_pos_of_neg (not_le.mp hpos) (by linarith)
        linarith
      have hpk_pos : 0 < p k := by
        refine lt_of_le_of_ne (hp_bounds k).1 fun h0 ↦ ?_
        have hpk0 : p k = 0 := h0.symm
        have hid := viMonopolyModel_top_identities hc hς hα0 v ϑ (p := p) (k := k) hpk_lt
        have hbnd := (viMonopolyModel_continuous_and_bounded_zetaExt hc hς hα0 v ϑ).2 p
          (fun j ↦ (hp_bounds j).1) k
        have hres_neg : p k - c - m.profit 0 p - (ς - p k) / α < 0 := by
          have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
          have hdiv_pos : 0 < ς / α := div_pos hς_pos hα0
          have hlb : -c ≤ m.profit 0 p := hbnd.1
          rw [hpk0, sub_zero]
          linarith
        have hpos_g : 0 < m.combinedGrad p k := by
          rw [show m.combinedGrad p k = _ from hid.2.2.2.2]
          exact mul_pos_of_neg_of_neg hid.2.1 hres_neg
        exact hpos_g.not_ge hgrad_nonpos
      have hzero_mem : Function.update p k 0 ∈ m.viBox := by
        rw [m.mem_viBox_iff_of_ne_top hς_ne, show m.ςStar.toReal = ς from hς_toReal]
        intro j
        by_cases hjk : j = k
        · subst hjk; simp [le_trans hc hς.le]
        · simpa [Function.update_of_ne hjk] using hp_bounds j
      have hineq2 := hp_ineq _ hzero_mem
      have hdot2 : dotProduct (m.combinedGrad p) (p - Function.update p k 0) =
          m.combinedGrad p k * p k := by
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.sum_eq_single k]
        · simp only [Function.update_self, sub_zero]
        · intro j _ hjk; simp [Function.update_of_ne hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hdot2] at hineq2
      have hgrad_nonneg : 0 ≤ m.combinedGrad p k := nonneg_of_mul_nonneg_left hineq2 hpk_pos
      exact le_antisymm hgrad_nonpos hgrad_nonneg
    have hsub_opt : ∀ (e : Fin 1 ↪ Fin 2) (r : ℝ), r < ς →
        p = m.extendFromSub e ![r] →
        r = viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (e i)) ϑ := by
      intro e r hr hp_ext
      have hsub_grad : (m.subModel e).combinedGrad ![r] 0 = 0 := by
        have hemb := m.combinedGrad_extendFromSub_emb hς_ne e ![r] 0
        have hr_e : p (e 0) < ς := by rw [hp_ext, m.extendFromSub_apply_emb]; exact hr
        rw [← hp_ext] at hemb; exact hemb.symm.trans (hgrad_zero_of_lt (e 0) hr_e)
      let me := viMonopolyModel 1 c ς α hc hς (fun i ↦ v (e i)) ϑ
      change me.combinedGrad ![r] 0 = 0 at hsub_grad
      have hr' : (![r] : Fin 1 → ℝ) 0 < ς := hr
      have hide := viMonopolyModel_top_identities hc hς hα0 (fun i ↦ v (e i)) ϑ
        (p := ![r]) (k := 0) hr'
      rw [hide.2.2.2.2] at hsub_grad
      have hrese := (mul_eq_zero.mp hsub_grad).resolve_left hide.2.1.ne
      have hfpe : (![r] : Fin 1 → ℝ) = (fun _ ↦ c) + me.zetaExt ![r] := by
        ext i; fin_cases i; change (![r] : Fin 1 → ℝ) 0 = c + me.zetaExt ![r] 0
        rw [viMonopolyModel_zetaExt_apply hc hς hα0 (fun s ↦ v (e s)) ϑ ![r] 0,
          max_eq_left (div_pos (sub_pos.mpr hr') hα0).le]; linarith
      exact (congr_fun
        ((viMonopolyModel_fixedPoint_iff hc hς hα0 (fun i ↦ v (e i)) ϑ ![r]).1.mp hfpe) 0).trans
        (viMonopolyOptVec_apply 1 c ς α hς hα0 (fun i ↦ v (e i)) ϑ 0)
    rcases lt_or_eq_of_le (hp_bounds 0).2 with hp0_lt | hp0_eq
    · rcases lt_or_eq_of_le (hp_bounds 1).2 with hp1_lt | hp1_eq
      · left
        have hfp : p = (fun _ ↦ c) + m.zetaExt p := by
          ext k
          have hk_lt : p k < ς := by fin_cases k <;> assumption
          have hg0 := hgrad_zero_of_lt k hk_lt
          have hid := viMonopolyModel_top_identities hc hς hα0 v ϑ (p := p) (k := k) hk_lt
          rw [show m.combinedGrad p k = _ from hid.2.2.2.2] at hg0
          have hres0 : p k - c - m.profit 0 p - (ς - p k) / α = 0 :=
            (mul_eq_zero.mp hg0).resolve_left hid.2.1.ne
          rw [Pi.add_apply, show m = viMonopolyModel 2 c ς α hc hς v ϑ from
            viExampleModel_def c ς α hc hς v ϑ,
            viMonopolyModel_zetaExt_apply hc hς hα0 v ϑ p k,
            max_eq_left (div_pos (sub_pos.mpr hk_lt) hα0).le]
          rw [show m = viMonopolyModel 2 c ς α hc hς v ϑ from
            viExampleModel_def c ς α hc hς v ϑ] at hres0
          exact eq_of_sub_eq_zero (by linear_combination hres0)
        rw [show m = viMonopolyModel 2 c ς α hc hς v ϑ from
          viExampleModel_def c ς α hc hς v ϑ] at hfp
        exact (viMonopolyModel_fixedPoint_iff hc hς hα0 v ϑ p).1.mp hfp
      · right; right; left
        have hp_ext : p = m.extendFromSub viSubEmb0 ![p 0] := by
          ext j; fin_cases j <;> dsimp only
          · change p 0 = m.extendFromSub viSubEmb0 ![p 0] (viSubEmb0 0)
            rw [m.extendFromSub_apply_emb]; simp
          · have hnot : (1 : Fin 2) ∉ Set.range viSubEmb0 := by rintro ⟨i, hi⟩; simp at hi
            change p 1 = m.extendFromSub viSubEmb0 ![p 0] 1
            rw [m.extendFromSub_apply_of_notMem viSubEmb0 ![p 0] hnot,
              show m.ςStar.toReal = ς from hς_toReal, hp1_eq]
        ext j; fin_cases j <;> dsimp only
        · exact hsub_opt viSubEmb0 (p 0) hp0_lt hp_ext
        · exact hp1_eq
    · rcases lt_or_eq_of_le (hp_bounds 1).2 with hp1_lt | hp1_eq
      · right; right; right
        have hp_ext : p = m.extendFromSub viSubEmb1 ![p 1] := by
          ext j; fin_cases j <;> dsimp only
          · have hnot : (0 : Fin 2) ∉ Set.range viSubEmb1 := by rintro ⟨i, hi⟩; simp at hi
            change p 0 = m.extendFromSub viSubEmb1 ![p 1] 0
            rw [m.extendFromSub_apply_of_notMem viSubEmb1 ![p 1] hnot,
              show m.ςStar.toReal = ς from hς_toReal, hp0_eq]
          · change p 1 = m.extendFromSub viSubEmb1 ![p 1] (viSubEmb1 0)
            rw [m.extendFromSub_apply_emb]; simp
        ext j; fin_cases j <;> dsimp only
        · exact hp0_eq
        · exact hsub_opt viSubEmb1 (p 1) hp1_lt hp_ext
      · right; left
        ext j; fin_cases j
        · exact hp0_eq
        · exact hp1_eq
  · have hsub_vi : ∀ e : Fin 1 ↪ Fin 2,
        m.IsVISolution
          (m.extendFromSub e (viMonopolyOptVec 1 c ς α hς hα0 (fun i ↦ v (e i)) ϑ)) := by
      intro e
      let subVec := viMonopolyOptVec 1 c ς α hς hα0 (fun i ↦ v (e i)) ϑ
      obtain ⟨_, _, hstat⟩ :=
        viMonopolyModel_fixedPoint_iff hc hς hα0 (fun i ↦ v (e i)) ϑ subVec
      have hςe := viMonopolyModel_ςStar 1 c ς α hc hς (fun i ↦ v (e i)) ϑ
      have hbox : subVec ∈ (m.subModel e).viBox := by
        rw [(m.subModel e).mem_viBox_iff_of_ne_top hςe.2.1,
          show (m.subModel e).ςStar.toReal = ς from hςe.2.2]
        intro idx
        obtain ⟨hqce, hqςe, _⟩ :=
          viMonopolyOptPrice_spec 1 c ς α hς hα0 (fun r ↦ v (e r)) ϑ
        rw [show subVec idx = _ from viMonopolyOptVec_apply 1 c ς α hς hα0 (fun i ↦ v (e i)) ϑ idx]
        exact ⟨le_trans hc hqce.le, hqςe.le⟩
      exact m.subEquilibriaSolveVI hς_ne hm_util hm_dvl e
        ((m.subModel e).isVISolution_of_isSimultaneouslyStationary hbox hstat)
    rintro (rfl | rfl | rfl | rfl)
    · obtain ⟨_, hpStar_dom, hpStar_stat⟩ :=
        viMonopolyModel_fixedPoint_iff hc hς hα0 v ϑ pStar
      have hpStar_box : pStar ∈ m.viBox := by
        rw [m.mem_viBox_iff_of_ne_top hς_ne, show m.ςStar.toReal = ς from hς_toReal]
        intro k
        have hk := (m.mem_priceDomain_iff.mp hpStar_dom) k
        rw [show m.ςStar = ENNReal.ofReal ς from hςStar] at hk
        exact ⟨hk.1.le, ((vi_ofReal_lt_iff (lt_of_le_of_lt hc hς) _).mp hk.2).le⟩
      exact m.isVISolution_of_isSimultaneouslyStationary hpStar_box hpStar_stat
    · have heq_const : (fun _ : Fin 2 ↦ ς) = fun _ : Fin 2 ↦ m.ςStar.toReal :=
        funext fun _ ↦ hς_toReal.symm
      rw [heq_const]; exact m.infinitySolvesVI hς_ne hm_util hm_dvl
    · have hext0 : m.extendFromSub viSubEmb0
          (viMonopolyOptVec 1 c ς α hς hα0 (fun i ↦ v (viSubEmb0 i)) ϑ) = ![q₁, ς] := by
        ext j; fin_cases j <;> dsimp only
        · change m.extendFromSub viSubEmb0 _ (viSubEmb0 0) = q₁
          rw [m.extendFromSub_apply_emb, viMonopolyOptVec_apply]
        · have hnot : (1 : Fin 2) ∉ Set.range viSubEmb0 := by rintro ⟨i, hi⟩; simp at hi
          change m.extendFromSub viSubEmb0 _ 1 = ς
          rw [m.extendFromSub_apply_of_notMem _ _ hnot, show m.ςStar.toReal = ς from hς_toReal]
      rw [← hext0]; exact hsub_vi viSubEmb0
    · have hext1 : m.extendFromSub viSubEmb1
          (viMonopolyOptVec 1 c ς α hς hα0 (fun i ↦ v (viSubEmb1 i)) ϑ) = ![ς, q₂] := by
        ext j; fin_cases j <;> dsimp only
        · have hnot : (0 : Fin 2) ∉ Set.range viSubEmb1 := by rintro ⟨i, hi⟩; simp at hi
          change m.extendFromSub viSubEmb1 _ 0 = ς
          rw [m.extendFromSub_apply_of_notMem _ _ hnot, show m.ςStar.toReal = ς from hς_toReal]
        · change m.extendFromSub viSubEmb1 _ (viSubEmb1 0) = q₂
          rw [m.extendFromSub_apply_emb, viMonopolyOptVec_apply]
      rw [← hext1]; exact hsub_vi viSubEmb1

/-- Summary theorem for Example `VIExample` (`1 < α`): the four variational inequality solutions
`[pStar, (ς, ς), (q_1^*, ς), (ς, q_2^*)]` are pairwise distinct (`List.Nodup`), `pStar` is the
unique fixed point of `c + m.zetaExt`, and `pStar` strictly dominates each of the other three
variational inequality solutions in monopoly profit. -/
theorem viExampleModel_four_distinct_viSolutions_and_unique_max {c ς α : ℝ} (hc : 0 ≤ c)
    (hς : c < ς) (hα : 1 < α) (v : Fin 2 → ℝ) (ϑ : ℝ) :
    let m := viExampleModel c ς α hc hς v ϑ
    let hα0 : 0 < α := lt_trans zero_lt_one hα
    let pStar := viMonopolyOptVec 2 c ς α hς hα0 v ϑ
    let q₁ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb0 i)) ϑ
    let q₂ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb1 i)) ϑ
    let sols : List (Fin 2 → ℝ) := [pStar, fun _ ↦ ς, ![q₁, ς], ![ς, q₂]]
    sols.Nodup ∧
      (∀ p, m.IsVISolution p ↔ p ∈ sols) ∧
      (∀ p, p = (fun _ ↦ c) + m.zetaExt p ↔ p = pStar) ∧
      (∀ p ∈ [fun _ ↦ ς, ![q₁, ς], ![ς, q₂]], m.profit 0 p < m.profit 0 pStar) := by
  dsimp only
  let hα0 : 0 < α := lt_trans zero_lt_one hα
  let m := viExampleModel c ς α hc hς v ϑ
  let pStar := viMonopolyOptVec 2 c ς α hς hα0 v ϑ
  let q₁ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb0 i)) ϑ
  let q₂ := viMonopolyOptPrice 1 c ς α hς hα0 (fun i ↦ v (viSubEmb1 i)) ϑ
  have hqStar_lt := (viMonopolyOptPrice_spec 2 c ς α hς hα0 v ϑ).2.1
  have hq₁_lt := (viMonopolyOptPrice_spec 1 c ς α hς hα0 (fun i ↦ v (viSubEmb0 i)) ϑ).2.1
  have hq₂_lt := (viMonopolyOptPrice_spec 1 c ς α hς hα0 (fun i ↦ v (viSubEmb1 i)) ϑ).2.1
  have hne_01 : pStar ≠ (fun _ ↦ ς) := fun h ↦
    hqStar_lt.ne ((viMonopolyOptVec_apply 2 c ς α hς hα0 v ϑ 0).symm.trans (congr_fun h 0))
  have hne_02 : pStar ≠ ![q₁, ς] := fun h ↦
    hqStar_lt.ne ((viMonopolyOptVec_apply 2 c ς α hς hα0 v ϑ 1).symm.trans (congr_fun h 1))
  have hne_03 : pStar ≠ ![ς, q₂] := fun h ↦
    hqStar_lt.ne ((viMonopolyOptVec_apply 2 c ς α hς hα0 v ϑ 0).symm.trans (congr_fun h 0))
  have hne_12 : (fun _ : Fin 2 ↦ ς) ≠ ![q₁, ς] := fun h ↦ hq₁_lt.ne' (congr_fun h 0)
  have hne_13 : (fun _ : Fin 2 ↦ ς) ≠ ![ς, q₂] := fun h ↦ hq₂_lt.ne' (congr_fun h 1)
  have hne_23 : (![q₁, ς] : Fin 2 → ℝ) ≠ ![ς, q₂] := fun h ↦ hq₁_lt.ne (congr_fun h 0)
  refine ⟨?_, fun p ↦ ?_, fun p ↦ (viMonopolyModel_fixedPoint_iff hc hς hα0 v ϑ p).1,
    fun p hp ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hne_01, hne_02, hne_03⟩, ⟨hne_12, hne_13⟩, hne_23⟩
  · have hiff := viExampleModel_isVISolution_iff hc hς hα v ϑ p
    dsimp only at hiff; rw [hiff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact viMonopolyModel_profit_lt_opt hc hς hα0 v ϑ hne_01.symm
    · exact viMonopolyModel_profit_lt_opt hc hς hα0 v ϑ hne_02.symm
    · exact viMonopolyModel_profit_lt_opt hc hς hα0 v ϑ hne_03.symm

end VIExampleTwoProduct

end Papers.arxiv_1012_5836
end
