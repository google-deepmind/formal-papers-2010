module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.Deg6GapIS
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and completeness of the degree-6 gap-IS reduction

This module proves the deterministic YES-instance independent-set lower bound and the
high-probability NO-instance independent-set upper bound for `deg6Graph`:

* On YES-instances (`1 - φ.unsatVal ≥ 199/200`), for every seed `w`, `deg6Graph N0 φ w` has an
  independent set `S ⊆ vertices.toFinset` with `200 * S.card ≥ 1999 * (repMult N0 φ * φ.length)`.
* On NO-instances (`1 - φ.unsatVal ≤ 176/200`), over a uniformly random seed
  `w : Fin (deg6SeedLen N0 φ) → Bool`, with probability at least `19 / 20`, every independent set
  `S ⊆ vertices.toFinset` satisfies `200 * S.card ≤ 1976 * (repMult N0 φ * φ.length)`.

## Main results

* `Papers.arxiv_1001_4987.deg6Graph_yes_indep`
* `Papers.arxiv_1001_4987.deg6Graph_no_bad_prob_le`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL

private theorem flatten_map_fst_eq_vars (ψ : CNF ℕ) : ψ.flatten.map Prod.fst = ψ.vars := rfl

private theorem deg6_replicate_facts (N0 : ℕ) {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    let M := repMult N0 φ
    let ψ := replicateCNF M φ
    let m' := ψ.length
    let V := ψ.distinctVars
    let lits := ψ.flatten
    let vars := lits.map Prod.fst
    m' = M * φ.length ∧
    ψ.IsExactThreeDistinct ∧
    lits.length = 3 * m' ∧
    vars.length = 3 * m' ∧
    (V.map fun v => vars.count v).sum = 3 * m' ∧
    (∀ v : ℕ, 3 * vars.count v ≤ 9 * m') := by
  intro M ψ m' V lits vars
  have hm'_eq : m' = M * φ.length := replicateCNF_length M φ
  have hψ_e3 : ψ.IsExactThreeDistinct := replicateCNF_isExactThreeDistinct M hφ
  have hlits_len : lits.length = 3 * m' := flatten_length_of_e3 hψ_e3
  have hvars_len : vars.length = 3 * m' := by simp [vars, hlits_len]
  have hsum_c : (V.map fun v => vars.count v).sum = 3 * m' := by
    rw [sum_count_distinctVars ψ, hvars_len]
  have hcnt_le : ∀ v : ℕ, 3 * vars.count v ≤ 9 * m' := fun v => by
    have : vars.count v ≤ vars.length := List.count_le_length
    omega
  exact ⟨hm'_eq, hψ_e3, hlits_len, hvars_len, hsum_c, hcnt_le⟩

/-! ### YES-instance deterministic independent-set lower bound -/

private theorem deg6Graph_yes_S_indep (N0 : ℕ) {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    (w : List Bool) (σ : ℕ → Bool)
    (hpick : ∀ j : Fin (replicateCNF (repMult N0 φ) φ).length,
      (replicateCNF (repMult N0 φ) φ)[j].eval σ = true →
      ∃ p : Fin 3, Literal.eval σ
        ((replicateCNF (repMult N0 φ) φ).flatten[3 * j.val + p.val]'(by
          rw [flatten_length_of_e3 (replicateCNF_isExactThreeDistinct (repMult N0 φ) hφ)]
          have := j.2; have := p.2; omega)) = true) :
    let ψ := replicateCNF (repMult N0 φ) φ
    let m' := ψ.length
    let V := ψ.distinctVars
    let vars := ψ.flatten.map Prod.fst
    let satClauses : Finset (Fin m') := Finset.univ.filter fun j => ψ[j].eval σ = true
    let chooseSlot (j : Fin m') : ℕ :=
      if h : ψ[j].eval σ = true then 3 * j.val + (Classical.choose (hpick j h)).val else 0
    let Scl : Finset ℕ := satClauses.image chooseSlot
    let Svar : Finset ℕ := (Finset.univ : Finset (Fin V.length)).biUnion fun u =>
      (Finset.range (3 * vars.count V[u.val])).image fun r => deg6VarVid m' u.val r (σ V[u.val])
    (deg6Graph N0 φ w).toSimpleGraph.IsIndepSet ((Scl ∪ Svar : Finset ℕ) : Set ℕ) := by
  classical
  intro ψ m' V vars satClauses chooseSlot Scl Svar
  set lits := ψ.flatten
  set t := deg6BitWidth m'
  set varStr := deg6VarStride m'
  have hψ_e3 : ψ.IsExactThreeDistinct := replicateCNF_isExactThreeDistinct (repMult N0 φ) hφ
  have hlits_len : lits.length = 3 * m' := flatten_length_of_e3 hψ_e3
  have hvars_len : vars.length = 3 * m' := by rw [List.length_map]; exact hlits_len
  have hcnt_le : ∀ v : ℕ, 3 * vars.count v ≤ 9 * m' := fun v => by
    have : vars.count v ≤ vars.length := List.count_le_length; omega
  have hScl_lt : ∀ x ∈ Scl, x < 3 * m' := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' : ψ[j].eval σ = true := (Finset.mem_filter.mp hj).2
    simp only [chooseSlot, hj', ↓reduceDIte]
    have := (Classical.choose (hpick j hj')).2; omega
  have hSvar_ge : ∀ x ∈ Svar, 3 * m' ≤ x := by
    intro x hx
    obtain ⟨u, _, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx'
    exact deg6VarVid_ge m' u.val r _
  intro a ha b hb _ hadj
  rw [Graph.toSimpleGraph_adj] at hadj
  suffices hno : ∀ x y : ℕ, (x, y) ∈ (deg6Graph N0 φ w).edges →
      x ∈ Scl ∪ Svar → y ∈ Scl ∪ Svar → False by
    rcases hadj.2 with h | h
    · exact hno a b h ha hb
    · exact hno b a h hb ha
  intro x y hxy hx hy
  rcases List.mem_append.mp hxy with h12 | hm
  · rcases List.mem_append.mp h12 with htri | hatt
    · obtain ⟨j, hj, h3⟩ := List.mem_flatMap.mp htri
      have hj_lt : j < m' := List.mem_range.mp hj
      have hlt_xy : x < 3 * m' ∧ y < 3 * m' ∧ x / 3 = j ∧ y / 3 = j ∧ x ≠ y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hxcl : x ∈ Scl := (Finset.mem_union.mp hx).resolve_right fun h =>
        absurd (hSvar_ge x h) (by omega)
      have hycl : y ∈ Scl := (Finset.mem_union.mp hy).resolve_right fun h =>
        absurd (hSvar_ge y h) (by omega)
      obtain ⟨j₁, h1, rfl⟩ := Finset.mem_image.mp hxcl
      obtain ⟨j₂, h2, rfl⟩ := Finset.mem_image.mp hycl
      have h1' : ψ[j₁].eval σ = true := (Finset.mem_filter.mp h1).2
      have h2' : ψ[j₂].eval σ = true := (Finset.mem_filter.mp h2).2
      simp only [chooseSlot, h1', h2', ↓reduceDIte] at hlt_xy
      have hp1 := (Classical.choose (hpick j₁ h1')).2
      have hp2 := (Classical.choose (hpick j₂ h2')).2
      have hj12 : j₁ = j₂ := Fin.ext (by omega)
      subst hj12; exact hlt_xy.2.2.2.2 rfl
    · obtain ⟨⟨l, idx⟩, hzi, h3⟩ := List.mem_flatMap.mp hatt
      obtain ⟨hlt_idx, hl_eq⟩ := mem_zipIdx_lt_and_get hzi
      change idx < lits.length at hlt_idx
      change lits[idx]'hlt_idx = l at hl_eq
      have hx_eq : x = idx := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
        rcases h3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      subst x
      have hxcl : idx ∈ Scl := (Finset.mem_union.mp hx).resolve_right fun h =>
        absurd (hSvar_ge idx h) (by omega)
      obtain ⟨j, hj, hidx_eq⟩ := Finset.mem_image.mp hxcl
      have hj' : ψ[j].eval σ = true := (Finset.mem_filter.mp hj).2
      have hsat_l : σ l.1 = l.2 := by
        have hspec := Classical.choose_spec (hpick j hj')
        simp only [chooseSlot, hj', ↓reduceDIte] at hidx_eq
        have hget : lits[idx]'hlt_idx =
            lits[3 * j.val + (Classical.choose (hpick j hj')).val]'(by omega) := by
          congr 1; exact hidx_eq.symm
        rw [← Literal.eval_eq_true_iff, ← hl_eq, hget]; exact hspec
      have hl_in_V : l.1 ∈ V := by
        rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars]
        exact List.mem_map.mpr ⟨l, hl_eq ▸ List.getElem_mem hlt_idx, rfl⟩
      have hrk_lt : (vars.take idx).count l.1 < vars.count l.1 := by
        have hidx_v : idx < vars.length := by rw [hvars_len]; omega
        have hget_v : vars[idx]'hidx_v = l.1 := by
          simp only [vars, List.getElem_map]; exact congrArg Prod.fst hl_eq
        simpa [hget_v] using count_take_lt_count hidx_v
      have hyvar : y ∈ Svar := (Finset.mem_union.mp hy).resolve_left fun h => by
        have hlt := hScl_lt y h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
        rcases h3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact not_lt.mpr (deg6VarVid_ge m' (V.idxOf l.1) (3 * (vars.take idx).count l.1) (!l.2))
            hlt
        · exact not_lt.mpr
            (deg6VarVid_ge m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 1) (!l.2)) hlt
        · exact not_lt.mpr
            (deg6VarVid_ge m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 2) (!l.2)) hlt
      obtain ⟨u', _, hy'⟩ := Finset.mem_biUnion.mp hyvar
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy'
      have hr'_lt9 : r' < 9 * m' := lt_of_lt_of_le (Finset.mem_range.mp hr') (hcnt_le _)
      have h3rk_lt : 3 * (vars.take idx).count l.1 + 2 < 9 * m' := by
        have := hcnt_le l.1; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
      have hpol_eq : V.idxOf l.1 = u'.val ∧ (!l.2) = σ V[u'.val] := by
        rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · change deg6VarVid m' u'.val r' (σ V[u'.val]) =
            deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1) (!l.2) at h
          obtain ⟨hu', _, hb'⟩ := deg6VarVid_inj hr'_lt9 (by omega) h; exact ⟨hu'.symm, hb'.symm⟩
        · change deg6VarVid m' u'.val r' (σ V[u'.val]) =
            deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 1) (!l.2) at h
          obtain ⟨hu', _, hb'⟩ := deg6VarVid_inj hr'_lt9 (by omega) h; exact ⟨hu'.symm, hb'.symm⟩
        · change deg6VarVid m' u'.val r' (σ V[u'.val]) =
            deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 2) (!l.2) at h
          obtain ⟨hu', _, hb'⟩ := deg6VarVid_inj hr'_lt9 (by omega) h; exact ⟨hu'.symm, hb'.symm⟩
      have hv_eq : V[u'.val] = l.1 := by
        have hi := List.idxOf_lt_length_iff.mpr hl_in_V
        have hg := List.getElem_idxOf hi
        rw [← hg]; congr 1; exact hpol_eq.1.symm
      rw [hv_eq, hsat_l] at hpol_eq
      cases l.2 <;> simp at hpol_eq
  · obtain ⟨⟨v', u'⟩, _, h5⟩ := List.mem_flatMap.mp hm
    obtain ⟨c, _, hr⟩ := List.mem_flatMap.mp h5
    obtain ⟨r, hr_rng, heq⟩ := List.mem_map.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    set nu' := 3 * vars.count v'
    have hr_lt : r < nu' := List.mem_range.mp hr_rng
    have hpr_eq := lehmerPermList_getD_eq_decodedPerm nu' t
      (w.drop (u' * varStr + c * (nu' * t))) ⟨r, hr_lt⟩
    have hr_lt9 : r < 9 * m' := lt_of_lt_of_le hr_lt (hcnt_le v')
    have hpr_lt9 : (lehmerPermList nu' t
        (w.drop (u' * varStr + c * (nu' * t)))).getD r 0 < 9 * m' := by
      rw [hpr_eq]
      exact lt_of_lt_of_le (decodedPerm nu' t (w.drop (u' * varStr + c * (nu' * t)))
        ⟨r, hr_lt⟩).2 (hcnt_le v')
    have hxvar : deg6VarVid m' u' r true ∈ Svar := (Finset.mem_union.mp hx).resolve_left fun h => by
      have hge := deg6VarVid_ge m' u' r true
      have hlt := hScl_lt _ h
      change deg6VarVid m' u' r true < 3 * m' at hlt
      omega
    have hyvar : deg6VarVid m' u'
        ((lehmerPermList nu' t (w.drop (u' * varStr + c * (nu' * t)))).getD r 0) false ∈ Svar :=
      (Finset.mem_union.mp hy).resolve_left fun h =>
        not_lt.mpr (deg6VarVid_ge m' u'
          ((lehmerPermList nu' t (w.drop (u' * varStr + c * (nu' * t)))).getD r 0) false)
          (hScl_lt _ h)
    obtain ⟨u₁, _, hx1⟩ := Finset.mem_biUnion.mp hxvar
    obtain ⟨r₁, hr1, hx1'⟩ := Finset.mem_image.mp hx1
    obtain ⟨u₂, _, hy2⟩ := Finset.mem_biUnion.mp hyvar
    obtain ⟨r₂, hr2, hy2'⟩ := Finset.mem_image.mp hy2
    obtain ⟨hu1, _, hb1⟩ := deg6VarVid_inj (lt_of_lt_of_le (Finset.mem_range.mp hr1) (hcnt_le _))
      hr_lt9 hx1'
    obtain ⟨hu2, _, hb2⟩ := deg6VarVid_inj (lt_of_lt_of_le (Finset.mem_range.mp hr2) (hcnt_le _))
      hpr_lt9 hy2'
    have hu12 : u₁ = u₂ := Fin.ext (hu1.trans hu2.symm)
    subst hu12; rw [hb1] at hb2; cases hb2

theorem deg6Graph_yes_indep (N0 : ℕ) {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    (hyes : (199 / 200 : ℝ) ≤ 1 - φ.unsatVal) (w : List Bool) :
    ∃ S : Finset ℕ, S ⊆ (deg6Graph N0 φ w).vertices.toFinset ∧
      (deg6Graph N0 φ w).toSimpleGraph.IsIndepSet (S : Set ℕ) ∧
      1999 * (repMult N0 φ * φ.length) ≤ 200 * S.card := by
  classical
  let M := repMult N0 φ
  let ψ := replicateCNF M φ
  let m' := ψ.length
  let V := ψ.distinctVars
  let lits := ψ.flatten
  let vars := lits.map Prod.fst
  obtain ⟨hm'_eq, hψ_e3, hlits_len, hvars_len, hsum_c, hcnt_le⟩ :
      m' = M * φ.length ∧ ψ.IsExactThreeDistinct ∧ lits.length = 3 * m' ∧
        vars.length = 3 * m' ∧ (V.map fun v => vars.count v).sum = 3 * m' ∧
        ∀ v : ℕ, 3 * vars.count v ≤ 9 * m' := deg6_replicate_facts N0 hφ
  obtain ⟨σ, hσ⟩ := φ.exists_countUnsat_div_eq_unsatVal
  have hunsat_le : 200 * ψ.countUnsat σ ≤ m' := by
    rw [hm'_eq, replicateCNF_countUnsat]
    rcases Nat.eq_zero_or_pos φ.length with h0 | hpos
    · have hc0 : φ.countUnsat σ = 0 := by
        have := φ.countUnsat_le_length σ; omega
      simp [h0, hc0]
    · have h1 : (φ.countUnsat σ : ℝ) / φ.length ≤ 1 / 200 := by linarith
      have hposR : (0 : ℝ) < φ.length := by exact_mod_cast hpos
      rw [div_le_div_iff₀ hposR (by norm_num)] at h1
      have h1' : (200 * φ.countUnsat σ : ℝ) ≤ (φ.length : ℝ) := by linarith
      have hnat : 200 * φ.countUnsat σ ≤ φ.length := by exact_mod_cast h1'
      calc 200 * (M * φ.countUnsat σ) = M * (200 * φ.countUnsat σ) := by ring
        _ ≤ M * φ.length := Nat.mul_le_mul_left M hnat
  let satClauses : Finset (Fin m') := Finset.univ.filter fun j => ψ[j].eval σ = true
  have hsat_card : satClauses.card + ψ.countUnsat σ = m' := by
    rw [CNF.countUnsat_eq_card]
    have hdisj : Disjoint satClauses (Finset.univ.filter fun j : Fin m' => ψ[j].eval σ =
      false) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [satClauses, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : satClauses ∪ (Finset.univ.filter fun j : Fin m' => ψ[j].eval σ = false) =
        Finset.univ := by
      ext j; simp only [Finset.mem_union, satClauses, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases ψ[j].eval σ <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpick : ∀ j : Fin m', ψ[j].eval σ = true →
      ∃ p : Fin 3, Literal.eval σ (lits[3 * j.val + p.val]'(by omega)) = true := by
    intro j hj
    rw [Clause.eval_eq_true_iff] at hj
    obtain ⟨l, hl, hσl⟩ := hj
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
    have hp3 : p < 3 := by
      have hlen := (hψ_e3 ψ[j.val] (List.getElem_mem j.2)).1
      change p < ψ[j.val].length at hp; omega
    refine ⟨⟨p, hp3⟩, ?_⟩
    rw [flatten_getElem_of_e3 hψ_e3 j.val j.2 p hp3, Literal.eval_eq_true_iff]
    exact hσl
  let chooseSlot (j : Fin m') : ℕ :=
    if h : ψ[j].eval σ = true then 3 * j.val + (Classical.choose (hpick j h)).val else 0
  let Scl : Finset ℕ := satClauses.image chooseSlot
  let Svar : Finset ℕ := (Finset.univ : Finset (Fin V.length)).biUnion fun u =>
    (Finset.range (3 * vars.count V[u.val])).image fun r => deg6VarVid m' u.val r (σ V[u.val])
  let S : Finset ℕ := Scl ∪ Svar
  have hScl_lt : ∀ x ∈ Scl, x < 3 * m' := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' : ψ[j].eval σ = true := (Finset.mem_filter.mp hj).2
    simp only [chooseSlot, hj', ↓reduceDIte]
    have := (Classical.choose (hpick j hj')).2
    omega
  have hSvar_ge : ∀ x ∈ Svar, 3 * m' ≤ x := by
    intro x hx
    obtain ⟨u, _, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx'
    exact deg6VarVid_ge m' u.val r _
  have hScl_card : Scl.card = satClauses.card := by
    refine Finset.card_image_of_injOn fun j₁ h1 j₂ h2 heq => ?_
    have h1' : ψ[j₁].eval σ = true := (Finset.mem_filter.mp h1).2
    have h2' : ψ[j₂].eval σ = true := (Finset.mem_filter.mp h2).2
    simp only [chooseSlot, h1', h2', ↓reduceDIte] at heq
    have hp1 := (Classical.choose (hpick j₁ h1')).2
    have hp2 := (Classical.choose (hpick j₂ h2')).2
    exact Fin.ext (by omega)
  have hSvar_card : Svar.card = 9 * m' := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ u : Fin V.length,
          ((Finset.range (3 * vars.count V[u.val])).image fun r =>
            deg6VarVid m' u.val r (σ V[u.val])).card = 3 * vars.count V[u.val] := by
        intro u
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro r₁ h1 r₂ h2 heq
        exact (deg6VarVid_inj (lt_of_lt_of_le (Finset.mem_range.mp h1) (hcnt_le _))
          (lt_of_lt_of_le (Finset.mem_range.mp h2) (hcnt_le _)) heq).2.1
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      have hsum_fin : (∑ u : Fin V.length, vars.count V[u.val]) =
          (V.map fun v => vars.count v).sum := by
        rw [← List.sum_ofFn]; congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      rw [hsum_fin, hsum_c]; ring
    · intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨r₁, hr1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr2, heq⟩ := Finset.mem_image.mp h2
        have h := deg6VarVid_inj (lt_of_lt_of_le (Finset.mem_range.mp hr2) (hcnt_le _))
          (lt_of_lt_of_le (Finset.mem_range.mp hr1) (hcnt_le _)) heq
        exact hne (Fin.ext h.1.symm)
  have hS_sub : S ⊆ (deg6Graph N0 φ w).vertices.toFinset := by
    intro x hx
    rw [List.mem_toFinset, deg6Graph_vertices_eq]
    dsimp only
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact List.mem_append_left _ (List.mem_range.mpr (hScl_lt x h1))
    · obtain ⟨u, _, hx'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx'
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(V[u.val], u.val), ?_, ?_⟩)
      · rw [List.mem_zipIdx_iff_getElem?]
        change V[u.val]? = some V[u.val]
        exact List.getElem?_eq_getElem u.2
      · refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), ?_⟩
        cases σ V[u.val] <;> simp [m', ψ, M]
  have hS_indep : (deg6Graph N0 φ w).toSimpleGraph.IsIndepSet (S : Set ℕ) :=
    deg6Graph_yes_S_indep N0 hφ w σ hpick
  have hS_card : S.card = satClauses.card + 9 * m' := by
    have hdisj : Disjoint Scl Svar := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := hScl_lt x h1; have := hSvar_ge x h2; omega
    rw [Finset.card_union_of_disjoint hdisj, hScl_card, hSvar_card]
  refine ⟨S, hS_sub, hS_indep, ?_⟩
  rw [← hm'_eq, hS_card]
  omega

/-! ### NO-instance deterministic bound given good expander matchings -/

/-- Decoded 5-tuple of matchings for variable block `u` of `deg6Graph N0 φ w`. -/
private noncomputable def deg6VarPerms (N0 : ℕ) (φ : CNF ℕ) (w : List Bool)
    (u : Fin (replicateCNF (repMult N0 φ) φ).distinctVars.length) :
    Fin 5 → Equiv.Perm (Fin (3 * ((replicateCNF (repMult N0 φ) φ).flatten.map Prod.fst).count
      (replicateCNF (repMult N0 φ) φ).distinctVars[u.val])) :=
  let ψ := replicateCNF (repMult N0 φ) φ
  let m' := ψ.length
  let nu := 3 * (ψ.flatten.map Prod.fst).count ψ.distinctVars[u.val]
  fun c =>
    decodedPerm nu (deg6BitWidth m')
      (w.drop (u.val * deg6VarStride m' + c.val * (nu * deg6BitWidth m')))

private theorem deg6Graph_no_var_bound {N0 : ℕ} {φ : CNF ℕ} (w : List Bool)
    {S : Finset ℕ} (hSsub : S ⊆ (deg6Graph N0 φ w).vertices.toFinset) (σ : ℕ → Bool) :
    let ψ := replicateCNF (repMult N0 φ) φ
    let m' := ψ.length
    let V := ψ.distinctVars
    let vars := ψ.flatten.map Prod.fst
    let sideFin (u : Fin V.length) (b : Bool) : Finset (Fin (3 * vars.count V[u.val])) :=
      Finset.univ.filter fun r => deg6VarVid m' u.val r.val b ∈ S
    (S.filter fun x => ¬ x < 3 * m').card ≤
      ∑ u : Fin V.length, ((sideFin u (σ V[u.val])).card + (sideFin u (!(σ V[u.val]))).card) := by
  classical
  intro ψ m' V vars sideFin
  let varImgs (u : Fin V.length) : Finset ℕ :=
    ((sideFin u (σ V[u.val])).image fun r => deg6VarVid m' u.val r.val (σ V[u.val])) ∪
    ((sideFin u (!(σ V[u.val]))).image fun r => deg6VarVid m' u.val r.val (!(σ V[u.val])))
  have hcov : (S.filter fun x => ¬ x < 3 * m') ⊆
      (Finset.univ : Finset (Fin V.length)).biUnion varImgs := by
    intro x hx
    obtain ⟨hxS, hxge⟩ := Finset.mem_filter.mp hx
    have hxm : x ∈ (deg6Graph N0 φ w).vertices := List.mem_toFinset.mp (hSsub hxS)
    rcases List.mem_append.mp hxm with hcl | hvar
    · exact absurd (List.mem_range.mp hcl) hxge
    · obtain ⟨⟨v0, u⟩, hvu, hrm⟩ := List.mem_flatMap.mp hvar
      obtain ⟨r, hrr, hbm⟩ := List.mem_flatMap.mp hrm
      obtain ⟨hu_lt, hv0_eq⟩ := mem_zipIdx_lt_and_get hvu
      have hr_lt : r < 3 * vars.count V[u] := by rw [hv0_eq]; exact List.mem_range.mp hrr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨⟨u, hu_lt⟩, ?_⟩
      rcases hbm with rfl | rfl
      · cases hσu : σ V[u]
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, ?_, ?_⟩)
          · simp only [sideFin, Finset.mem_filter, Finset.mem_univ, true_and, hσu]; exact hxS
          · simp only [hσu]; rfl
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, ?_, ?_⟩)
          · simp only [sideFin, Finset.mem_filter, Finset.mem_univ, true_and, hσu,
              Bool.not_true]; exact hxS
          · simp only [hσu, Bool.not_true]; rfl
      · cases hσu : σ V[u]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, ?_, ?_⟩)
          · simp only [sideFin, Finset.mem_filter, Finset.mem_univ, true_and, hσu,
              Bool.not_false]; exact hxS
          · simp only [hσu, Bool.not_false]; rfl
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, ?_, ?_⟩)
          · simp only [sideFin, Finset.mem_filter, Finset.mem_univ, true_and, hσu]; exact hxS
          · simp only [hσu]; rfl
  calc (S.filter fun x => ¬ x < 3 * m').card ≤
        ((Finset.univ : Finset (Fin V.length)).biUnion varImgs).card := Finset.card_le_card hcov
    _ ≤ ∑ u : Fin V.length, (varImgs u).card := Finset.card_biUnion_le
    _ ≤ ∑ u : Fin V.length, ((sideFin u (σ V[u.val])).card + (sideFin u (!(σ V[u.val]))).card) :=
        Finset.sum_le_sum fun u _ =>
          (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

private theorem deg6Graph_no_det {N0 : ℕ} {φ : CNF ℕ}
    (hφ : φ.IsExactThreeDistinct) (hφ_ne : 1 ≤ φ.length)
    (hno : 1 - φ.unsatVal ≤ 176 / 200) (w : List Bool)
    (hgood : ∀ u : Fin (replicateCNF (repMult N0 φ) φ).distinctVars.length,
      GoodMatchings (3 * ((replicateCNF (repMult N0 φ) φ).flatten.map Prod.fst).count
        (replicateCNF (repMult N0 φ) φ).distinctVars[u.val]) (deg6VarPerms N0 φ w u)) :
    GraphIndepCardBound (deg6Graph N0 φ w) (1976 * (repMult N0 φ * φ.length)) := by
  classical
  rw [graphIndepCardBound_iff]
  set M := repMult N0 φ
  set ψ := replicateCNF M φ
  set m' := ψ.length
  set V := ψ.distinctVars
  set lits := ψ.flatten
  set vars := lits.map Prod.fst
  set t := deg6BitWidth m'
  obtain ⟨hm'_eq, hψ_e3, hlits_len, hvars_len, hsum_c, hcnt_le⟩ :
      m' = M * φ.length ∧ ψ.IsExactThreeDistinct ∧ lits.length = 3 * m' ∧
        vars.length = 3 * m' ∧ (V.map fun v => vars.count v).sum = 3 * m' ∧
        ∀ v : ℕ, 3 * vars.count v ≤ 9 * m' := deg6_replicate_facts N0 hφ
  have hunsat_ge : ∀ σ : ℕ → Bool, 24 * m' ≤ 200 * ψ.countUnsat σ := by
    intro σ
    rw [hm'_eq, replicateCNF_countUnsat]
    have hposR : (0 : ℝ) < φ.length := by exact_mod_cast hφ_ne
    have h1 : (24 / 200 : ℝ) ≤ (φ.countUnsat σ : ℝ) / φ.length := by
      linarith [φ.unsatVal_le σ]
    rw [div_le_div_iff₀ (by norm_num) hposR] at h1
    have h1' : (24 * φ.length : ℝ) ≤ (200 * φ.countUnsat σ : ℝ) := by linarith
    have hnat : 24 * φ.length ≤ 200 * φ.countUnsat σ := by exact_mod_cast h1'
    calc 24 * (M * φ.length) = M * (24 * φ.length) := by ring
      _ ≤ M * (200 * φ.countUnsat σ) := Nat.mul_le_mul_left M hnat
      _ = 200 * (M * φ.countUnsat σ) := by ring
  intro S hSsub hSind
  rw [← hm'_eq]
  let sideFin (u : Fin V.length) (b : Bool) : Finset (Fin (3 * vars.count V[u.val])) :=
    Finset.univ.filter fun r => deg6VarVid m' u.val r.val b ∈ S
  let σ : ℕ → Bool := fun v =>
    if h : v ∈ V then
      decide ((sideFin ⟨V.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ false).card ≤
        (sideFin ⟨V.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ true).card)
    else false
  have hσ_get : ∀ u : Fin V.length,
      σ V[u.val] = decide ((sideFin u false).card ≤ (sideFin u true).card) := by
    intro u
    have hmem : V[u.val] ∈ V := List.getElem_mem u.2
    have hidx : V.idxOf V[u.val] = u.val :=
      List.Nodup.idxOf_getElem (CNF.nodup_distinctVars ψ) u.val u.2
    have hfin : (⟨V.idxOf V[u.val], List.idxOf_lt_length_iff.mpr hmem⟩ : Fin V.length) = u :=
      Fin.ext hidx
    have hcard : ∀ b, (sideFin ⟨V.idxOf V[u.val], List.idxOf_lt_length_iff.mpr hmem⟩ b).card =
        (sideFin u b).card := fun b => congrArg (fun u' => (sideFin u' b).card) hfin
    simp only [σ, hmem, ↓reduceDIte, hcard]
  let Maj (u : Fin V.length) := sideFin u (σ V[u.val])
  let Min (u : Fin V.length) := sideFin u (!(σ V[u.val]))
  let miss (u : Fin V.length) : ℕ := 3 * vars.count V[u.val] - (Maj u).card
  -- By `GoodMatchings`, `3 * (Min u).card ≤ 2 * miss u`.
  have hmin_le : ∀ u : Fin V.length, 3 * (Min u).card ≤ 2 * miss u := by
    intro u
    set nu := 3 * vars.count V[u.val]
    have hno_edge : ∀ (c : Fin 5) (r : Fin nu),
        r ∈ sideFin u true → deg6VarPerms N0 φ w u c r ∉ sideFin u false := by
      intro c r hr1 hr2
      have h1 : deg6VarVid m' u.val r.val true ∈ S := (Finset.mem_filter.mp hr1).2
      have h2 : deg6VarVid m' u.val (deg6VarPerms N0 φ w u c r).val false ∈ S :=
        (Finset.mem_filter.mp hr2).2
      have hedge : (deg6VarVid m' u.val r.val true,
          deg6VarVid m' u.val (deg6VarPerms N0 φ w u c r).val false) ∈
            (deg6Graph N0 φ w).edges := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(V[u.val], u.val), ?_, ?_⟩)
        · rw [List.mem_zipIdx_iff_getElem?]
          change V[u.val]? = some V[u.val]
          exact List.getElem?_eq_getElem u.2
        · refine List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.2, ?_⟩
          refine List.mem_map.mpr ⟨r.val, List.mem_range.mpr r.2, ?_⟩
          rw [lehmerPermList_getD_eq_decodedPerm nu t _ r]
          rfl
      have hne : deg6VarVid m' u.val r.val true ≠
          deg6VarVid m' u.val (deg6VarPerms N0 φ w u c r).val false := fun h => by
        have := (deg6VarVid_inj (lt_of_lt_of_le r.2 (hcnt_le _))
          (lt_of_lt_of_le (deg6VarPerms N0 φ w u c r).2 (hcnt_le _)) h).2.2
        cases this
      exact hSind h1 h2 hne ((Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl hedge⟩)
    rcases eq_or_ne (Min u).card 0 with h0 | hne0
    · rw [h0]; omega
    have hpos : 1 ≤ (Min u).card := Nat.pos_of_ne_zero hne0
    by_cases hle : (sideFin u false).card ≤ (sideFin u true).card
    · have hσt : σ V[u.val] = true := by rw [hσ_get u]; exact decide_eq_true hle
      have hM : Maj u = sideFin u true := by dsimp only [Maj]; rw [hσt]
      have hm : Min u = sideFin u false := by dsimp only [Min]; rw [hσt]; rfl
      rw [hm] at hpos
      dsimp only [miss]; rw [hM, hm]
      refine (hgood u).2 (sideFin u false) (sideFin u true) hpos hle fun c y hy hinv => ?_
      have := hno_edge c ((deg6VarPerms N0 φ w u c)⁻¹ y) hinv
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this hy
    · have hσf : σ V[u.val] = false := by rw [hσ_get u]; exact decide_eq_false hle
      have hM : Maj u = sideFin u false := by dsimp only [Maj]; rw [hσf]
      have hm : Min u = sideFin u true := by dsimp only [Min]; rw [hσf]; rfl
      rw [hm] at hpos
      dsimp only [miss]; rw [hM, hm]
      exact (hgood u).1 (sideFin u true) (sideFin u false) hpos (by omega) hno_edge
  -- Bound clause vertices in `S`.
  let clSet (j : Fin m') : Finset ℕ := S.filter fun x => 3 * j.val ≤ x ∧ x < 3 * j.val + 3
  have hcl_le1 : ∀ j : Fin m', (clSet j).card ≤ 1 := by
    intro j
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    by_contra hne
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hxR := (Finset.mem_filter.mp hx).2
    have hyR := (Finset.mem_filter.mp hy).2
    have hadj : (deg6Graph N0 φ w).toSimpleGraph.Adj x y := by
      rw [Graph.toSimpleGraph_adj]
      refine ⟨hne, ?_⟩
      have htri_mem : ∀ p : ℕ × ℕ,
          p ∈ [(3 * j.val, 3 * j.val + 1), (3 * j.val + 1, 3 * j.val + 2),
            (3 * j.val + 2, 3 * j.val)] → p ∈ (deg6Graph N0 φ w).edges := fun p hp =>
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.2, hp⟩))
      have hcases : (x, y) ∈ [(3 * j.val, 3 * j.val + 1), (3 * j.val + 1, 3 * j.val + 2),
          (3 * j.val + 2, 3 * j.val)] ∨
          (y, x) ∈ [(3 * j.val, 3 * j.val + 1), (3 * j.val + 1, 3 * j.val + 2),
            (3 * j.val + 2, 3 * j.val)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        omega
      exact hcases.imp (htri_mem _) (htri_mem _)
    exact hSind hxS hyS hne hadj
  let falsHit : Finset (Fin m') := Finset.univ.filter fun j =>
    ψ[j].eval σ = false ∧ (clSet j).Nonempty
  let missPool : Finset ℕ := (Finset.univ : Finset (Fin V.length)).biUnion fun u =>
    ((Finset.univ : Finset (Fin (3 * vars.count V[u.val]))).filter fun r =>
      r ∉ Maj u).image fun r => deg6VarVid m' u.val r.val (σ V[u.val])
  have hmissPool_card : missPool.card = ∑ u : Fin V.length, miss u := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injOn]
      · have hcomp : (Finset.univ.filter fun r : Fin (3 * vars.count V[u.val]) => r ∉ Maj u) =
            (Maj u)ᶜ := by ext r; simp
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (deg6VarVid_inj (lt_of_lt_of_le r₁.2 (hcnt_le _))
          (lt_of_lt_of_le r₂.2 (hcnt_le _)) heq).2.1
    · intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Fin.ext (deg6VarVid_inj (lt_of_lt_of_le r₂.2 (hcnt_le _))
          (lt_of_lt_of_le r₁.2 (hcnt_le _)) heq).1.symm)
  have h3fals_le : 3 * falsHit.card ≤ ∑ u : Fin V.length, miss u := by
    rw [← hmissPool_card]
    have hcard_prod : (falsHit ×ˢ (Finset.univ : Finset (Fin 3))).card = 3 * falsHit.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    rw [← hcard_prod]
    let witnessIdx (j : Fin m') : ℕ :=
      if h : (clSet j).Nonempty then h.choose else 0
    let fMap (jq : Fin m' × Fin 3) : ℕ :=
      let idx := witnessIdx jq.1
      let l := lits.getD idx (0, false)
      deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + jq.2.val) (!l.2)
    refine Finset.card_le_card_of_injOn fMap (fun jq hjq => ?_) (fun jq₁ h1 jq₂ h2 heq => ?_)
    · obtain ⟨hj, _⟩ := Finset.mem_product.mp hjq
      obtain ⟨hfals, hne⟩ := (Finset.mem_filter.mp hj).2
      set idx := witnessIdx jq.1
      have hidx_mem : idx ∈ clSet jq.1 := by
        simp only [idx, witnessIdx, hne, ↓reduceDIte]; exact hne.choose_spec
      have hidxS : idx ∈ S := (Finset.mem_filter.mp hidx_mem).1
      have hidxR := (Finset.mem_filter.mp hidx_mem).2
      have hidx_lt : idx < lits.length := by omega
      have hl_get : lits.getD idx (0, false) = lits[idx]'hidx_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
      set l := lits[idx]'hidx_lt
      have hp_lt : idx - 3 * jq.1.val < 3 := by omega
      have hl_in_cl : l ∈ ψ[jq.1.val] := by
        have h1 := flatten_getElem_of_e3 hψ_e3 jq.1.val jq.1.2 (idx - 3 * jq.1.val) hp_lt
        have hadd : 3 * jq.1.val + (idx - 3 * jq.1.val) = idx := by omega
        have h2 : l = ψ[jq.1.val][idx - 3 * jq.1.val]'(by
            rw [(hψ_e3 _ (List.getElem_mem jq.1.2)).1]; exact hp_lt) := by
          simpa [l, hadd] using h1
        rw [h2]; exact List.getElem_mem _
      have hpol_eq : (!l.2) = σ l.1 := by
        have hnf : Literal.eval σ l = false := by
          by_contra h
          have ht : Literal.eval σ l = true := Bool.eq_true_of_not_eq_false h
          have hclt : ψ[jq.1].eval σ = true :=
            (Clause.eval_eq_true_iff σ _).mpr ⟨l, hl_in_cl, (Literal.eval_eq_true_iff σ l).mp ht⟩
          rw [hclt] at hfals; cases hfals
        simp only [Literal.eval, beq_eq_false_iff_ne] at hnf
        cases hσv : σ l.1 <;> cases hl2 : l.2 <;> simp_all
      have hl_in_V : l.1 ∈ V := by
        rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars]
        exact List.mem_map.mpr ⟨l, List.getElem_mem hidx_lt, rfl⟩
      have hu_lt : V.idxOf l.1 < V.length := List.idxOf_lt_length_iff.mpr hl_in_V
      have hVu : V[V.idxOf l.1]'hu_lt = l.1 := List.getElem_idxOf hu_lt
      have hrk_lt : (vars.take idx).count l.1 < vars.count l.1 := by
        have hidx_v : idx < vars.length := by rw [hvars_len]; omega
        have hget_v : vars[idx]'hidx_v = l.1 := by simp [vars, l]
        simpa [hget_v] using count_take_lt_count hidx_v
      have hslot_lt : 3 * (vars.take idx).count l.1 + jq.2.val < 3 * vars.count l.1 := by
        have := jq.2.2; omega
      have hnotS : deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 +
          jq.2.val) (!l.2) ∉ S := by
        intro hinS
        have hedge : (idx, deg6VarVid m' (V.idxOf l.1)
            (3 * (vars.take idx).count l.1 + jq.2.val) (!l.2)) ∈ (deg6Graph N0 φ w).edges := by
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨(l, idx), ?_, ?_⟩))
          · rw [List.mem_zipIdx_iff_getElem?]
            change lits[idx]? = some l
            exact List.getElem?_eq_getElem hidx_lt
          · have hq3 : ∀ q : Fin 3,
                (idx, deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + q.val) (!l.2)) ∈
                [(idx, deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1) (!l.2)),
                 (idx, deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 1) (!l.2)),
                 (idx, deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 +
                   2) (!l.2))] := by
              rintro ⟨q, hq⟩; interval_cases q <;> simp
            exact hq3 jq.2
        have hne_v : idx ≠ deg6VarVid m' (V.idxOf l.1)
            (3 * (vars.take idx).count l.1 + jq.2.val) (!l.2) := by
          have := deg6VarVid_ge m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + jq.2.val) (!l.2)
          omega
        exact hSind hidxS hinS hne_v ((Graph.toSimpleGraph_adj).mpr ⟨hne_v, Or.inl hedge⟩)
      simp only [Finset.mem_coe, missPool, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter]
      refine ⟨⟨V.idxOf l.1, hu_lt⟩, ⟨3 * (vars.take idx).count l.1 + jq.2.val,
          by rw [hVu]; exact hslot_lt⟩, ?_, ?_⟩
      · simp only [Maj, sideFin, Finset.mem_filter, Finset.mem_univ, true_and, hVu]
        rw [← hpol_eq]; exact hnotS
      · dsimp only [fMap]; rw [hl_get, hVu, ← hpol_eq]
    · obtain ⟨hj1, _⟩ := Finset.mem_product.mp h1
      obtain ⟨hj2, _⟩ := Finset.mem_product.mp h2
      have hne1 : (clSet jq₁.1).Nonempty := (Finset.mem_filter.mp hj1).2.2
      have hne2 : (clSet jq₂.1).Nonempty := (Finset.mem_filter.mp hj2).2.2
      set idx₁ := witnessIdx jq₁.1
      set idx₂ := witnessIdx jq₂.1
      have hm1 : idx₁ ∈ clSet jq₁.1 := by
        simp only [idx₁, witnessIdx, hne1, ↓reduceDIte]; exact hne1.choose_spec
      have hm2 : idx₂ ∈ clSet jq₂.1 := by
        simp only [idx₂, witnessIdx, hne2, ↓reduceDIte]; exact hne2.choose_spec
      have hR1 := (Finset.mem_filter.mp hm1).2
      have hR2 := (Finset.mem_filter.mp hm2).2
      have hlt1 : idx₁ < lits.length := by omega
      have hlt2 : idx₂ < lits.length := by omega
      have hg1 : lits.getD idx₁ (0, false) = lits[idx₁]'hlt1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]; rfl
      have hg2 : lits.getD idx₂ (0, false) = lits[idx₂]'hlt2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]; rfl
      dsimp only [fMap] at heq
      rw [hg1, hg2] at heq
      have hrk1 : (vars.take idx₁).count (lits[idx₁]'hlt1).1 < vars.count (lits[idx₁]'hlt1).1 := by
        have hi : idx₁ < vars.length := by rw [hvars_len]; omega
        simpa [vars] using count_take_lt_count hi
      have hrk2 : (vars.take idx₂).count (lits[idx₂]'hlt2).1 < vars.count (lits[idx₂]'hlt2).1 := by
        have hi : idx₂ < vars.length := by rw [hvars_len]; omega
        simpa [vars] using count_take_lt_count hi
      have hs1 : 3 * (vars.take idx₁).count (lits[idx₁]'hlt1).1 + jq₁.2.val < 9 * m' := by
        have := hcnt_le (lits[idx₁]'hlt1).1; have := jq₁.2.2; omega
      have hs2 : 3 * (vars.take idx₂).count (lits[idx₂]'hlt2).1 + jq₂.2.val < 9 * m' := by
        have := hcnt_le (lits[idx₂]'hlt2).1; have := jq₂.2.2; omega
      obtain ⟨hu_eq, hslot_eq, _⟩ := deg6VarVid_inj hs1 hs2 heq
      have hl1_in : (lits[idx₁]'hlt1).1 ∈ V := by
        rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt1, rfl⟩
      have hl2_in : (lits[idx₂]'hlt2).1 ∈ V := by
        rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt2, rfl⟩
      have hv_eq : (lits[idx₁]'hlt1).1 = (lits[idx₂]'hlt2).1 := by
        have hi1 := List.idxOf_lt_length_iff.mpr hl1_in
        have hi2 := List.idxOf_lt_length_iff.mpr hl2_in
        rw [← List.getElem_idxOf hi1, ← List.getElem_idxOf hi2]
        congr 1
      have hq_eq : jq₁.2 = jq₂.2 := Fin.ext (by have := jq₁.2.2; have := jq₂.2.2; omega)
      have hrk_eq : (vars.take idx₁).count (lits[idx₁]'hlt1).1 =
          (vars.take idx₂).count (lits[idx₂]'hlt2).1 := by
        have := jq₁.2.2; have := jq₂.2.2; omega
      have hidx_eq : idx₁ = idx₂ := by
        have hi1 : idx₁ < vars.length := by rw [hvars_len]; omega
        have hi2 : idx₂ < vars.length := by rw [hvars_len]; omega
        exact count_take_inj hi1 hi2 (by simp [vars, hv_eq]) (by simpa [vars] using hrk_eq)
      have hj_eq : jq₁.1 = jq₂.1 := Fin.ext (by omega)
      exact Prod.ext hj_eq hq_eq
  -- Partition `S` into clause and variable vertices.
  let Scl_all : Finset ℕ := S.filter (· < 3 * m')
  let Svar_all : Finset ℕ := S.filter (fun x => ¬ x < 3 * m')
  have hpart : S.card = Scl_all.card + Svar_all.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := (· < 3 * m'))).symm
  have hcl_bound : Scl_all.card ≤ (m' - ψ.countUnsat σ) + falsHit.card := by
    have hcov : Scl_all ⊆ (Finset.univ : Finset (Fin m')).biUnion clSet := by
      intro x hx
      obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, clSet, Finset.mem_filter]
      exact ⟨⟨x / 3, by omega⟩, hxS, by dsimp only; omega, by dsimp only; omega⟩
    have hsum_cl : Scl_all.card ≤ ∑ j : Fin m', (clSet j).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hsum_split : (∑ j : Fin m', (clSet j).card) ≤
        (Finset.univ.filter fun j : Fin m' => ψ[j].eval σ = true).card + falsHit.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin m' => ψ[j].eval σ = true)]
      refine add_le_add ?_ ?_
      · calc ∑ j ∈ Finset.univ.filter fun j : Fin m' => ψ[j].eval σ = true, (clSet j).card
            ≤ ∑ _ ∈ Finset.univ.filter fun j : Fin m' => ψ[j].eval σ = true, 1 :=
              Finset.sum_le_sum fun j _ => hcl_le1 j
          _ = _ := by simp
      · calc ∑ j ∈ Finset.univ.filter fun j : Fin m' => ¬ ψ[j].eval σ = true, (clSet j).card
            ≤ ∑ j ∈ Finset.univ.filter fun j : Fin m' => ¬ ψ[j].eval σ = true,
                if (clSet j).Nonempty then 1 else 0 := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs with hne
              · exact hcl_le1 j
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          _ = falsHit.card := by
              rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
              congr 1
    have hsat_eq : (Finset.univ.filter fun j : Fin m' => ψ[j].eval σ = true).card =
        m' - ψ.countUnsat σ := by
      rw [CNF.countUnsat_eq_card]
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m'))) (p := fun j => ψ[j].eval σ = true)
      have h2 : (Finset.univ.filter fun j : Fin m' => ¬ ψ[j].eval σ = true) =
          (Finset.univ.filter fun j : Fin m' => ψ[j].eval σ = false) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [h2, Finset.card_univ, Fintype.card_fin] at h1
      exact Nat.eq_sub_of_add_eq h1
    omega
  have hvar_bound : Svar_all.card ≤ ∑ u : Fin V.length, ((Maj u).card + (Min u).card) :=
    deg6Graph_no_var_bound w hSsub σ
  have hsum_nu : (∑ u : Fin V.length, 3 * vars.count V[u.val]) = 9 * m' := by
    rw [← Finset.mul_sum]
    have hsum_fin : (∑ u : Fin V.length, vars.count V[u.val]) =
        (V.map fun v => vars.count v).sum := by
      rw [← List.sum_ofFn]; congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hsum_fin, hsum_c]; ring
  have h3var : 3 * (∑ u : Fin V.length, ((Maj u).card + (Min u).card)) +
      (∑ u : Fin V.length, miss u) ≤ 3 * (9 * m') := by
    rw [← hsum_nu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hm := hmin_le u
    have hMaj_le : (Maj u).card ≤ 3 * vars.count V[u.val] := by
      simpa using Finset.card_le_univ (Maj u)
    dsimp only [miss] at hm ⊢
    omega
  have h3S : 3 * S.card ≤ 3 * (m' - ψ.countUnsat σ) + 3 * (9 * m') := by omega
  have hS_bound : S.card ≤ (m' - ψ.countUnsat σ) + 9 * m' := by omega
  have huns := hunsat_ge σ
  have hcu_le : ψ.countUnsat σ ≤ m' := ψ.countUnsat_le_length σ
  omega

/-! ### NO-instance probabilistic independent-set upper bound -/

theorem deg6Graph_no_bad_prob_le {N0 : ℕ} (hN0_ge : 1000 ≤ N0)
    (hN0_exp : ∀ n : ℕ, N0 ≤ n →
      ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
          ¬ GoodMatchings n π).card : ℝ) / ((n.factorial : ℝ) ^ 5) ≤ 4 / (n : ℝ) ^ 2)
    {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) (hφ_ne : 1 ≤ φ.length)
    (hno : 1 - φ.unsatVal ≤ 176 / 200) :
    ((Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
        ¬ GraphIndepCardBound (deg6Graph N0 φ (List.ofFn w))
          (1976 * (repMult N0 φ * φ.length))).card : ℝ) /
      (2 : ℝ) ^ (deg6SeedLen N0 φ) ≤ 1 / 20 := by
  classical
  set M := repMult N0 φ
  set ψ := replicateCNF M φ
  set m' := ψ.length
  set V := ψ.distinctVars
  set lits := ψ.flatten
  set vars := lits.map Prod.fst
  set t := deg6BitWidth m'
  set varStr := deg6VarStride m'
  have hM_ge1 : 1 ≤ M := one_le_repMult N0 φ
  obtain ⟨_, hψ_e3, hlits_len, hvars_len, _, hcnt_le⟩ :
      m' = M * φ.length ∧ ψ.IsExactThreeDistinct ∧ lits.length = 3 * m' ∧
        vars.length = 3 * m' ∧ (V.map fun v => vars.count v).sum = 3 * m' ∧
        ∀ v : ℕ, 3 * vars.count v ≤ 9 * m' := deg6_replicate_facts N0 hφ
  have hcov_bad : (Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
        ¬ GraphIndepCardBound (deg6Graph N0 φ (List.ofFn w)) (1976 * (M * φ.length))) ⊆
      (Finset.univ : Finset (Fin V.length)).biUnion fun u =>
        Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
          ¬ GoodMatchings (3 * vars.count V[u.val]) (deg6VarPerms N0 φ (List.ofFn w) u) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists,
      not_not] at hnot
    exact hw (deg6Graph_no_det hφ hφ_ne hno (List.ofFn w) hnot)
  have hper_u : ∀ u : Fin V.length,
      ((Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
          ¬ GoodMatchings (3 * vars.count V[u.val])
            (deg6VarPerms N0 φ (List.ofFn w) u)).card : ℝ) /
        (2 : ℝ) ^ (deg6SeedLen N0 φ) ≤ 8 / (9 * (M : ℝ) ^ 2) := by
    intro u
    set nu := 3 * vars.count V[u.val]
    have hnu_ge_3M : 3 * M ≤ nu := by
      have hcnt := count_ge_mul_of_mem_replicate (List.getElem_mem u.2)
      change M ≤ vars.count V[u.val] at hcnt
      omega
    have hnu_ge_N0 : N0 ≤ nu := by
      have := add_le_repMult N0 φ; omega
    have hnu_le9 : nu ≤ 9 * m' := hcnt_le V[u.val]
    have hslice_le : u.val * varStr + 5 * nu * t ≤ deg6SeedLen N0 φ := by
      have h1 : 5 * nu * t ≤ varStr := mul_deg6BitWidth_le_deg6VarStride hnu_le9
      have h2 : (u.val + 1) * varStr ≤ V.length * varStr := Nat.mul_le_mul_right varStr u.2
      rw [Nat.add_mul, one_mul] at h2
      change u.val * varStr + 5 * nu * t ≤ V.length * varStr
      omega
    let indBad (bs : List Bool) : ℝ :=
      if ¬ GoodMatchings nu (fun c : Fin 5 => decodedPerm nu t (bs.drop (c.val * (nu * t))))
      then 1 else 0
    have hcard_eq : ((Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
          ¬ GoodMatchings nu (deg6VarPerms N0 φ (List.ofFn w) u)).card : ℝ) =
        ∑ w : Fin (deg6SeedLen N0 φ) → Bool,
          indBad (((List.ofFn w).drop (u.val * varStr)).take (5 * nu * t)) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hperm_eq : deg6VarPerms N0 φ (List.ofFn w) u =
          fun c : Fin 5 => decodedPerm nu t
            ((((List.ofFn w).drop (u.val * varStr)).take (5 * nu * t)).drop (c.val * (nu * t)))
              := by
        funext c
        dsimp only [deg6VarPerms]
        rw [decodedPerm_eq, decodedPerm_eq]
        congr 1; funext i; apply Fin.ext
        have hdrop_take : (((((List.ofFn w).drop (u.val * varStr)).take (5 * nu * t)).drop
              (c.val * (nu * t))).drop (i.val * t)).take t =
            (((List.ofFn w).drop (u.val * varStr + c.val * (nu * t))).drop (i.val * t)).take t := by
          rw [List.drop_drop, List.drop_take, List.take_take, List.drop_drop]
          have hc_le : c.val * (nu * t) + i.val * t + t ≤ 5 * nu * t := by
            have h1 : (i.val + 1) * t ≤ nu * t := Nat.mul_le_mul_right t i.2
            have h2 : (c.val + 1) * (nu * t) ≤ 5 * (nu * t) := Nat.mul_le_mul_right _ c.2
            rw [Nat.add_mul, one_mul] at h1 h2
            nlinarith
          have hmin : min t (5 * nu * t - (c.val * (nu * t) + i.val * t)) = t :=
            Nat.min_eq_left (by omega)
          rw [hmin, List.drop_drop, add_assoc]
        change msbVal _ % (nu - i.val) = msbVal _ % (nu - i.val)
        congr 2; exact hdrop_take.symm
      simp only [indBad, hperm_eq, Nat.cast_one]
    rw [hcard_eq, sum_bits_slice_div_two_pow hslice_le indBad]
    have ht_cond : 2 * (5 * nu) * nu ≤ 2 ^ t := by
      have h1 : 9 * m' < 2 ^ (9 * m') := Nat.lt_two_pow_self
      have h2 : nu ≤ 2 ^ (9 * m') := le_trans hnu_le9 (le_of_lt h1)
      calc 2 * (5 * nu) * nu = 10 * (nu * nu) := by ring
        _ ≤ 16 * (2 ^ (9 * m') * 2 ^ (9 * m')) := by nlinarith
        _ = 2 ^ (2 * (9 * m') + 4) := by rw [pow_add, two_mul, pow_add]; norm_num; ring
    let Fbad (π : Fin 5 → Equiv.Perm (Fin nu)) : ℝ := if ¬ GoodMatchings nu π then 1 else 0
    have hFnn : ∀ π, 0 ≤ Fbad π := fun π => by dsimp only [Fbad]; split_ifs <;> norm_num
    have hseed := seeded_uniform_perms_expectation_le (k := 5) (n := nu) (t := t) ht_cond Fbad hFnn
    have hrew_sum : (∑ w : Fin (5 * nu * t) → Bool, indBad (List.ofFn w)) =
        ∑ w : Fin (5 * nu * t) → Bool,
          Fbad (fun c => lehmerEquiv nu (fun i : Fin nu =>
            ⟨msbVal (((List.ofFn w).drop ((c.val * nu + i.val) * t)).take t) % (nu - i.val),
              Nat.mod_lt _ (by omega)⟩)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [indBad, Fbad]
      congr 1; congr 1; congr 1
      funext c
      rw [decodedPerm_eq]
      congr 1; funext i; apply Fin.ext
      congr 1; congr 1
      rw [List.drop_drop]
      have : c.val * (nu * t) + i.val * t = (c.val * nu + i.val) * t := by ring
      rw [this]
    have hsum_Fbad : (∑ π : Fin 5 → Equiv.Perm (Fin nu), Fbad π) =
        ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin nu) =>
          ¬ GoodMatchings nu π).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp only [Fbad, Nat.cast_one]
    rw [hrew_sum]
    refine hseed.trans ?_
    rw [hsum_Fbad]
    have hexp := hN0_exp nu hnu_ge_N0
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM_ge1
    have h3Mle : 3 * (M : ℝ) ≤ (nu : ℝ) := by exact_mod_cast hnu_ge_3M
    calc 2 * (((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin nu) =>
            ¬ GoodMatchings nu π).card : ℝ) / (nu.factorial : ℝ) ^ 5)
        ≤ 2 * (4 / (nu : ℝ) ^ 2) := by gcongr
      _ ≤ 2 * (4 / (3 * (M : ℝ)) ^ 2) := by gcongr
      _ = 8 / (9 * (M : ℝ) ^ 2) := by ring
  have hV_le : V.length ≤ 3 * φ.length := by
    have h1 : V.length ≤ (φ.distinctVars).length := by
      have hsub : V.toFinset ⊆ φ.distinctVars.toFinset := by
        intro v hv
        rw [List.mem_toFinset, CNF.mem_distinctVars, ← flatten_map_fst_eq_vars] at hv ⊢
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
        obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
        obtain ⟨c₀, hc₀, hrep⟩ := List.mem_flatMap.mp hc
        rw [List.mem_replicate] at hrep
        exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c₀, hc₀, hrep.2 ▸ hlc⟩, rfl⟩
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup (CNF.nodup_distinctVars ψ),
        List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)] at hc
    have h2 : φ.distinctVars.length ≤ φ.vars.length := by
      rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ), CNF.distinctVars_toFinset]
      exact List.toFinset_card_le φ.vars
    have h3 : φ.vars.length = 3 * φ.length := by
      rw [← flatten_map_fst_eq_vars, List.length_map, flatten_length_of_e3 hφ]
    omega
  calc ((Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
          ¬ GraphIndepCardBound (deg6Graph N0 φ (List.ofFn w))
            (1976 * (M * φ.length))).card : ℝ) / (2 : ℝ) ^ (deg6SeedLen N0 φ)
      ≤ ((∑ u : Fin V.length, (Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
          ¬ GoodMatchings (3 * vars.count V[u.val])
            (deg6VarPerms N0 φ (List.ofFn w) u)).card : ℕ) : ℝ) /
        (2 : ℝ) ^ (deg6SeedLen N0 φ) := by
        gcongr
        exact_mod_cast (Finset.card_le_card hcov_bad).trans Finset.card_biUnion_le
    _ = ∑ u : Fin V.length,
          ((Finset.univ.filter fun w : Fin (deg6SeedLen N0 φ) → Bool =>
            ¬ GoodMatchings (3 * vars.count V[u.val])
              (deg6VarPerms N0 φ (List.ofFn w) u)).card : ℝ) /
          (2 : ℝ) ^ (deg6SeedLen N0 φ) := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _ : Fin V.length, (8 / (9 * (M : ℝ) ^ 2)) := Finset.sum_le_sum fun u _ => hper_u u
    _ = (V.length : ℝ) * (8 / (9 * (M : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (3 * (φ.length : ℝ)) * (8 / (9 * (M : ℝ) ^ 2)) := by
        gcongr; exact_mod_cast hV_le
    _ ≤ 1 / 20 := by
        have hM_ge : 10 * (φ.length : ℝ) + 1 ≤ (M : ℝ) := by
          have : 10 * φ.length + 1 ≤ M := by have := add_le_repMult N0 φ; omega
          exact_mod_cast this
        have hφ_ge1 : (1 : ℝ) ≤ φ.length := by exact_mod_cast hφ_ne
        have hM_pos : (0 : ℝ) < M := by linarith
        have hsq : (10 * (φ.length : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
        rw [show (3 * (φ.length : ℝ)) * (8 / (9 * (M : ℝ) ^ 2)) =
            (8 * (φ.length : ℝ)) / (3 * (M : ℝ) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

end Papers.arxiv_1001_4987
