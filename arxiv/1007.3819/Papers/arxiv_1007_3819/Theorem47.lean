module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hou Ping, Broes De Cat, Marc Denecker,
   "FO(FD): Extending classical logic with rule-based fixpoint definitions", arXiv:1007.3819,
   https://arxiv.org/abs/1007.3819, DOI: https://doi.org/10.1017/S1471068410000293. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_3819.LexicographicDL
public import Papers.arxiv_1007_3819.SingleLevelDL
public import Papers.arxiv_1007_3819.Grounding

/-!
# Completeness of Lexicographic PC(DL) Reduction and Theorem 4.7

This module proves completeness of the arbitrary-depth lexicographic `PC(DL)` reduction
(`lexDLReduction_equiv`) via `lexPos_complete_aux`, combining it with soundness (`lexPos_sound_aux`)
and duality (`lexNeg_iff_dual_lexPos`) from `LexicographicDL`.

It then lifts the single-definition equivalence to full multi-sentence, multi-definition `PC(FD)`
theories (`pcfdToDL`) and function-free `FO(FD)` theories over finite domains (`fofdToDL`), proving
**Theorem 4.7** (`main.tex:439-441`): exact model transformation (`theorem_4_7_model_of_dl`), exact
model correspondence (`theorem_4_7_fofd_to_dl_models_iff`), and finite equisatisfiability
(`theorem_4_7_fofd_to_dl_satisfiable_iff`), together with the single-level corollary
(`theorem_4_7_singleLevel_of_altDepthLeTwo`) when every grounded DefNF definition has alternating
nesting depth at most 2.

## Main definitions

- `TheoryAtom`, `TheoryDLVar`, `embedTseitinAtom`, `pcfdToDL`, `fofdToDL`, `modelOfDL`: full
  arbitrary-depth reduction from `PC(FD)` and function-free `FO(FD)` theories to `PC(DL)`.
- `SingleTheoryDLVar`, `pcfdToSingleLevelDL`, `fofdToSingleLevelDL`: single-level `PC(DL)` theory
  reduction for alternating depth `≤ 2`.

## Main results

- `lexDLReduction_equiv`: exact model equivalence of `lexDLReduction` for arbitrary-depth
  well-formed `DefNFFD`s.
- `pcfdToDL_models_iff`, `pcfdToDL_satisfiable_iff`: model correspondence and equisatisfiability
  for arbitrary well-formed `PC(FD)` theories.
- `theorem_4_7_model_of_dl`, `theorem_4_7_fofd_to_dl_models_iff`,
  `theorem_4_7_fofd_to_dl_satisfiable_iff`: **Theorem 4.7** (`main.tex:439-441`).
- `theorem_4_7_singleLevel_of_altDepthLeTwo`: single-level Theorem 4.7 corollary at alternating
  depth `≤ 2`.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder

/-! ### Completeness of Positive Lexicographic Constraints -/

private theorem lexPos_complete_aux {α : Type*} (S : Set α) (D : DefNFFD α) :
    ∀ (d : ℕ) (t : ℕ → ℤ) (J : α → Prop) (l₀ : ℕ → α → ℤ),
      D.WellFormed →
      D.toPropFD.definedAtoms ⊆ S →
      (∀ a ∈ S, ¬ D.toPropFD.OccursWithPol false a) →
      (∀ b ∈ D.toPropFD.openAtoms, b ∈ S → ∀ j, d ≤ j → l₀ j b = 0) →
      (∀ b ∈ D.toPropFD.openAtoms, b ∈ S → J b →
        lexLeList (lexVec l₀ d b) ((List.range d).map t)) →
      ∃ l : ℕ → α → ℤ,
        (∀ x ∉ D.toPropFD.definedAtoms, ∀ j, l j x = l₀ j x) ∧
        (∀ a : D.toPropFD.definedAtoms, a ∈ D.toPropFD.val J →
          lexVec l d a.1 = (List.range d).map t) ∧
        lexPosTreeSat S l (PropFD.overrideVal J (D.toPropFD.val J))
          { a | ∃ ha : a ∈ D.toPropFD.definedAtoms, (⟨a, ha⟩ : D.toPropFD.definedAtoms) ∈
            D.toPropFD.val J } d D := by
  classical
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    intro d t J l₀ hWF hSub hNoNeg hZero hOpen
    have hWFp := DefNFFD.wellFormed_toPropFD hWF
    have hWFD := (PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWFp)
    have hSubD : ∀ sub ∈ ds, sub.toPropFD.definedAtoms ⊆ S := by
      intro sub hsub x hx
      exact hSub (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
        (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hx⟩))
    have hNoNegD : ∀ sub ∈ ds, ∀ a ∈ S, ¬ sub.toPropFD.OccursWithPol false a := by
      intro sub hsub a ha hocc
      exact hNoNeg a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
        (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hocc⟩))
    have hSubOpen : ∀ {sub : DefNFFD α}, sub ∈ ds → ∀ {b : α}, b ∈ sub.toPropFD.openAtoms →
        b ∈ (DefNFFD.mk k rs ds).toPropFD.openAtoms ∨
          b ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms := by
      intro sub hsub b hb
      have h1 := hWFD.2.2.2.2 sub.toPropFD (List.mem_map.mpr ⟨sub, hsub, rfl⟩) hb
      rw [Set.mem_union] at h1
      simpa only [DefNFFD.toPropFD_mk] using h1
    have hSubDisj : ∀ {sub₁ sub₂ : DefNFFD α}, sub₁ ∈ ds → sub₂ ∈ ds →
        ∀ {x : α}, x ∈ sub₁.toPropFD.definedAtoms → x ∈ sub₂.toPropFD.definedAtoms →
        sub₁ = sub₂ := by
      intro sub₁ sub₂ h1 h2 x hx1 hx2
      by_contra hne
      have hPw := hWFD.2.2.2.1
      rw [List.pairwise_map] at hPw
      have hdisj : Disjoint sub₁.toPropFD.definedAtoms sub₂.toPropFD.definedAtoms := by
        have haux : ∀ (l : List (DefNFFD α)),
            l.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.toPropFD.definedAtoms d₂.toPropFD.definedAtoms) →
            sub₁ ∈ l → sub₂ ∈ l →
              Disjoint sub₁.toPropFD.definedAtoms sub₂.toPropFD.definedAtoms := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons a t iht =>
            intro hp ha1 ha2
            rw [List.pairwise_cons] at hp
            rcases List.mem_cons.mp ha1 with rfl | h1' <;>
            rcases List.mem_cons.mp ha2 with rfl | h2'
            · exact False.elim (hne rfl)
            · exact hp.1 sub₂ h2'
            · exact (hp.1 sub₁ h1').symm
            · exact iht hp.2 h1' h2'
        exact haux ds hPw h1 h2
      exact Set.disjoint_left.mp hdisj hx1 hx2
    have hSubDisjLoc : ∀ {sub : DefNFFD α}, sub ∈ ds → ∀ {x : α},
        x ∈ sub.toPropFD.definedAtoms → x ∉ (DefNFFD.mk k rs ds).toPropFD.localAtoms := by
      intro sub hsub x hx hloc
      exact Set.disjoint_left.mp
        (hWFD.2.2.1 sub.toPropFD (List.mem_map.mpr ⟨sub, hsub, rfl⟩))
        (DefNFFD.toPropFD_mk .. ▸ hloc) hx
    have hLitOpen : ∀ {r : DefNFRule α}, r ∈ rs → ∀ {lit : Lit α}, lit ∈ r.lits →
        lit.atom ∉ (DefNFFD.mk k rs ds).toPropFD.definedAtoms →
        lit.atom ∈ (DefNFFD.mk k rs ds).toPropFD.openAtoms := by
      intro r hr lit hlit hnd
      exact (lit_atom_mem_def_or_open (D := .mk k rs ds)
        (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit).resolve_left hnd
    let V := (DefNFFD.mk k rs ds).toPropFD.val J
    let Vloc := PropFD.restrictSet
      (PropFD.localAtoms_subset_definedAtoms (DefNFFD.mk k rs ds).toPropFD) V
    let Jext := PropFD.overrideVal J V
    cases k with
    | gfp =>
      let J' := PropFD.overrideVal J Vloc
      let l_loc : ℕ → α → ℤ := fun j x ↦
        if x ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms then (if j < d then t j else 0)
        else l₀ j x
      have hSubEx : ∀ sub ∈ ds,
          ∃ l_s : ℕ → α → ℤ,
            (∀ x ∉ sub.toPropFD.definedAtoms, ∀ j, l_s j x = l_loc j x) ∧
            (∀ c : sub.toPropFD.definedAtoms, c ∈ sub.toPropFD.val J' →
              lexVec l_s d c.1 = (List.range d).map t) ∧
            lexPosTreeSat S l_s (PropFD.overrideVal J' (sub.toPropFD.val J'))
              { c | ∃ hc : c ∈ sub.toPropFD.definedAtoms,
                (⟨c, hc⟩ : sub.toPropFD.definedAtoms) ∈ sub.toPropFD.val J' } d sub := by
        intro sub hsub
        refine ih sub hsub d t J' l_loc (DefNFFD.wellFormed_subdef hWF hsub) (hSubD sub hsub)
          (hNoNegD sub hsub) ?_ ?_
        · intro b hb hbS j hj
          dsimp only [l_loc]
          by_cases hbL : b ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
          · simp [hbL, Nat.not_lt.mpr hj]
          · rcases hSubOpen hsub hb with hbO | hbL'
            · simp [hbL, hZero b hbO hbS j hj]
            · exact False.elim (hbL hbL')
        · intro b hb hbS hJb
          by_cases hbL : b ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
          · have hvec : lexVec l_loc d b = (List.range d).map t := by
              simp only [lexVec_eq, l_loc, hbL, ↓reduceIte]
              exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
            rw [hvec]; exact lexLeList_refl _
          · rcases hSubOpen hsub hb with hbO | hbL'
            · dsimp only [J'] at hJb
              rw [PropFD.overrideVal_of_not_mem _ _ hbL] at hJb
              have hvec : lexVec l_loc d b = lexVec l₀ d b := by
                simp only [lexVec_eq, l_loc, hbL, ↓reduceIte]
              rw [hvec]; exact hOpen b hbO hbS hJb
            · exact False.elim (hbL hbL')
      let l_sub (sub : DefNFFD α) : ℕ → α → ℤ :=
        if hsub : sub ∈ ds then Classical.choose (hSubEx sub hsub) else l_loc
      have hSubSpec : ∀ {sub : DefNFFD α} (hsub : sub ∈ ds),
          (∀ x ∉ sub.toPropFD.definedAtoms, ∀ j, l_sub sub j x = l_loc j x) ∧
          (∀ c : sub.toPropFD.definedAtoms, c ∈ sub.toPropFD.val J' →
            lexVec (l_sub sub) d c.1 = (List.range d).map t) ∧
          lexPosTreeSat S (l_sub sub) (PropFD.overrideVal J' (sub.toPropFD.val J'))
            { c | ∃ hc : c ∈ sub.toPropFD.definedAtoms,
              (⟨c, hc⟩ : sub.toPropFD.definedAtoms) ∈ sub.toPropFD.val J' } d sub := by
        intro sub hsub
        simpa only [l_sub, dite_eq_left, hsub, ↓reduceDIte] using
          Classical.choose_spec (hSubEx sub hsub)
      let l : ℕ → α → ℤ := fun j x ↦
        if hx : ∃ sub ∈ ds, x ∈ sub.toPropFD.definedAtoms then
          l_sub (Classical.choose hx) j x
        else l_loc j x
      have hl_of_sub : ∀ {sub : DefNFFD α}, sub ∈ ds → ∀ {x : α},
          x ∈ sub.toPropFD.definedAtoms → ∀ j, l j x = l_sub sub j x := by
        intro sub hsub x hx j
        have hex : ∃ sub' ∈ ds, x ∈ sub'.toPropFD.definedAtoms := ⟨sub, hsub, hx⟩
        have heq : Classical.choose hex = sub :=
          hSubDisj (Classical.choose_spec hex).1 hsub (Classical.choose_spec hex).2 hx
        simp only [l, hex, ↓reduceDIte, heq]
      have hl_of_not_sub : ∀ {x : α}, (∀ sub ∈ ds, x ∉ sub.toPropFD.definedAtoms) →
          ∀ j, l j x = l_loc j x := by
        intro x hns j
        have hnex : ¬ ∃ sub ∈ ds, x ∈ sub.toPropFD.definedAtoms := by
          rintro ⟨sub, hsub, hx⟩; exact hns sub hsub hx
        simp only [l, hnex, ↓reduceDIte]
      have hSubValIff : ∀ {sub : DefNFFD α} (hsub : sub ∈ ds) (c : sub.toPropFD.definedAtoms)
          (hcAll : c.1 ∈ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms),
          c ∈ sub.toPropFD.val J' ↔
            (⟨c.1, hcAll⟩ : (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms) ∈ V := by
        intro sub hsub c hcAll
        have hfix := (PropFD.op_val _ hWFp J).symm
        conv_rhs => dsimp only [V]; rw [hfix]
        rw [PropFD.op_apply, DefNFFD.opFun_subdef hWF J V hsub c hcAll]
      refine ⟨l, ?_, ?_, ?_⟩
      · intro x hxNotDef j
        have hns : ∀ sub ∈ ds, x ∉ sub.toPropFD.definedAtoms := fun sub hsub hx ↦
          hxNotDef (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
            (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hx⟩))
        have hnl : x ∉ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms :=
          fun h ↦ hxNotDef (PropFD.localAtoms_subset_definedAtoms _ h)
        rw [hl_of_not_sub hns j]
        simp [l_loc, hnl]
      · intro a haV
        by_cases haL : a.1 ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
        · have hns : ∀ sub ∈ ds, a.1 ∉ sub.toPropFD.definedAtoms :=
            fun sub hsub h ↦ hSubDisjLoc hsub h haL
          simp only [lexVec_eq, hl_of_not_sub hns, l_loc, haL, ↓reduceIte]
          exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
        · have haD' : a.1 ∈ (PropFD.mk .gfp (rs.map DefNFRule.toPropRule)
              (ds.map DefNFFD.toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ a.2
          rcases (PropFD.mem_definedAtoms_mk ..).mp haD' with h1 | ⟨_, hdMem, had⟩
          · exact False.elim (haL (by
              rw [congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..), PropFD.mem_localAtoms_mk]
              exact h1))
          · rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            have hvecEq : lexVec l d a.1 = lexVec (l_sub sub) d a.1 := by
              simp only [lexVec_eq, hl_of_sub hsub had]
            rw [hvecEq]
            exact (hSubSpec hsub).2.1 ⟨a.1, had⟩ ((hSubValIff hsub ⟨a.1, had⟩ a.2).mpr haV)
      · rw [lexPosTreeSat_mk_gfp]
        refine ⟨?_, ?_⟩
        · intro r hr hact
          rcases hact with ⟨hrDef, hrV⟩
          have hrL : r.head ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
            exact ⟨r.toPropRule, List.mem_map.mpr ⟨r, hr, rfl⟩, DefNFRule.toPropRule_head r⟩
          have hVecHead : lexVec l d r.head = (List.range d).map t := by
            have hns : ∀ sub ∈ ds, r.head ∉ sub.toPropFD.definedAtoms :=
              fun sub hsub h ↦ hSubDisjLoc hsub h hrL
            simp only [lexVec_eq, hl_of_not_sub hns, l_loc, hrL, ↓reduceIte]
            exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
          have hModelsExt : (DefNFFD.mk .gfp rs ds).toPropFD.Models Jext :=
            PropFD.models_override_val _ hWFp J
          have hRuleEval : r.eval Jext := by
            have hcomp := (DefNFFD.completion_iff_rules (.mk .gfp rs ds) Jext).mp
              (PropFD.models_imp_completion _ hWFp (DefNFFD.wellFormed_uniqueHeads hWF)
                hModelsExt) r
              (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
            exact hcomp.mp (by
              dsimp only [Jext]; rw [PropFD.overrideVal_of_mem _ _ hrDef]; exact hrV)
          have hLitLe : ∀ {lit : Lit α}, lit ∈ r.lits → lit.atom ∈ S → Jext lit.atom →
              lexLeList (lexVec l d lit.atom) (lexVec l d r.head) := by
            intro lit hlit hS hJlit
            rw [hVecHead]
            by_cases hlDef : lit.atom ∈ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms
            · dsimp only [Jext] at hJlit
              rw [PropFD.overrideVal_of_mem _ _ hlDef] at hJlit
              by_cases hlL : lit.atom ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
              · have hns : ∀ sub ∈ ds, lit.atom ∉ sub.toPropFD.definedAtoms :=
                  fun sub hsub h ↦ hSubDisjLoc hsub h hlL
                have hv : lexVec l d lit.atom = (List.range d).map t := by
                  simp only [lexVec_eq, hl_of_not_sub hns, l_loc, hlL, ↓reduceIte]
                  exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
                rw [hv]; exact lexLeList_refl _
              · have hlD' : lit.atom ∈ (PropFD.mk .gfp (rs.map DefNFRule.toPropRule)
                    (ds.map DefNFFD.toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ hlDef
                rcases (PropFD.mem_definedAtoms_mk ..).mp hlD' with h1 | ⟨_, hdMem, hld⟩
                · exact False.elim (hlL (by
                    rw [congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..),
                      PropFD.mem_localAtoms_mk]
                    exact h1))
                · rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
                  have hv : lexVec l d lit.atom = (List.range d).map t := by
                    have hv1 : lexVec l d lit.atom = lexVec (l_sub sub) d lit.atom := by
                      simp only [lexVec_eq, hl_of_sub hsub hld]
                    rw [hv1]
                    exact (hSubSpec hsub).2.1 ⟨lit.atom, hld⟩
                      ((hSubValIff hsub ⟨lit.atom, hld⟩ hlDef).mpr hJlit)
                  rw [hv]; exact lexLeList_refl _
            · dsimp only [Jext] at hJlit
              rw [PropFD.overrideVal_of_not_mem _ _ hlDef] at hJlit
              have hns : ∀ sub ∈ ds, lit.atom ∉ sub.toPropFD.definedAtoms := fun sub hsub h ↦
                hlDef (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                  (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, h⟩))
              have hlL : lit.atom ∉ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms :=
                fun h ↦ hlDef (PropFD.localAtoms_subset_definedAtoms _ h)
              have hv : lexVec l d lit.atom = lexVec l₀ d lit.atom := by
                simp only [lexVec_eq, hl_of_not_sub hns, l_loc, hlL, ↓reduceIte]
              rw [hv]
              exact hOpen lit.atom (hLitOpen hr hlit hlDef) hS hJlit
          cases hk' : r.kind with
          | conj =>
            rw [lexPosRuleSat_of_kind_conj _ _ _ _ _ hk']
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [DefNFRule.eval_of_kind_conj _ hk'] at hRuleEval
            intro lit hlit hS
            have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg (S := S)
              (D := .mk .gfp rs ds) hNoNeg
              (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hS
            exact hLitLe hlit hS ((Lit.eval_of_isPos_true hpos).mp (hRuleEval lit hlit))
          | disj =>
            rw [lexPosRuleSat_of_kind_disj _ _ _ _ _ hk']
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [DefNFRule.eval_of_kind_disj _ hk'] at hRuleEval
            rcases hRuleEval with ⟨lit, hlit, hev⟩
            by_cases hS : lit.atom ∈ S
            · left
              have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg (S := S)
                (D := .mk .gfp rs ds) hNoNeg
                (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hS
              exact ⟨lit, hlit, hS, hev, hLitLe hlit hS ((Lit.eval_of_isPos_true hpos).mp hev)⟩
            · exact Or.inr ⟨lit, hlit, hS, hev⟩
        · intro sub hsub
          refine lexPosTreeSat_congr ?_ ?_ ?_ (hSubSpec hsub).2.2
          · intro x hx j
            rcases hx with hxDef | hxOpen
            · exact (hl_of_sub hsub hxDef j).symm
            · have hns : ∀ sub' ∈ ds, x ∉ sub'.toPropFD.definedAtoms := by
                intro sub' hsub' hx'
                rcases hSubOpen hsub hxOpen with hO | hL
                · exact ((PropFD.mem_openAtoms_iff ..).mp hO).2
                    (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                      (Or.inr ⟨sub'.toPropFD, List.mem_map.mpr ⟨sub', hsub', rfl⟩, hx'⟩))
                · exact hSubDisjLoc hsub' hx' hL
              rw [(hSubSpec hsub).1 x (hns sub hsub) j, hl_of_not_sub hns j]
          · intro x hx
            rcases hx with hxDef | hxOpen
            · have hxAll : x ∈ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms :=
                DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                  (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hxDef⟩)
              rw [PropFD.overrideVal_of_mem _ _ hxDef, PropFD.overrideVal_of_mem _ _ hxAll]
              exact hSubValIff hsub ⟨x, hxDef⟩ hxAll
            · have hxNotSub : x ∉ sub.toPropFD.definedAtoms :=
                ((PropFD.mem_openAtoms_iff ..).mp hxOpen).2
              rw [PropFD.overrideVal_of_not_mem _ _ hxNotSub]
              rcases hSubOpen hsub hxOpen with hO | hL
              · have hxNotAll : x ∉ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms :=
                  ((PropFD.mem_openAtoms_iff ..).mp hO).2
                have hxNotLoc : x ∉ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms :=
                  fun h ↦ hxNotAll (PropFD.localAtoms_subset_definedAtoms _ h)
                dsimp only [J']
                rw [PropFD.overrideVal_of_not_mem _ _ hxNotLoc,
                  PropFD.overrideVal_of_not_mem _ _ hxNotAll]
              · have hxAll := PropFD.localAtoms_subset_definedAtoms _ hL
                dsimp only [J', Vloc]
                rw [PropFD.overrideVal_of_mem _ _ hL, PropFD.mem_restrictSet,
                  PropFD.overrideVal_of_mem _ _ hxAll]
          · intro x hxDef hact
            rcases hact with ⟨hxAll, hxV⟩
            exact ⟨hxDef, (hSubValIff hsub ⟨x, hxDef⟩ hxAll).mpr hxV⟩
    | lfp =>
      have hIterLeVal : ∀ m, ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)^[m] ⊥ ≤ V := by
        intro m
        induction m with
        | zero => exact bot_le
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          calc ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)
                (((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)^[m] ⊥)
              ≤ ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J) V :=
                ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J).monotone ihm
            _ = V := PropFD.op_val _ hWFp J
      let rank (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) : ℕ :=
        if ha : a ∈ V then
          Nat.find (DefNFFD.exists_iterate_bot_rank (.mk .lfp rs ds) hWF J
            (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]) ha)
        else 0
      have hRankSpec : ∀ (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms), a ∈ V →
          a ∈ ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)^[rank a + 1] ⊥ := by
        intro a ha
        simpa only [rank, ha, ↓reduceDIte] using
          Nat.find_spec (DefNFFD.exists_iterate_bot_rank (.mk .lfp rs ds) hWF J
            (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]) ha)
      have hRankLe : ∀ (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) (m : ℕ),
          a ∈ ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)^[m + 1] ⊥ → rank a ≤ m := by
        intro a m hm
        have haV : a ∈ V := hIterLeVal (m + 1) hm
        simpa only [rank, haV, ↓reduceDIte] using
          Nat.find_min' (DefNFFD.exists_iterate_bot_rank (.mk .lfp rs ds) hWF J
            (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]) haV) hm
      have hRankLt : ∀ (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) (m : ℕ),
          a ∈ ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)^[m] ⊥ → rank a < m := by
        intro a m hm
        cases m with
        | zero => exact False.elim hm
        | succ m => exact Nat.lt_succ_of_le (hRankLe a m hm)
      let Xm (m : ℕ) := ((DefNFFD.mk .lfp rs ds).toPropFD.op hWFp J)^[m] ⊥
      let Jm (m : ℕ) := PropFD.overrideVal J
        (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) (Xm m))
      let tm (m : ℕ) (j : ℕ) : ℤ := if j < d then t j else if j = d then 2 * (m : ℤ) + 1 else 0
      let l_base (j : ℕ) (x : α) : ℤ :=
        if hxL : x ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms then
          if j < d then t j
          else if j = d then
            2 * (rank ⟨x, PropFD.localAtoms_subset_definedAtoms _ hxL⟩ : ℤ) + 2
          else 0
        else l₀ j x
      have hSubEx : ∀ (sub : DefNFFD α), sub ∈ ds → ∀ (m : ℕ),
          ∃ l_s : ℕ → α → ℤ,
            (∀ x ∉ sub.toPropFD.definedAtoms, ∀ j, l_s j x = l_base j x) ∧
            (∀ c : sub.toPropFD.definedAtoms, c ∈ sub.toPropFD.val (Jm m) →
              lexVec l_s (d + 1) c.1 = (List.range (d + 1)).map (tm m)) ∧
            lexPosTreeSat S l_s (PropFD.overrideVal (Jm m) (sub.toPropFD.val (Jm m)))
              { c | ∃ hc : c ∈ sub.toPropFD.definedAtoms,
                (⟨c, hc⟩ : sub.toPropFD.definedAtoms) ∈ sub.toPropFD.val (Jm m) }
              (d + 1) sub := by
        intro sub hsub m
        refine ih sub hsub (d + 1) (tm m) (Jm m) l_base (DefNFFD.wellFormed_subdef hWF hsub)
          (hSubD sub hsub) (hNoNegD sub hsub) ?_ ?_
        · intro b hb hbS j hj
          dsimp only [l_base]
          by_cases hbL : b ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
          · have h1 : ¬ (j < d) := by omega
            have h2 : j ≠ d := by omega
            simp [hbL, h1, h2]
          · rcases hSubOpen hsub hb with hbO | hbL'
            · simp [hbL, hZero b hbO hbS j (by omega)]
            · exact False.elim (hbL hbL')
        · intro b hb hbS hJmb
          rw [lexVec_succ]
          have htmVec : (List.range (d + 1)).map (tm m) =
              (List.range d).map t ++ [2 * (m : ℤ) + 1] := by
            rw [List.range_succ, List.map_append, List.map_singleton]
            congr 1
            · exact List.map_congr_left fun c hc ↦ by simp [tm, List.mem_range.mp hc]
            · simp [tm]
          rw [htmVec]
          by_cases hbL : b ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
          · dsimp only [Jm] at hJmb
            rw [PropFD.overrideVal_of_mem _ _ hbL, PropFD.mem_restrictSet] at hJmb
            have hlt : rank ⟨b, PropFD.localAtoms_subset_definedAtoms _ hbL⟩ < m :=
              hRankLt _ m hJmb
            have hpref : lexVec l_base d b = (List.range d).map t := by
              simp only [lexVec_eq, l_base, hbL, ↓reduceDIte]
              exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
            have hlast : l_base d b =
                2 * (rank ⟨b, PropFD.localAtoms_subset_definedAtoms _ hbL⟩ : ℤ) + 2 := by
              simp [l_base, hbL]
            rw [hpref, hlast]
            exact lexLeList_of_lt (lexLtList_append_right (by omega))
          · rcases hSubOpen hsub hb with hbO | hbL'
            · dsimp only [Jm] at hJmb
              rw [PropFD.overrideVal_of_not_mem _ _ hbL] at hJmb
              have hpref : lexVec l_base d b = lexVec l₀ d b := by
                simp only [lexVec_eq, l_base, hbL, ↓reduceDIte]
              have hlast : l_base d b = 0 := by
                simp only [l_base, hbL, ↓reduceDIte]
                exact hZero b hbO hbS d le_rfl
              rw [hpref, hlast]
              exact lexLeList_of_lt
                (lexLtList_of_le_and_lt (hOpen b hbO hbS hJmb) (by omega))
            · exact False.elim (hbL hbL')
      let l_sub (sub : DefNFFD α) (m : ℕ) : ℕ → α → ℤ :=
        if hsub : sub ∈ ds then Classical.choose (hSubEx sub hsub m) else l_base
      have hSubSpec : ∀ {sub : DefNFFD α} (hsub : sub ∈ ds) (m : ℕ),
          (∀ x ∉ sub.toPropFD.definedAtoms, ∀ j, l_sub sub m j x = l_base j x) ∧
          (∀ c : sub.toPropFD.definedAtoms, c ∈ sub.toPropFD.val (Jm m) →
            lexVec (l_sub sub m) (d + 1) c.1 = (List.range (d + 1)).map (tm m)) ∧
          lexPosTreeSat S (l_sub sub m) (PropFD.overrideVal (Jm m) (sub.toPropFD.val (Jm m)))
            { c | ∃ hc : c ∈ sub.toPropFD.definedAtoms,
              (⟨c, hc⟩ : sub.toPropFD.definedAtoms) ∈ sub.toPropFD.val (Jm m) }
            (d + 1) sub := by
        intro sub hsub m
        simpa only [l_sub, hsub, ↓reduceDIte] using Classical.choose_spec (hSubEx sub hsub m)
      let rankAtom (x : α) : ℕ :=
        if hx : x ∈ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms then rank ⟨x, hx⟩ else 0
      let l : ℕ → α → ℤ := fun j x ↦
        if hx : ∃ sub ∈ ds, x ∈ sub.toPropFD.definedAtoms then
          l_sub (Classical.choose hx) (rankAtom x) j x
        else l_base j x
      have hl_of_sub : ∀ {sub : DefNFFD α}, sub ∈ ds → ∀ {x : α},
          x ∈ sub.toPropFD.definedAtoms → ∀ j, l j x = l_sub sub (rankAtom x) j x := by
        intro sub hsub x hx j
        have hex : ∃ sub' ∈ ds, x ∈ sub'.toPropFD.definedAtoms := ⟨sub, hsub, hx⟩
        have heq : Classical.choose hex = sub :=
          hSubDisj (Classical.choose_spec hex).1 hsub (Classical.choose_spec hex).2 hx
        simp only [l, hex, ↓reduceDIte, heq]
      have hl_of_not_sub : ∀ {x : α}, (∀ sub ∈ ds, x ∉ sub.toPropFD.definedAtoms) →
          ∀ j, l j x = l_base j x := by
        intro x hns j
        have hnex : ¬ ∃ sub ∈ ds, x ∈ sub.toPropFD.definedAtoms := by
          rintro ⟨sub, hsub, hx⟩; exact hns sub hsub hx
        simp only [l, hnex, ↓reduceDIte]
      have hSubStepIff : ∀ {sub : DefNFFD α} (hsub : sub ∈ ds) (m : ℕ)
          (c : sub.toPropFD.definedAtoms)
          (hcAll : c.1 ∈ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms),
          c ∈ sub.toPropFD.val (Jm m) ↔
            (⟨c.1, hcAll⟩ : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) ∈ Xm (m + 1) := by
        intro sub hsub m c hcAll
        dsimp only [Xm]
        rw [Function.iterate_succ_apply', PropFD.op_apply,
          DefNFFD.opFun_subdef hWF J (Xm m) hsub c hcAll]
      have hSubVec : ∀ {sub : DefNFFD α} (hsub : sub ∈ ds)
          (c : sub.toPropFD.definedAtoms)
          (hcAll : c.1 ∈ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms),
          (⟨c.1, hcAll⟩ : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) ∈ V →
          lexVec l (d + 1) c.1 = (List.range d).map t ++ [2 * (rank ⟨c.1, hcAll⟩ : ℤ) + 1] := by
        intro sub hsub c hcAll hcV
        have hcm : c ∈ sub.toPropFD.val (Jm (rank ⟨c.1, hcAll⟩)) :=
          (hSubStepIff hsub (rank ⟨c.1, hcAll⟩) c hcAll).mpr (hRankSpec ⟨c.1, hcAll⟩ hcV)
        have h1 : lexVec l (d + 1) c.1 = lexVec (l_sub sub (rank ⟨c.1, hcAll⟩)) (d + 1) c.1 := by
          simp only [lexVec_eq, hl_of_sub hsub c.2, rankAtom, hcAll, ↓reduceDIte]
        rw [h1, (hSubSpec hsub (rank ⟨c.1, hcAll⟩)).2.1 c hcm, List.range_succ, List.map_append,
          List.map_singleton]
        congr 1
        · exact List.map_congr_left fun j hj ↦ by simp [tm, List.mem_range.mp hj]
        · simp [tm]
      refine ⟨l, ?_, ?_, ?_⟩
      · intro x hxNotDef j
        have hns : ∀ sub ∈ ds, x ∉ sub.toPropFD.definedAtoms := fun sub hsub hx ↦
          hxNotDef (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
            (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hx⟩))
        have hnl : x ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
          fun h ↦ hxNotDef (PropFD.localAtoms_subset_definedAtoms _ h)
        rw [hl_of_not_sub hns j]
        simp [l_base, hnl]
      · intro a haV
        by_cases haL : a.1 ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
        · have hns : ∀ sub ∈ ds, a.1 ∉ sub.toPropFD.definedAtoms :=
            fun sub hsub h ↦ hSubDisjLoc hsub h haL
          simp only [lexVec_eq, hl_of_not_sub hns, l_base, haL, ↓reduceDIte]
          exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
        · have haD' : a.1 ∈ (PropFD.mk .lfp (rs.map DefNFRule.toPropRule)
              (ds.map DefNFFD.toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ a.2
          rcases (PropFD.mem_definedAtoms_mk ..).mp haD' with h1 | ⟨_, hdMem, had⟩
          · exact False.elim (haL (by
              rw [congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..), PropFD.mem_localAtoms_mk]
              exact h1))
          · rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            have h1 := hSubVec hsub ⟨a.1, had⟩ a.2 haV
            rw [lexVec_succ] at h1
            exact List.append_inj_left' h1 (by simp)
      · rw [lexPosTreeSat_mk_lfp]
        refine ⟨?_, ?_⟩
        · intro r hr hact
          rcases hact with ⟨hrDef, hrV⟩
          have hrL : r.head ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
            exact ⟨r.toPropRule, List.mem_map.mpr ⟨r, hr, rfl⟩, DefNFRule.toPropRule_head r⟩
          set m := rank ⟨r.head, hrDef⟩
          have hStepHead : (⟨r.head, hrDef⟩ :
              (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) ∈ Xm (m + 1) :=
            hRankSpec ⟨r.head, hrDef⟩ hrV
          have hRuleStep : r.eval (PropFD.overrideVal
              (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) J (Jm m))
              (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) (Xm m))) := by
            dsimp only [Xm] at hStepHead
            rw [Function.iterate_succ_apply', PropFD.op_apply,
              DefNFFD.opFun_local J (Xm m) ⟨r.head, hrDef⟩ hrL] at hStepHead
            exact (DefNFFD.evalRuleList_unique hWF _ hr).mp hStepHead
          have hVecHead : lexVec l (d + 1) r.head =
              (List.range d).map t ++ [2 * (m : ℤ) + 2] := by
            have hns : ∀ sub ∈ ds, r.head ∉ sub.toPropFD.definedAtoms :=
              fun sub hsub h ↦ hSubDisjLoc hsub h hrL
            rw [lexVec_succ]
            have hpref : lexVec l d r.head = (List.range d).map t := by
              simp only [lexVec_eq, hl_of_not_sub hns, l_base, hrL, ↓reduceDIte]
              exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
            have hlast : l d r.head = 2 * (m : ℤ) + 2 := by
              simp [hl_of_not_sub hns, l_base, hrL, m]
            rw [hpref, hlast]
          let JstepM := PropFD.overrideVal
            (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) J (Jm m))
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) (Xm m))
          have hLitStep : ∀ {lit : Lit α}, lit ∈ r.lits →
              (lit.atom ∉ S → (lit.eval JstepM ↔ lit.eval Jext)) ∧
              (lit.atom ∈ S → JstepM lit.atom →
                Jext lit.atom ∧
                  lexLtList (lexVec l (d + 1) lit.atom) (lexVec l (d + 1) r.head)) := by
            intro lit hlit
            constructor
            · intro hnS
              have hnd : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
                fun h ↦ hnS (hSub h)
              have hnl : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
                fun h ↦ hnd (PropFD.localAtoms_subset_definedAtoms _ h)
              have hnsub : ∀ d' ∈ ds.map DefNFFD.toPropFD, lit.atom ∉ d'.definedAtoms := by
                intro d' hd' hm
                exact hnd (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                  (Or.inr ⟨d', hd', hm⟩))
              refine Lit.eval_congr ?_
              dsimp only [JstepM, Jext]
              rw [PropFD.overrideVal_of_not_mem _ _ hnl,
                PropFD.applySubdefsVal_of_not_mem _ _ _ hnsub,
                PropFD.overrideVal_of_not_mem _ _ hnd]
            · intro hS hJs
              rw [hVecHead]
              by_cases hlL : lit.atom ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
              · have hlDef := PropFD.localAtoms_subset_definedAtoms _ hlL
                dsimp only [JstepM] at hJs
                rw [PropFD.overrideVal_of_mem _ _ hlL, PropFD.mem_restrictSet] at hJs
                have hlt : rank ⟨lit.atom, hlDef⟩ < m := hRankLt _ m hJs
                have hlV : (⟨lit.atom, hlDef⟩ : _) ∈ V := hIterLeVal m hJs
                refine ⟨by
                    dsimp only [Jext]; rw [PropFD.overrideVal_of_mem _ _ hlDef]; exact hlV, ?_⟩
                have hns : ∀ sub ∈ ds, lit.atom ∉ sub.toPropFD.definedAtoms :=
                  fun sub hsub h ↦ hSubDisjLoc hsub h hlL
                rw [lexVec_succ]
                have hpref : lexVec l d lit.atom = (List.range d).map t := by
                  simp only [lexVec_eq, hl_of_not_sub hns, l_base, hlL, ↓reduceDIte]
                  exact List.map_congr_left fun c hc ↦ by simp [List.mem_range.mp hc]
                have hlast : l d lit.atom = 2 * (rank ⟨lit.atom, hlDef⟩ : ℤ) + 2 := by
                  simp [hl_of_not_sub hns, l_base, hlL]
                rw [hpref, hlast]
                exact lexLtList_append_right (by omega)
              · dsimp only [JstepM] at hJs
                rw [PropFD.overrideVal_of_not_mem _ _ hlL] at hJs
                by_cases hlSub : ∃ sub ∈ ds, lit.atom ∈ sub.toPropFD.definedAtoms
                · rcases hlSub with ⟨sub, hsub, hld⟩
                  have hlDef : lit.atom ∈ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
                    DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                      (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hld⟩)
                  rw [PropFD.applySubdefsVal_of_mem hWFD.2.2.2.1 _ _
                    (List.mem_map.mpr ⟨sub, hsub, rfl⟩) hld] at hJs
                  have hInXm1 : (⟨lit.atom, hlDef⟩ : _) ∈ Xm (m + 1) :=
                    (hSubStepIff hsub m ⟨lit.atom, hld⟩ hlDef).mp hJs
                  have hle : rank ⟨lit.atom, hlDef⟩ ≤ m := hRankLe _ m hInXm1
                  have hlV : (⟨lit.atom, hlDef⟩ : _) ∈ V := hIterLeVal (m + 1) hInXm1
                  refine ⟨by dsimp only [Jext]; rw [PropFD.overrideVal_of_mem _ _ hlDef]; exact hlV,
                    ?_⟩
                  rw [hSubVec hsub ⟨lit.atom, hld⟩ hlDef hlV]
                  exact lexLtList_append_right (by dsimp only; omega)
                · push Not at hlSub
                  have hnd : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms := by
                    rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
                    rintro (h1 | ⟨_, hd', hm⟩)
                    · exact hlL (by
                        rw [congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..),
                          PropFD.mem_localAtoms_mk]
                        exact h1)
                    · rcases List.mem_map.mp hd' with ⟨sub, hsub, rfl⟩
                      exact hlSub sub hsub hm
                  have hnsub : ∀ d' ∈ ds.map DefNFFD.toPropFD, lit.atom ∉ d'.definedAtoms := by
                    intro d' hd' hm
                    rcases List.mem_map.mp hd' with ⟨sub, hsub, rfl⟩
                    exact hlSub sub hsub hm
                  rw [PropFD.applySubdefsVal_of_not_mem _ _ _ hnsub] at hJs
                  refine ⟨by
                      dsimp only [Jext]; rw [PropFD.overrideVal_of_not_mem _ _ hnd]; exact hJs, ?_⟩
                  rw [lexVec_succ]
                  have hpref : lexVec l d lit.atom = lexVec l₀ d lit.atom := by
                    simp only [lexVec_eq, hl_of_not_sub hlSub, l_base, hlL, ↓reduceDIte]
                  have hlast : l d lit.atom = 0 := by
                    simp only [hl_of_not_sub hlSub, l_base, hlL, ↓reduceDIte]
                    exact hZero lit.atom (hLitOpen hr hlit hnd) hS d le_rfl
                  rw [hpref, hlast]
                  exact lexLtList_of_le_and_lt
                    (hOpen lit.atom (hLitOpen hr hlit hnd) hS hJs) (by omega)
          cases hk' : r.kind with
          | conj =>
            rw [lexPosRuleSat_of_kind_conj _ _ _ _ _ hk']
            simp only [↓reduceIte]
            rw [DefNFRule.eval_of_kind_conj _ hk'] at hRuleStep
            intro lit hlit hS
            have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg (S := S)
              (D := .mk .lfp rs ds) hNoNeg
              (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hS
            exact ((hLitStep hlit).2 hS ((Lit.eval_of_isPos_true hpos).mp (hRuleStep lit hlit))).2
          | disj =>
            rw [lexPosRuleSat_of_kind_disj _ _ _ _ _ hk']
            simp only [↓reduceIte]
            rw [DefNFRule.eval_of_kind_disj _ hk'] at hRuleStep
            rcases hRuleStep with ⟨lit, hlit, hev⟩
            by_cases hS : lit.atom ∈ S
            · left
              have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg (S := S)
                (D := .mk .lfp rs ds) hNoNeg
                (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hS
              rcases (hLitStep hlit).2 hS ((Lit.eval_of_isPos_true hpos).mp hev) with ⟨hJe, hLt⟩
              exact ⟨lit, hlit, hS, (Lit.eval_of_isPos_true hpos).mpr hJe, hLt⟩
            · exact Or.inr ⟨lit, hlit, hS, ((hLitStep hlit).1 hS).mp hev⟩
        · intro sub hsub
          refine lexPosTreeSat_splice (rank_fn := rankAtom) (hNoNegD sub hsub)
            (fun m ↦ (hSubSpec hsub m).2.2) ?_ ?_ ?_ ?_
          · intro r hr hact
            rcases hact with ⟨hrAll, hrV⟩
            have hrSub : r.head ∈ sub.toPropFD.definedAtoms := DefNFFD.head_mem_definedAtoms hr
            refine ⟨⟨hrSub, ?_⟩, fun j ↦ hl_of_sub hsub hrSub j⟩
            simp only [rankAtom, hrAll, ↓reduceDIte]
            exact (hSubStepIff hsub (rank ⟨r.head, hrAll⟩) ⟨r.head, hrSub⟩ hrAll).mpr
              (hRankSpec ⟨r.head, hrAll⟩ hrV)
          · intro m r hr hk' ⟨hrSub, hrVal⟩ lit hlit hS
            have hWFs := DefNFFD.wellFormed_toPropFD (DefNFFD.wellFormed_subdef hWF hsub)
            have hM := PropFD.models_override_val sub.toPropFD hWFs (Jm m)
            have hcomp := (DefNFFD.completion_iff_rules sub _).mp
              (PropFD.models_imp_completion sub.toPropFD hWFs
                (DefNFFD.wellFormed_uniqueHeads (DefNFFD.wellFormed_subdef hWF hsub)) hM) r hr
            have hev : r.eval (PropFD.overrideVal (Jm m) (sub.toPropFD.val (Jm m))) :=
              hcomp.mp (by rw [PropFD.overrideVal_of_mem _ _ hrSub]; exact hrVal)
            rw [DefNFRule.eval_of_kind_conj _ hk'] at hev
            have hpos : lit.isPos = true :=
              DefNFFD.rule_lits_pos_of_noNeg (hNoNegD sub hsub) hr hlit hS
            exact (Lit.eval_of_isPos_true hpos).mp (hev lit hlit)
          · intro r hr hact lit hlit hS hJmLit
            rcases hact with ⟨hrAll, hrV⟩
            have hrSub : r.head ∈ sub.toPropFD.definedAtoms := DefNFFD.head_mem_definedAtoms hr
            have hrRank : rankAtom r.head = rank ⟨r.head, hrAll⟩ := by simp [rankAtom, hrAll]
            by_cases hlSub : lit.atom ∈ sub.toPropFD.definedAtoms
            · rw [PropFD.overrideVal_of_mem _ _ hlSub] at hJmLit
              have hlAll : lit.atom ∈ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
                DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                  (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hlSub⟩)
              have hlInXm1 : (⟨lit.atom, hlAll⟩ : _) ∈ Xm (rank ⟨r.head, hrAll⟩ + 1) :=
                (hSubStepIff hsub (rank ⟨r.head, hrAll⟩) ⟨lit.atom, hlSub⟩ hlAll).mp
                  (hrRank ▸ hJmLit)
              have hlV : (⟨lit.atom, hlAll⟩ : _) ∈ V :=
                hIterLeVal (rank ⟨r.head, hrAll⟩ + 1) hlInXm1
              have hle : rank ⟨lit.atom, hlAll⟩ ≤ rank ⟨r.head, hrAll⟩ :=
                hRankLe _ _ hlInXm1
              refine ⟨by rw [PropFD.overrideVal_of_mem _ _ hlAll]; exact hlV, ?_⟩
              rcases Nat.eq_or_lt_of_le hle with heq | hlt
              · left
                intro j
                rw [hl_of_sub hsub hlSub j]
                simp only [rankAtom, hlAll, ↓reduceDIte, heq, hrRank]
              · right
                rw [hSubVec hsub ⟨lit.atom, hlSub⟩ hlAll hlV,
                  hSubVec hsub ⟨r.head, hrSub⟩ hrAll hrV]
                exact lexLtList_append_right (by dsimp only; omega)
            · rw [PropFD.overrideVal_of_not_mem _ _ hlSub] at hJmLit
              have hlOpen : lit.atom ∈ sub.toPropFD.openAtoms :=
                (lit_atom_mem_def_or_open hr hlit).resolve_left hlSub
              have hns : ∀ sub' ∈ ds, lit.atom ∉ sub'.toPropFD.definedAtoms := by
                intro sub' hsub' hx'
                rcases hSubOpen hsub hlOpen with hO | hL
                · exact ((PropFD.mem_openAtoms_iff ..).mp hO).2
                    (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                      (Or.inr ⟨sub'.toPropFD, List.mem_map.mpr ⟨sub', hsub', rfl⟩, hx'⟩))
                · exact hSubDisjLoc hsub' hx' hL
              refine ⟨?_, Or.inl fun j ↦ by
                rw [hl_of_not_sub hns j, (hSubSpec hsub (rankAtom r.head)).1 lit.atom hlSub j]⟩
              rcases hSubOpen hsub hlOpen with hO | hL
              · have hlNotAll : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
                  ((PropFD.mem_openAtoms_iff ..).mp hO).2
                have hlNotLoc : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
                  fun h ↦ hlNotAll (PropFD.localAtoms_subset_definedAtoms _ h)
                dsimp only [Jm] at hJmLit
                rw [PropFD.overrideVal_of_not_mem _ _ hlNotLoc] at hJmLit
                rw [PropFD.overrideVal_of_not_mem _ _ hlNotAll]
                exact hJmLit
              · have hlAll := PropFD.localAtoms_subset_definedAtoms _ hL
                dsimp only [Jm] at hJmLit
                rw [PropFD.overrideVal_of_mem _ _ hL, PropFD.mem_restrictSet] at hJmLit
                rw [PropFD.overrideVal_of_mem _ _ hlAll]
                exact hIterLeVal _ hJmLit
          · intro m r hr lit hlit hnS
            have hlNotSub : lit.atom ∉ sub.toPropFD.definedAtoms :=
              fun h ↦ hnS (hSubD sub hsub h)
            have hlNotAll : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
              fun h ↦ hnS (hSub h)
            have hlNotLoc : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
              fun h ↦ hlNotAll (PropFD.localAtoms_subset_definedAtoms _ h)
            dsimp only [Jm, Jext]
            rw [PropFD.overrideVal_of_not_mem _ _ hlNotSub,
              PropFD.overrideVal_of_not_mem _ _ hlNotLoc,
              PropFD.overrideVal_of_not_mem _ _ hlNotAll]

/-! ### Exact Soundness and Completeness of `lexDLReduction` (Arbitrary Nesting Depth) -/

/-- Exact soundness and completeness of the arbitrary-depth lexicographic `PC(DL)` reduction:
for **every** well-formed `DefNFFD` (of arbitrary nesting depth), `I` models `D` iff `I` extends to
a model of `lexDLReduction D`. -/
theorem lexDLReduction_equiv {α : Type*} [DecidableEq α] (D : DefNFFD α) (hWF : D.WellFormed)
    (I : α → Prop) :
    D.Models I ↔ ∃ v : LexDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (lexDLReduction D) := by
  have hNoNeg : ∀ a ∈ D.definedAtomsList, ¬ D.toPropFD.OccursWithPol false a := by
    cases D with
    | mk k rs ds =>
      intro a ha
      rw [DefNFFD.mem_definedAtomsList] at ha
      rw [DefNFFD.toPropFD_mk]
      exact ((PropFD.wellFormed_mk ..).mp
        (DefNFFD.toPropFD_mk .. ▸ DefNFFD.wellFormed_toPropFD hWF)).2.1
        a (DefNFFD.toPropFD_mk .. ▸ ha)
  have hSubEq : { a | a ∈ D.definedAtomsList } = D.toPropFD.definedAtoms := by
    ext a; exact DefNFFD.mem_definedAtomsList D a
  constructor
  · intro hM
    have hComp : ∀ φ ∈ D.toPropFD.completion, φ.eval I :=
      PropFD.models_imp_completion D.toPropFD (DefNFFD.wellFormed_toPropFD hWF)
        (DefNFFD.wellFormed_uniqueHeads hWF) ((DefNFFD.models_iff I D).mp hM)
    have hPosEx := lexPos_complete_aux { a | a ∈ D.definedAtomsList } D 0 (fun _ ↦ 0) I
      (fun _ _ ↦ 0) hWF (by rw [hSubEq]) hNoNeg
      (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ by
        rw [lexVec_eq, List.range_zero, List.map_nil]; exact lexLeList_refl [])
    rcases hPosEx with ⟨lPos, _, _, hPosTree⟩
    have hWFd : (D.dual D.toPropFD.definedAtoms).WellFormed :=
      DefNFFD.dual_wellFormed hWF Set.Subset.rfl
    have hMd : (D.dual D.toPropFD.definedAtoms).Models (flipOn D.toPropFD.definedAtoms I) :=
      (DefNFFD.dual_models_iff hWF I).mpr hM
    have hNoNegD : ∀ a ∈ D.definedAtomsList,
        ¬ (D.dual D.toPropFD.definedAtoms).toPropFD.OccursWithPol false a := by
      intro a ha
      have haD : a ∈ D.toPropFD.definedAtoms := (DefNFFD.mem_definedAtomsList D a).mp ha
      rw [DefNFFD.dual_occursWithPol_of_mem D false haD]
      exact hNoNeg a ha
    have hNegEx := lexPos_complete_aux { a | a ∈ D.definedAtomsList }
      (D.dual D.toPropFD.definedAtoms) 0 (fun _ ↦ 0) (flipOn D.toPropFD.definedAtoms I)
      (fun _ _ ↦ 0) hWFd
      (by rw [hSubEq, DefNFFD.dual_definedAtoms]) hNoNegD
      (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ by
        rw [lexVec_eq, List.range_zero, List.map_nil]; exact lexLeList_refl [])
    rcases hNegEx with ⟨lNeg, _, _, hNegTree⟩
    let v : LexDLVar α → ℤ := fun (b, c, a) ↦ if b then lPos c a else lNeg c a
    refine ⟨v, (lexDLReduction_models_iff D ⟨I, v⟩).mpr ⟨hComp, ?_, ?_⟩⟩
    · have hOverEq : PropFD.overrideVal I (D.toPropFD.val I) = I := by
        funext x; apply propext
        by_cases hx : x ∈ D.toPropFD.definedAtoms
        · rw [PropFD.overrideVal_of_mem _ _ hx]
          exact ((PropFD.models_iff I D.toPropFD).mp ((DefNFFD.models_iff I D).mp hM) ⟨x, hx⟩).symm
        · exact PropFD.overrideVal_of_not_mem _ _ hx
      have hPosTreeI : lexPosTreeSat { a | a ∈ D.definedAtomsList } lPos I { a | I a } 0 D := by
        refine lexPosTreeSat_congr (fun _ _ _ ↦ rfl) (fun x _ ↦ by rw [hOverEq]) ?_ hPosTree
        intro x hx hIx
        exact ⟨hx, ((PropFD.models_iff I D.toPropFD).mp
          ((DefNFFD.models_iff I D).mp hM) ⟨x, hx⟩).mp hIx⟩
      exact lexPosTreeSat_imp_models D.definedAtomsList lPos I v (fun _ _ ↦ rfl) D 0 hPosTreeI
    · rw [lexNeg_iff_dual_lexPos D.definedAtomsList D (by rw [hSubEq]) hNoNeg 0 I v]
      rw [hSubEq]
      let Id := flipOn D.toPropFD.definedAtoms I
      have hOverEqD :
          PropFD.overrideVal Id ((D.dual D.toPropFD.definedAtoms).toPropFD.val Id) = Id := by
        funext x; apply propext
        by_cases hx : x ∈ (D.dual D.toPropFD.definedAtoms).toPropFD.definedAtoms
        · rw [PropFD.overrideVal_of_mem _ _ hx]
          exact ((PropFD.models_iff Id _).mp ((DefNFFD.models_iff Id _).mp hMd) ⟨x, hx⟩).symm
        · exact PropFD.overrideVal_of_not_mem _ _ hx
      have hNegTreeI : lexPosTreeSat { a | a ∈ D.definedAtomsList } lNeg Id { a | Id a } 0
          (D.dual D.toPropFD.definedAtoms) := by
        refine lexPosTreeSat_congr (fun _ _ _ ↦ rfl) (fun x _ ↦ by rw [hOverEqD]) ?_ hNegTree
        intro x hx hIx
        exact ⟨hx, ((PropFD.models_iff Id _).mp
          ((DefNFFD.models_iff Id _).mp hMd) ⟨x, hx⟩).mp hIx⟩
      exact lexPosTreeSat_imp_models D.definedAtomsList lNeg Id
        (fun (b, c, a) ↦ v (!b, c, a)) (fun _ _ ↦ rfl) (D.dual D.toPropFD.definedAtoms) 0 hNegTreeI
  · rintro ⟨v, hM⟩
    rcases (lexDLReduction_models_iff D ⟨I, v⟩).mp hM with ⟨hComp, hPos, hNeg⟩
    have hRules := (DefNFFD.completion_iff_rules D I).mp hComp
    have hLeVal : ∀ a : D.toPropFD.definedAtoms, I a.1 → a ∈ D.toPropFD.val I := by
      intro a hIa
      exact lexPos_sound_aux D.definedAtomsList I v D 0 [] I hWF (by rw [hSubEq]) hNoNeg
        (fun r hr ↦ (hRules r hr).mp) rfl hPos (fun _ _ _ ↦ Iff.rfl)
        (fun b hb hbDef ↦ False.elim (((PropFD.mem_openAtoms_iff ..).mp hb).2
          ((DefNFFD.mem_definedAtomsList D b).mp hbDef))) a hIa
        (by rw [lexVec_eq, List.range_zero, List.map_nil]; exact lexLeList_refl [])
    have hValLe : ∀ a : D.toPropFD.definedAtoms, ¬ I a.1 → a ∉ D.toPropFD.val I := by
      intro a hNIa
      have hNegDual :=
        (lexNeg_iff_dual_lexPos D.definedAtomsList D (by rw [hSubEq]) hNoNeg 0 I v).mp hNeg
      have hWFd : (D.dual { a | a ∈ D.definedAtomsList }).WellFormed :=
        DefNFFD.dual_wellFormed hWF (by rw [hSubEq])
      have hNoNegD : ∀ b ∈ D.definedAtomsList,
          ¬ (D.dual { a | a ∈ D.definedAtomsList }).toPropFD.OccursWithPol false b := by
        intro b hb
        rw [DefNFFD.dual_occursWithPol_of_mem D false hb]
        exact hNoNeg b hb
      have hCompImpD : ∀ r' ∈ (D.dual { a | a ∈ D.definedAtomsList }).allRules,
          flipOn { a | a ∈ D.definedAtomsList } I r'.head →
            r'.eval (flipOn { a | a ∈ D.definedAtomsList } I) := by
        intro r' hr' hHead
        rw [DefNFFD.dual_allRules] at hr'
        rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
        rw [DefNFRule.dual_head, flipOn_of_mem ((DefNFFD.mem_definedAtomsList D _).mpr
          (DefNFFD.head_mem_definedAtoms hr))] at hHead
        rw [DefNFRule.dual_eval (fun lit hlit hS ↦
          DefNFFD.rule_lits_pos_of_noNeg (S := { a | a ∈ D.definedAtomsList }) (D := D)
            hNoNeg hr hlit hS)]
        exact fun hEv ↦ hHead ((hRules r hr).mpr hEv)
      have haD : a.1 ∈ (D.dual { a | a ∈ D.definedAtomsList }).toPropFD.definedAtoms :=
        (DefNFFD.dual_definedAtoms _ D).symm ▸ a.2
      have hInDualVal := lexPos_sound_aux D.definedAtomsList
        (flipOn { a | a ∈ D.definedAtomsList } I) (fun (b, c, x) ↦ v (!b, c, x))
        (D.dual { a | a ∈ D.definedAtomsList }) 0 []
        (flipOn { a | a ∈ D.definedAtomsList } I) hWFd
        (by rw [DefNFFD.dual_definedAtoms, hSubEq]) hNoNegD hCompImpD rfl hNegDual
        (fun _ _ _ ↦ Iff.rfl)
        (fun b hb hbDef ↦ False.elim (((PropFD.mem_openAtoms_iff ..).mp hb).2
          (by rw [DefNFFD.dual_definedAtoms, ← DefNFFD.mem_definedAtomsList]; exact hbDef)))
        ⟨a.1, haD⟩ (by rw [flipOn_of_mem ((DefNFFD.mem_definedAtomsList D _).mpr a.2)]; exact hNIa)
        (by rw [lexVec_eq, List.range_zero, List.map_nil]; exact lexLeList_refl [])
      exact (DefNFFD.dual_val hWF (by rw [hSubEq]) hNoNeg I a).mp hInDualVal
    rw [DefNFFD.models_iff, PropFD.models_iff]
    intro a
    exact ⟨hLeVal a, fun ha ↦ by_contra fun hna ↦ hValLe a hna ha⟩

/-! ### Full Multi-Sentence, Multi-Definition Reduction and Theorem 4.7 -/

/-- A set of `PC(DL)` formulas (`Set (DLFormula α ν)`), supporting arbitrary `PC(FD)` and
`FO(FD)` theories with set-valued sentences and fixpoint definitions. -/
abbrev DLTheorySet (α ν : Type*) := Set (DLFormula α ν)

/-- A `DLInterp` models a `DLTheorySet` iff it satisfies every formula in the set. -/
def DLTheorySet.Models {α ν : Type*} (M : DLInterp α ν) (T : DLTheorySet α ν) : Prop :=
  ∀ φ ∈ T, φ.eval M

theorem DLTheorySet.models_iff {α ν : Type*} (M : DLInterp α ν) (T : DLTheorySet α ν) :
    DLTheorySet.Models M T ↔ ∀ φ ∈ T, φ.eval M := Iff.rfl

/-- A `DLTheorySet` is satisfiable iff it admits a model `M`. -/
def DLTheorySet.Satisfiable {α ν : Type*} (T : DLTheorySet α ν) : Prop :=
  ∃ M : DLInterp α ν, DLTheorySet.Models M T

theorem DLTheorySet.satisfiable_iff {α ν : Type*} (T : DLTheorySet α ν) :
    DLTheorySet.Satisfiable T ↔ ∃ M : DLInterp α ν, DLTheorySet.Models M T := Iff.rfl

/-- Extended propositional vocabulary for reducing an entire `PC(FD)` theory to `PC(DL)`:
`.inl a` denotes an original atom and `.inr (Δ, h, p)` denotes a fresh Tseitin auxiliary atom
belonging to the definition `Δ`. -/
abbrev TheoryAtom (α : Type*) := Sum α (PropFD α × α × List Bool)

/-- Disjoint integer variables indexed by definition `Δ : PropFD α` for the arbitrary-depth
lexicographic `PC(DL)` theory reduction. -/
abbrev TheoryDLVar (α : Type*) := PropFD α × LexDLVar (TseitinAtom α)

/-- Embed the Tseitin atoms of definition `Δ` into `TheoryAtom α`. -/
def embedTseitinAtom {α : Type*} (Δ : PropFD α) : TseitinAtom α → TheoryAtom α
  | .orig a => .inl a
  | .aux h p => .inr (Δ, h, p)

/-- Full arbitrary-depth reduction of a `PC(FD)` theory (set of propositional formulas and set of
arbitrary-depth propositional fixpoint definitions) to a `PC(DL)` theory. -/
def pcfdToDL {α : Type*} [DecidableEq α] (T : PCFDTheory α) :
    DLTheorySet (TheoryAtom α) (TheoryDLVar α) :=
  { ψ | (∃ φ ∈ T.formulas,
          ψ = (DLFormula.ofPropFormula φ : DLFormula α (TheoryDLVar α)).rename Sum.inl id) ∨
        (∃ Δ ∈ T.defs,
          ψ ∈ (lexDLReduction Δ.toDefNF).rename (embedTseitinAtom Δ) (Prod.mk Δ)) }

/-- Exact model correspondence for `pcfdToDL`: `I` models `T` iff `I` extends to a model `M` of
`pcfdToDL T` agreeing with `I` on original atoms. -/
theorem pcfdToDL_models_iff {α : Type*} [DecidableEq α] (T : PCFDTheory α)
    (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed) (I : α → Prop) :
    T.Models I ↔
      ∃ M : DLInterp (TheoryAtom α) (TheoryDLVar α),
        DLTheorySet.Models M (pcfdToDL T) ∧ ∀ a : α, M.prop (.inl a) ↔ I a := by
  classical
  constructor
  · intro hM
    rcases (PCFDTheory.models_iff I T).mp hM with ⟨hS, hD⟩
    have hExDef : ∀ Δ : PropFD α, Δ ∈ T.defs →
        ∃ (I' : TseitinAtom α → Prop) (v : LexDLVar (TseitinAtom α) → ℤ),
          (∀ a, I' (.orig a) ↔ I a) ∧
          DLTheory.Models ⟨I', v⟩ (lexDLReduction Δ.toDefNF) := by
      intro Δ hΔ
      rcases (PropFD.toDefNF_models_iff Δ (hWF Δ hΔ) I).mp (hD Δ hΔ) with ⟨I', hI'Eq, hI'M⟩
      rcases (lexDLReduction_equiv Δ.toDefNF
          (PropFD.toDefNF_wellFormed Δ (hWF Δ hΔ)) I').mp hI'M with ⟨v, hv⟩
      exact ⟨I', v, hI'Eq, hv⟩
    let propF : TheoryAtom α → Prop
      | .inl a => I a
      | .inr (Δ, h, p) =>
        if hΔ : Δ ∈ T.defs then (Classical.choose (hExDef Δ hΔ)) (.aux h p) else False
    let intF : TheoryDLVar α → ℤ
      | (Δ, lv) =>
        if hΔ : Δ ∈ T.defs then (Classical.choose (Classical.choose_spec (hExDef Δ hΔ))) lv else 0
    refine ⟨⟨propF, intF⟩, ?_, fun _ ↦ Iff.rfl⟩
    rw [DLTheorySet.models_iff]
    rintro ψ (⟨φ, hφ, rfl⟩ | ⟨Δ, hΔ, hψ⟩)
    · rw [DLFormula.eval_rename, DLFormula.eval_ofPropFormula]
      exact hS φ hφ
    · have hSpec := Classical.choose_spec (Classical.choose_spec (hExDef Δ hΔ))
      refine (DLTheory.models_iff ..).mp
        ((DLTheory.models_rename (embedTseitinAtom Δ) (Prod.mk Δ) ⟨propF, intF⟩
          (lexDLReduction Δ.toDefNF)).mpr ?_) ψ hψ
      have hPropEq : propF ∘ embedTseitinAtom Δ = Classical.choose (hExDef Δ hΔ) := by
        funext t
        cases t with
        | orig a => exact propext (hSpec.1 a).symm
        | aux h p => simp [propF, embedTseitinAtom, hΔ]
      have hIntEq : intF ∘ Prod.mk Δ = Classical.choose (Classical.choose_spec (hExDef Δ hΔ)) := by
        funext lv; simp [intF, hΔ]
      have hMEq : (⟨propF ∘ embedTseitinAtom Δ, intF ∘ Prod.mk Δ⟩ :
          DLInterp (TseitinAtom α) (LexDLVar (TseitinAtom α))) =
          ⟨Classical.choose (hExDef Δ hΔ),
            Classical.choose (Classical.choose_spec (hExDef Δ hΔ))⟩ := by
        rw [hPropEq, hIntEq]
      rw [hMEq]
      exact hSpec.2
  · rintro ⟨M, hM, hEq⟩
    rw [PCFDTheory.models_iff]
    refine ⟨?_, ?_⟩
    · intro φ hφ
      have h1 := (DLTheorySet.models_iff ..).mp hM _ (Or.inl ⟨φ, hφ, rfl⟩)
      rw [DLFormula.eval_rename, DLFormula.eval_ofPropFormula] at h1
      have hfun : M.prop ∘ Sum.inl = I := funext fun a ↦ propext (hEq a)
      rwa [hfun] at h1
    · intro Δ hΔ
      have hSubM : DLTheory.Models M
          ((lexDLReduction Δ.toDefNF).rename (embedTseitinAtom Δ) (Prod.mk Δ)) := by
        rw [DLTheory.models_iff]
        intro ψ hψ
        exact (DLTheorySet.models_iff ..).mp hM ψ (Or.inr ⟨Δ, hΔ, hψ⟩)
      rw [DLTheory.models_rename] at hSubM
      have hDefM : Δ.toDefNF.Models (M.prop ∘ embedTseitinAtom Δ) :=
        (lexDLReduction_equiv Δ.toDefNF
          (PropFD.toDefNF_wellFormed Δ (hWF Δ hΔ)) _).mpr ⟨M.intVal ∘ Prod.mk Δ, hSubM⟩
      have hOrig := PropFD.models_of_toDefNF_models Δ (hWF Δ hΔ) hDefM
      have hComp : (M.prop ∘ embedTseitinAtom Δ) ∘ TseitinAtom.orig = I :=
        funext fun a ↦ propext (hEq a)
      rwa [hComp] at hOrig

/-- Equisatisfiability corollary for `pcfdToDL`. -/
theorem pcfdToDL_satisfiable_iff {α : Type*} [DecidableEq α] (T : PCFDTheory α)
    (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed) :
    T.Satisfiable ↔ DLTheorySet.Satisfiable (pcfdToDL T) := by
  rw [PCFDTheory.satisfiable_iff, DLTheorySet.satisfiable_iff]
  constructor
  · rintro ⟨I, hI⟩
    rcases (pcfdToDL_models_iff T hWF I).mp hI with ⟨M, hM, _⟩
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨fun a ↦ M.prop (.inl a),
      (pcfdToDL_models_iff T hWF (fun a ↦ M.prop (.inl a))).mpr ⟨M, hM, fun _ ↦ Iff.rfl⟩⟩

/-- Full reduction from a function-free FO(FD) theory `T` over a finite domain `D` to a `PC(DL)`
theory via grounding (`groundTheory`), Tseitin DefNF (`PropFD.toDefNF`), and the arbitrary-depth
lexicographic reduction (`lexDLReduction`). -/
noncomputable def fofdToDL {L : Language.{0, 0}} (D : Type) [Fintype D] [DecidableEq D]
    (hfun : ∀ n, IsEmpty (L.Functions n)) (T : FOFDTheory L) :
    DLTheorySet (TheoryAtom (GroundAtom L D)) (TheoryDLVar (GroundAtom L D)) :=
  @pcfdToDL (GroundAtom L D) (Classical.decEq _) (groundTheory D hfun T)

/-- Transform any model `M` of the `PC(DL)` reduction back into an `L`-structure on `D`. -/
@[instance_reducible]
def modelOfDL {L : Language.{0, 0}} (D : Type) (hfun : ∀ n, IsEmpty (L.Functions n)) {ν : Type*}
    (M : DLInterp (TheoryAtom (GroundAtom L D)) ν) : L.Structure D :=
  ofGroundVal hfun (fun a ↦ M.prop (.inl a))

/-- **Theorem 4.7 (model transformation, `main.tex:439-441`)**: any model `M` of the `PC(DL)`
reduction `fofdToDL D hfun T` transforms via `modelOfDL D hfun M` into a model of `T`. -/
theorem theorem_4_7_model_of_dl {L : Language.{0, 0}} (D : Type) [Fintype D] [DecidableEq D]
    (hfun : ∀ n, IsEmpty (L.Functions n)) (T : FOFDTheory L) (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed)
    {M : DLInterp (TheoryAtom (GroundAtom L D)) (TheoryDLVar (GroundAtom L D))}
    (hM : DLTheorySet.Models M (fofdToDL D hfun T)) :
    T.Models (modelOfDL D hfun M) := by
  have hWFg : ∀ Δ' ∈ (groundTheory D hfun T).defs, Δ'.WellFormed := by
    intro Δ' hΔ'
    rw [groundTheory_defs] at hΔ'
    rcases hΔ' with ⟨Δ, hΔ, rfl⟩
    exact groundFD_wellFormed D hfun Δ (hWF Δ hΔ)
  have hPM : (groundTheory D hfun T).Models (fun a ↦ M.prop (.inl a)) :=
    (@pcfdToDL_models_iff _ (Classical.decEq _) (groundTheory D hfun T) hWFg
      (fun a ↦ M.prop (.inl a))).mpr ⟨M, hM, fun _ ↦ Iff.rfl⟩
  rw [models_iff_ground D hfun T hWF, modelOfDL, toGroundVal_ofGroundVal]
  exact hPM

/-- **Theorem 4.7 (exact model correspondence, `main.tex:439-441`)**: an `L`-structure `I` on
finite domain `D` models a function-free FO(FD) theory `T` iff `I = modelOfDL D hfun M` for some
model `M` of `fofdToDL D hfun T`. -/
theorem theorem_4_7_fofd_to_dl_models_iff {L : Language.{0, 0}} (D : Type) [Fintype D]
    [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n)) (T : FOFDTheory L)
    (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed) (I : L.Structure D) :
    T.Models I ↔
      ∃ M : DLInterp (TheoryAtom (GroundAtom L D)) (TheoryDLVar (GroundAtom L D)),
        DLTheorySet.Models M (fofdToDL D hfun T) ∧ modelOfDL D hfun M = I := by
  have hWFg : ∀ Δ' ∈ (groundTheory D hfun T).defs, Δ'.WellFormed := by
    intro Δ' hΔ'
    rw [groundTheory_defs] at hΔ'
    rcases hΔ' with ⟨Δ, hΔ, rfl⟩
    exact groundFD_wellFormed D hfun Δ (hWF Δ hΔ)
  constructor
  · intro hM
    have hGM := (models_iff_ground D hfun T hWF I).mp hM
    rcases (@pcfdToDL_models_iff _ (Classical.decEq _) (groundTheory D hfun T) hWFg
      (toGroundVal I)).mp hGM with ⟨M, hMD, hEq⟩
    refine ⟨M, hMD, ?_⟩
    have hfunEq : (fun a ↦ M.prop (.inl a)) = toGroundVal I := funext fun a ↦ propext (hEq a)
    rw [modelOfDL, hfunEq, ofGroundVal_toGroundVal]
  · rintro ⟨M, hMD, rfl⟩
    exact theorem_4_7_model_of_dl D hfun T hWF hMD

/-- **Theorem 4.7 (equisatisfiability, `main.tex:439-441`)**: over any finite domain `D`, a
function-free FO(FD) theory `T` with well-formed definitions is satisfiable on `D` iff its
`PC(DL)` reduction `fofdToDL D hfun T` is satisfiable. -/
theorem theorem_4_7_fofd_to_dl_satisfiable_iff {L : Language.{0, 0}} (D : Type) [Fintype D]
    [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n)) (T : FOFDTheory L)
    (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed) :
    T.SatisfiableOn D ↔ DLTheorySet.Satisfiable (fofdToDL D hfun T) := by
  rw [FOFDTheory.satisfiableOn_iff, DLTheorySet.satisfiable_iff]
  constructor
  · rintro ⟨I, hI⟩
    rcases (theorem_4_7_fofd_to_dl_models_iff D hfun T hWF I).mp hI with ⟨M, hM, _⟩
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨modelOfDL D hfun M, theorem_4_7_model_of_dl D hfun T hWF hM⟩

/-! ### Single-Level Theorem 4.7 Corollary for Alternating Depth `≤ 2` -/

/-- Disjoint single-level integer variables indexed by definition `Δ : PropFD α`. -/
abbrev SingleTheoryDLVar (α : Type*) := PropFD α × SingleDLVar (TseitinAtom α)

/-- Single-level `PC(DL)` theory reduction using the repaired Proposition 4.5 encoding
`singleLevelDL` for every definition in `T`. -/
def pcfdToSingleLevelDL {α : Type*} [DecidableEq α] (T : PCFDTheory α) :
    DLTheorySet (TheoryAtom α) (SingleTheoryDLVar α) :=
  { ψ | (∃ φ ∈ T.formulas,
          ψ = (DLFormula.ofPropFormula φ : DLFormula α (SingleTheoryDLVar α)).rename Sum.inl id) ∨
        (∃ Δ ∈ T.defs,
          ψ ∈ (singleLevelDL Δ.toDefNF).rename (embedTseitinAtom Δ) (Prod.mk Δ)) }

/-- Single-level `PC(DL)` reduction of a function-free FO(FD) theory over finite domain `D`. -/
noncomputable def fofdToSingleLevelDL {L : Language.{0, 0}} (D : Type) [Fintype D] [DecidableEq D]
    (hfun : ∀ n, IsEmpty (L.Functions n)) (T : FOFDTheory L) :
    DLTheorySet (TheoryAtom (GroundAtom L D)) (SingleTheoryDLVar (GroundAtom L D)) :=
  @pcfdToSingleLevelDL (GroundAtom L D) (Classical.decEq _) (groundTheory D hfun T)

/-- **Theorem 4.7 (single-level alternating-depth-`≤ 2` corollary)**: whenever every grounded
DefNF definition of `T` has alternating nesting depth at most 2, the paper's repaired single-level
reduction `fofdToSingleLevelDL` already preserves models and finite satisfiability. -/
theorem theorem_4_7_singleLevel_of_altDepthLeTwo {L : Language.{0, 0}} (D : Type) [Fintype D]
    [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n)) (T : FOFDTheory L)
    (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed)
    (hAlt : ∀ Δ ∈ T.defs,
      (@PropFD.toDefNF _ (Classical.decEq _) (groundFD D hfun Δ)).IsAltDepthLeTwo) :
    (∀ I : L.Structure D, T.Models I ↔
      ∃ M : DLInterp (TheoryAtom (GroundAtom L D)) (SingleTheoryDLVar (GroundAtom L D)),
        DLTheorySet.Models M (fofdToSingleLevelDL D hfun T) ∧ modelOfDL D hfun M = I) ∧
    (T.SatisfiableOn D ↔ DLTheorySet.Satisfiable (fofdToSingleLevelDL D hfun T)) := by
  classical
  let _ : DecidableEq (GroundAtom L D) := Classical.decEq _
  let Tp := groundTheory D hfun T
  have hWFg : ∀ Δ' ∈ Tp.defs, Δ'.WellFormed := by
    intro Δ' hΔ'
    dsimp only [Tp] at hΔ'
    rw [groundTheory_defs] at hΔ'
    rcases hΔ' with ⟨Δ, hΔ, rfl⟩
    exact groundFD_wellFormed D hfun Δ (hWF Δ hΔ)
  have hAltg : ∀ Δ' ∈ Tp.defs, Δ'.toDefNF.IsAltDepthLeTwo := by
    intro Δ' hΔ'
    dsimp only [Tp] at hΔ'
    rw [groundTheory_defs] at hΔ'
    rcases hΔ' with ⟨Δ, hΔ, rfl⟩
    exact hAlt Δ hΔ
  have hPcfd : ∀ I : GroundAtom L D → Prop, Tp.Models I ↔
      ∃ M : DLInterp (TheoryAtom (GroundAtom L D)) (SingleTheoryDLVar (GroundAtom L D)),
        DLTheorySet.Models M (pcfdToSingleLevelDL Tp) ∧ ∀ a, M.prop (.inl a) ↔ I a := by
    intro I
    constructor
    · intro hM
      rcases (PCFDTheory.models_iff I Tp).mp hM with ⟨hS, hD⟩
      have hExDef : ∀ Δ : PropFD (GroundAtom L D), Δ ∈ Tp.defs →
          ∃ (I' : TseitinAtom (GroundAtom L D) → Prop)
            (v : SingleDLVar (TseitinAtom (GroundAtom L D)) → ℤ),
            (∀ a, I' (.orig a) ↔ I a) ∧
            DLTheory.Models ⟨I', v⟩ (singleLevelDL Δ.toDefNF) := by
        intro Δ hΔ
        rcases (PropFD.toDefNF_models_iff Δ (hWFg Δ hΔ) I).mp (hD Δ hΔ) with ⟨I', hI'Eq, hI'M⟩
        rcases (singleLevelDL_equiv_of_altDepthLeTwo Δ.toDefNF
            (PropFD.toDefNF_wellFormed Δ (hWFg Δ hΔ)) (hAltg Δ hΔ) I').mp hI'M with ⟨v, hv⟩
        exact ⟨I', v, hI'Eq, hv⟩
      let propF : TheoryAtom (GroundAtom L D) → Prop
        | .inl a => I a
        | .inr (Δ, h, p) =>
          if hΔ : Δ ∈ Tp.defs then (Classical.choose (hExDef Δ hΔ)) (.aux h p) else False
      let intF : SingleTheoryDLVar (GroundAtom L D) → ℤ
        | (Δ, lv) =>
          if hΔ : Δ ∈ Tp.defs then (Classical.choose (Classical.choose_spec (hExDef Δ hΔ))) lv
          else 0
      refine ⟨⟨propF, intF⟩, ?_, fun _ ↦ Iff.rfl⟩
      rw [DLTheorySet.models_iff]
      rintro ψ (⟨φ, hφ, rfl⟩ | ⟨Δ, hΔ, hψ⟩)
      · rw [DLFormula.eval_rename, DLFormula.eval_ofPropFormula]
        exact hS φ hφ
      · have hSpec := Classical.choose_spec (Classical.choose_spec (hExDef Δ hΔ))
        refine (DLTheory.models_iff ..).mp
          ((DLTheory.models_rename (embedTseitinAtom Δ) (Prod.mk Δ) ⟨propF, intF⟩
            (singleLevelDL Δ.toDefNF)).mpr ?_) ψ hψ
        have hPropEq : propF ∘ embedTseitinAtom Δ = Classical.choose (hExDef Δ hΔ) := by
          funext t
          cases t with
          | orig a => exact propext (hSpec.1 a).symm
          | aux h p => simp [propF, embedTseitinAtom, hΔ]
        have hIntEq : intF ∘ Prod.mk Δ =
            Classical.choose (Classical.choose_spec (hExDef Δ hΔ)) := by
          funext lv; simp [intF, hΔ]
        have hMEq : (⟨propF ∘ embedTseitinAtom Δ, intF ∘ Prod.mk Δ⟩ :
            DLInterp (TseitinAtom (GroundAtom L D)) (SingleDLVar (TseitinAtom (GroundAtom L D)))) =
            ⟨Classical.choose (hExDef Δ hΔ),
              Classical.choose (Classical.choose_spec (hExDef Δ hΔ))⟩ := by
          rw [hPropEq, hIntEq]
        rw [hMEq]
        exact hSpec.2
    · rintro ⟨M, hM, hEq⟩
      rw [PCFDTheory.models_iff]
      refine ⟨?_, ?_⟩
      · intro φ hφ
        have h1 := (DLTheorySet.models_iff ..).mp hM _ (Or.inl ⟨φ, hφ, rfl⟩)
        rw [DLFormula.eval_rename, DLFormula.eval_ofPropFormula] at h1
        have hfun : M.prop ∘ Sum.inl = I := funext fun a ↦ propext (hEq a)
        rwa [hfun] at h1
      · intro Δ hΔ
        have hSubM : DLTheory.Models M
            ((singleLevelDL Δ.toDefNF).rename (embedTseitinAtom Δ) (Prod.mk Δ)) := by
          rw [DLTheory.models_iff]
          intro ψ hψ
          exact (DLTheorySet.models_iff ..).mp hM ψ (Or.inr ⟨Δ, hΔ, hψ⟩)
        rw [DLTheory.models_rename] at hSubM
        have hDefM : Δ.toDefNF.Models (M.prop ∘ embedTseitinAtom Δ) :=
          (singleLevelDL_equiv_of_altDepthLeTwo Δ.toDefNF
            (PropFD.toDefNF_wellFormed Δ (hWFg Δ hΔ)) (hAltg Δ hΔ) _).mpr
            ⟨M.intVal ∘ Prod.mk Δ, hSubM⟩
        have hOrig := PropFD.models_of_toDefNF_models Δ (hWFg Δ hΔ) hDefM
        have hComp : (M.prop ∘ embedTseitinAtom Δ) ∘ TseitinAtom.orig = I :=
          funext fun a ↦ propext (hEq a)
        rwa [hComp] at hOrig
  have hMod : ∀ I : L.Structure D, T.Models I ↔
      ∃ M : DLInterp (TheoryAtom (GroundAtom L D)) (SingleTheoryDLVar (GroundAtom L D)),
        DLTheorySet.Models M (fofdToSingleLevelDL D hfun T) ∧ modelOfDL D hfun M = I := by
    intro I
    constructor
    · intro hI
      rcases (hPcfd (toGroundVal I)).mp ((models_iff_ground D hfun T hWF I).mp hI) with
        ⟨M, hM, hEq⟩
      refine ⟨M, hM, ?_⟩
      have hfunEq : (fun a ↦ M.prop (.inl a)) = toGroundVal I := funext fun a ↦ propext (hEq a)
      rw [modelOfDL, hfunEq, ofGroundVal_toGroundVal]
    · rintro ⟨M, hM, rfl⟩
      rw [models_iff_ground D hfun T hWF, modelOfDL, toGroundVal_ofGroundVal]
      exact (hPcfd (fun a ↦ M.prop (.inl a))).mpr ⟨M, hM, fun _ ↦ Iff.rfl⟩
  refine ⟨hMod, ?_⟩
  rw [FOFDTheory.satisfiableOn_iff, DLTheorySet.satisfiable_iff]
  constructor
  · rintro ⟨I, hI⟩
    rcases (hMod I).mp hI with ⟨M, hM, _⟩
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨modelOfDL D hfun M, (hMod (modelOfDL D hfun M)).mpr ⟨M, hM, rfl⟩⟩

end Papers.arxiv_1007_3819
