module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Grigorieff, Pierre Valarcher,
   "Evolving MultiAlgebras unify all usual sequential computation models", arXiv:1001.2160,
   https://arxiv.org/abs/1001.2160. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_2160.Grammar

/-!
# Repaired Bidirectional EMA Representation Theorem for Grammars (`𝒞_gra^part`)

This module proves the sharp repaired Section 7 theorem of Serge Grigorieff and Pierre Valarcher,
*"Evolving MultiAlgebras unify all usual sequential computation models"* (`arXiv:1001.2160`,
`main.tex:1317-1322`): when the static substitution operations `subst_i : ℕ × Σ* →. Σ*` are
interpreted as **partial** functions (undefined when `u_i` does not occur at position `p`),
finite grammars and EMAs in `𝒞_gra^part` (`PartialGrammarEMA`) are literally identical at BOTH
the one-step transition level and the reachability level.

## Main results

* `grammar_to_partialGrammarEMA`: every grammar `G` compiles to a `PartialGrammarEMA` with
  identical one-step transitions and reachability.
* `partialGrammarEMA_to_grammar`: every `PartialGrammarEMA` corresponds literally to a finite
  grammar `G` with identical one-step transitions and reachability.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

private theorem part_get_of_eq' {α : Type*} {p : Part α} {a : α}
    (hd : p.Dom) (h : p = Part.some a) : p.get hd = a := by
  subst h; rfl

/-- Forward representation theorem for repaired partial `subst_i`:
every grammar `G` compiles to a `PartialGrammarEMA` with **literally identical** one-step
transitions (`A.WordStep U V ↔ G.Step U V`) and reachability
(`A.WordReaches U V ↔ G.Reaches U V`). -/
theorem grammar_to_partialGrammarEMA {Γ : Type u} [Fintype Γ] (G : Grammar Γ) :
    ∃ A : PartialGrammarEMA Γ,
      (∀ U V : List Γ, A.WordStep U V ↔ G.Step U V) ∧
      (∀ U V : List Γ, A.WordReaches U V ↔ G.Reaches U V) := by
  let n := G.rules.length
  let rulesFn : Fin n → GrammarRule Γ := fun i ↦ G.rules[i.val]
  let ΦOf : Fin n → Assignment (gramDom Γ) gramSvar.{u} →.
      Assignment (gramDom Γ) gramSdynAll.{u} :=
    fun i ↦ evalPresentationFamily (gramMstaPartial rulesFn) (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) (singleRulePres i)
  let A : PartialGrammarEMA Γ :=
    { numRules := n
      rules := rulesFn
      stepFuns := (List.finRange n).map ΦOf
      stepFuns_semialgebraic := by
        intro Φ hΦ
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hΦ
        exact ⟨singleRulePres i, fun _ _ ↦ rfl⟩ }
  have hΦ_eval : ∀ (i : Fin n) (U V : List Γ) (p : ℕ),
      wordToDyn V ∈ ΦOf i (wordChooseState U p) ↔
        V ∈ partialSubst (rulesFn i).lhs (rulesFn i).rhs p U := by
    intro i U V p
    rw [mem_evalPresentationFamily_iff]
    let P := singleRulePres.{u} i (Sum.inl GramDynInSym.word)
    have ha : P.TestsDefined (gramMstaPartial rulesFn) (wordChooseState U p) := fun j ↦ Fin.elim0 j
    let e0 : UpdateEntry (gramFullSig.{u} n)
        (gramSvar.{u}.typeOf (Sum.inr (Sum.inl (Sum.inl GramDynInSym.word)))) :=
      ⟨fun j ↦ Fin.elim0 j, gramSubstTerm i gramChooseTerm gramWordTerm⟩
    have heq := P.eval_eq_const_of_activeUpdates_singleton rfl (gramMstaPartial rulesFn)
      (wordChooseState U p) ha e0 rfl
    have hevalSubst : GroundTerm.eval ((gramMstaPartial rulesFn).expand (wordChooseState U p))
        (gramSubstTerm i gramChooseTerm gramWordTerm) =
        (partialSubst (rulesFn i).lhs (rulesFn i).rhs p U).map (gramWordEquiv Γ).symm :=
      eval_gramSubstTerm_word rulesFn i U p
    constructor
    · intro h
      obtain ⟨hd, hval⟩ := h (Sum.inl GramDynInSym.word)
      rw [part_get_of_eq' hd heq] at hval
      dsimp only at hval
      have hv := congrFun hval nilArg
      rw [hevalSubst] at hv
      change (partialSubst (rulesFn i).lhs (rulesFn i).rhs p U).map (gramWordEquiv Γ).symm =
        Part.some ((gramWordEquiv Γ).symm V) at hv
      have hmem := Part.eq_some_iff.mp hv
      obtain ⟨W, hW, hWeq⟩ := (Part.mem_map_iff (gramWordEquiv Γ).symm).mp hmem
      rwa [← (gramWordEquiv Γ).symm.injective hWeq]
    · intro hV m
      cases m with
      | inr e => exact PEmpty.elim e
      | inl wi =>
        cases wi with
        | word =>
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq' _ heq]
          dsimp only
          funext x
          have hx : x = nilArg := funext fun j ↦ Fin.elim0 j
          subst hx
          rw [hevalSubst]
          change (partialSubst (rulesFn i).lhs (rulesFn i).rhs p U).map (gramWordEquiv Γ).symm =
            Part.some ((gramWordEquiv Γ).symm V)
          exact Part.eq_some_iff.mpr (Part.mem_map (gramWordEquiv Γ).symm hV)
  have hStep : ∀ U V : List Γ, A.WordStep U V ↔ G.Step U V := by
    intro U V
    rw [PartialGrammarEMA.wordStep_iff]
    constructor
    · rintro ⟨E, Φ, hΦ, hmem⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hΦ
      have hsa : IsSemialgebraicOn (gramMstaPartial rulesFn) (fun φ ↦ Sum.inr (Sum.inl φ))
          (fun _ ↦ rfl) (fun _ ↦ True) (ΦOf i) := ⟨singleRulePres i, fun _ _ ↦ rfl⟩
      obtain ⟨p, hp⟩ := exists_nat_choice_of_ext_step (gramMstaPartial rulesFn)
        (ΦOf i) hsa U V E hmem
      obtain ⟨P, S, _, hU, hV⟩ := (mem_partialSubst_iff _ _ _ _ _).mp ((hΦ_eval i U V p).mp hp)
      exact ⟨rulesFn i, List.getElem_mem i.isLt, P, S, hU, hV⟩
    · rintro ⟨r, hr, P, S, hU, hV⟩
      obtain ⟨idx, hidx, hrEq⟩ := List.mem_iff_getElem.mp hr
      refine ⟨extChoose P.length, ΦOf ⟨idx, hidx⟩,
        List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩, ?_⟩
      change wordToDyn V ∈ ΦOf ⟨idx, hidx⟩ (wordChooseState U P.length)
      rw [hΦ_eval, mem_partialSubst_iff]
      exact ⟨P, S, rfl, by simpa [rulesFn, hrEq] using hU, by simpa [rulesFn, hrEq] using hV⟩
  refine ⟨A, hStep, fun U V ↦ ?_⟩
  have hrel : A.WordStep = G.Step := funext fun U ↦ funext fun V ↦ propext (hStep U V)
  rw [PartialGrammarEMA.wordReaches_eq, Grammar.reaches_eq, hrel]

/-- Every single partial-grammar semialgebraic functional `Φ` induces either the empty relation
or the exact one-step relation of a single grammar rule `(u, v)`. -/
private theorem single_partial_functional_to_rule {Γ : Type u} {n : ℕ}
    (rules : Fin n → GrammarRule Γ)
    (Φ : Assignment (gramDom Γ) gramSvar.{u} →. Assignment (gramDom Γ) gramSdynAll.{u})
    (hsa : IsSemialgebraicOn (gramMstaPartial rules) (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) (fun _ ↦ True) Φ) :
    ∃ opt : Option (GrammarRule Γ),
      ∀ U V : List Γ,
        (∃ p : ℕ, wordToDyn V ∈ Φ (wordChooseState U p)) ↔
          ∃ r, opt = some r ∧ ∃ P S : List Γ, U = P ++ r.lhs ++ S ∧ V = P ++ r.rhs ++ S := by
  classical
  obtain ⟨pres, hpres⟩ := hsa
  let P := pres (Sum.inl GramDynInSym.word)
  have hΦ_iff : ∀ (U V : List Γ) (p : ℕ),
      wordToDyn V ∈ Φ (wordChooseState U p) ↔
        ∃ hd : (P.eval (gramMstaPartial rules) (wordChooseState U p)).Dom,
          (P.eval (gramMstaPartial rules) (wordChooseState U p)).get hd =
            constDType ((gramWordEquiv Γ).symm V) := by
    intro U V p
    rw [hpres (wordChooseState U p) trivial, mem_evalPresentationFamily_iff]
    constructor
    · intro h; exact h (Sum.inl GramDynInSym.word)
    · intro h m
      cases m with
      | inl wi => cases wi; exact h
      | inr e => exact PEmpty.elim e
  let testHasUndef : Fin P.numTests → Prop := fun i ↦
    match P.tests i with
    | ⟨⟨0, _⟩, _, _⟩ => False
    | ⟨⟨1, _⟩, lhs, rhs⟩ => gramTermNF rules lhs = .undef ∨ gramTermNF rules rhs = .undef
    | ⟨⟨2, _⟩, _, _⟩ => True
  let reqPrefixesOfTest : Fin P.numTests → List (List Γ) := fun i ↦
    match P.tests i with
    | ⟨⟨0, _⟩, _, _⟩ => []
    | ⟨⟨1, _⟩, lhs, rhs⟩ =>
        (match gramTermNF rules lhs with | .subst u _ => [u] | _ => []) ++
        (match gramTermNF rules rhs with | .subst u _ => [u] | _ => [])
    | ⟨⟨2, _⟩, _, _⟩ => []
  let allReqPrefixes : List (List Γ) :=
    (List.finRange P.numTests).flatMap reqPrefixesOfTest
  by_cases hUndef : ∃ i : Fin P.numTests, testHasUndef i
  · refine ⟨none, fun U V ↦ ?_⟩
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨p, hp⟩
    obtain ⟨⟨ha, _, _⟩, _⟩ := (hΦ_iff U V p).mp hp
    obtain ⟨i, hi⟩ := hUndef
    have ⟨hdL, hdR⟩ := ha i
    rw [eval_gramTermNF_partial] at hdL hdR
    revert hi hdL hdR
    rcases hti : P.tests i with ⟨⟨ℓ, hℓ⟩, lhs, rhs⟩
    rcases ℓ with _ | _ | _ | k
    · intro hi; simp [testHasUndef, hti] at hi
    · intro hi hdL hdR
      simp only [testHasUndef, hti] at hi
      rcases hi with hL | hR
      · rw [hL] at hdL; exact hdL
      · rw [hR] at hdR; exact hdR
    · intro _ hdL; exact PEmpty.elim (gramTermNF rules lhs)
    · omega
  · push Not at hUndef
    have hTestsDef_iff : ∀ (U : List Γ) (p : ℕ),
        P.TestsDefined (gramMstaPartial rules) (wordChooseState U p) ↔
          ∀ u ∈ allReqPrefixes, MatchesAt u p U := by
      intro U p
      constructor
      · intro ha u hu
        simp only [allReqPrefixes, List.mem_flatMap] at hu
        obtain ⟨i, _, hui⟩ := hu
        have ⟨hdL, hdR⟩ := ha i
        rw [eval_gramTermNF_partial] at hdL hdR
        revert hui hdL hdR
        rcases hti : P.tests i with ⟨⟨ℓ, hℓ⟩, lhs, rhs⟩
        rcases ℓ with _ | _ | _ | k
        · intro hui; simp [reqPrefixesOfTest, hti] at hui
        · intro hui hdL hdR
          simp only [reqPrefixesOfTest, hti, List.mem_append] at hui
          rcases hui with hL | hR
          · cases hnf : gramTermNF rules lhs with
            | idWord => simp [hnf] at hL
            | undef => simp [hnf] at hL
            | subst u' v' =>
              simp only [hnf, List.mem_singleton] at hL
              subst hL
              change ((gramTermNF rules lhs).eval p U).Dom at hdL
              rw [hnf] at hdL
              exact hdL
          · cases hnf : gramTermNF rules rhs with
            | idWord => simp [hnf] at hR
            | undef => simp [hnf] at hR
            | subst u' v' =>
              simp only [hnf, List.mem_singleton] at hR
              subst hR
              change ((gramTermNF rules rhs).eval p U).Dom at hdR
              rw [hnf] at hdR
              exact hdR
        · intro hui; simp [reqPrefixesOfTest, hti] at hui
        · omega
      · intro hall i
        have hno := hUndef i
        rw [eval_gramTermNF_partial, eval_gramTermNF_partial]
        have hmem : ∀ u ∈ reqPrefixesOfTest i, MatchesAt u p U := fun u hu ↦
          hall u (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hu⟩)
        revert hno hmem
        rcases hti : P.tests i with ⟨⟨ℓ, hℓ⟩, lhs, rhs⟩
        rcases ℓ with _ | _ | _ | k
        · intro _ _; exact ⟨trivial, trivial⟩
        · intro hno hmem
          have hno' : gramTermNF rules lhs ≠ .undef ∧ gramTermNF rules rhs ≠ .undef := by
            simpa [testHasUndef, hti] using hno
          constructor
          · cases hnf : gramTermNF rules lhs with
            | idWord => trivial
            | undef => exact absurd hnf hno'.1
            | subst u' v' =>
              exact hmem u' (by simp [reqPrefixesOfTest, hti, hnf])
          · cases hnf : gramTermNF rules rhs with
            | idWord => trivial
            | undef => exact absurd hnf hno'.2
            | subst u' v' =>
              exact hmem u' (by simp [reqPrefixesOfTest, hti, hnf])
        · intro hno _; simp [testHasUndef, hti] at hno
        · omega
    let testConst : TestPair (gramFullSig.{u} n) → Bool := fun ti ↦
      match ti with
      | ⟨⟨0, _⟩, _, _⟩ => true
      | ⟨⟨1, _⟩, lhs, rhs⟩ => partialTermNFEqConst (gramTermNF rules lhs) (gramTermNF rules rhs)
      | ⟨⟨2, _⟩, _, _⟩ => false
    let bConst : Fin P.numTests → Bool := fun i ↦ testConst (P.tests i)
    have htv_const : ∀ (U : List Γ) (p : ℕ)
        (ha : P.TestsDefined (gramMstaPartial rules) (wordChooseState U p)),
        P.testVec (gramMstaPartial rules) (wordChooseState U p) ha = bConst := by
      intro U p ha
      funext i
      have hge : ∀ {α : Type u} {a b : Part α} (ha : a.Dom) (hb : b.Dom),
          a = b → a.get ha = b.get hb := fun _ _ h ↦ by subst h; rfl
      have hpair : ∀ (ti : TestPair (gramFullSig.{u} n))
          (hdL : (GroundTerm.eval
            ((gramMstaPartial rules).expand (wordChooseState U p)) ti.lhs).Dom)
          (hdR : (GroundTerm.eval
            ((gramMstaPartial rules).expand (wordChooseState U p)) ti.rhs).Dom),
          decide ((GroundTerm.eval
              ((gramMstaPartial rules).expand (wordChooseState U p)) ti.lhs).get hdL =
            (GroundTerm.eval
              ((gramMstaPartial rules).expand (wordChooseState U p)) ti.rhs).get hdR) =
          testConst ti := by
        rintro ⟨⟨ℓ, hℓ⟩, lhs, rhs⟩ hdL hdR
        rcases ℓ with _ | _ | _ | k
        · have hL := hge hdL trivial (eval_gramTermNF_partial rules U p lhs)
          have hR := hge hdR trivial (eval_gramTermNF_partial rules U p rhs)
          rw [hL, hR]
          change @decide ((gramNatEquiv Γ).symm p = (gramNatEquiv Γ).symm p) _ = true
          simp
        · have hdL' : ((gramTermNF rules lhs).eval p U).Dom := by
            have := eval_gramTermNF_partial rules U p lhs
            rw [this] at hdL; exact hdL
          have hdR' : ((gramTermNF rules rhs).eval p U).Dom := by
            have := eval_gramTermNF_partial rules U p rhs
            rw [this] at hdR; exact hdR
          have hL : (GroundTerm.eval ((gramMstaPartial rules).expand (wordChooseState U p)) lhs).get
              hdL = (gramWordEquiv Γ).symm (((gramTermNF rules lhs).eval p U).get hdL') :=
            hge hdL hdL' (eval_gramTermNF_partial rules U p lhs)
          have hR : (GroundTerm.eval ((gramMstaPartial rules).expand (wordChooseState U p)) rhs).get
              hdR = (gramWordEquiv Γ).symm (((gramTermNF rules rhs).eval p U).get hdR') :=
            hge hdR hdR' (eval_gramTermNF_partial rules U p rhs)
          rw [hL, hR, (gramWordEquiv Γ).symm.injective.eq_iff]
          have hiff :=
            partialTermNF_eq_const (gramTermNF rules lhs) (gramTermNF rules rhs) hdL' hdR'
          change @decide _ (Classical.propDecidable _) =
            partialTermNFEqConst (gramTermNF rules lhs) (gramTermNF rules rhs)
          cases hb : partialTermNFEqConst (gramTermNF rules lhs) (gramTermNF rules rhs) with
          | true => exact @decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hb)
          | false =>
            exact @decide_eq_false _ (Classical.propDecidable _) fun heq ↦ by
              have := hiff.mp heq
              rw [hb] at this
              exact Bool.noConfusion this
        · exact PEmpty.elim (gramTermNF rules lhs)
        · omega
      exact hpair (P.tests i) (ha i).1 (ha i).2
    set Uact := P.updates bConst
    by_cases hcard : 1 < Uact.card
    · refine ⟨none, fun U V ↦ ?_⟩
      simp only [reduceCtorEq, false_and, exists_false, iff_false]
      rintro ⟨p, hp⟩
      obtain ⟨⟨ha, hb, hc⟩, _⟩ := (hΦ_iff U V p).mp hp
      have hsub := (P.argsInjective_of_arity_zero rfl (gramMstaPartial rules)
        (wordChooseState U p) ha hb).mp hc
      have hle : Uact.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        apply hsub e₁ _ e₂ _
        · rwa [SemialgebraicPresentation.activeUpdates_eq_updates, htv_const]
        · rwa [SemialgebraicPresentation.activeUpdates_eq_updates, htv_const]
      omega
    · have hle1 : Uact.card ≤ 1 := Nat.le_of_not_lt hcard
      let effNF : PartialTermNF Γ :=
        match Uact.toList with
        | [] => .idWord
        | e :: _ => gramTermNF rules e.val
      have hEvalOnDef : ∀ (U V : List Γ) (p : ℕ),
          wordToDyn V ∈ Φ (wordChooseState U p) ↔
            (∀ u ∈ allReqPrefixes, MatchesAt u p U) ∧ V ∈ effNF.eval p U := by
        intro U V p
        rw [hΦ_iff U V p]
        cases hUl : Uact.toList with
        | nil =>
          have hemp : Uact = ∅ := Finset.toList_eq_nil.mp hUl
          constructor
          · rintro ⟨hd, hval⟩
            have ha := hd.1
            refine ⟨(hTestsDef_iff U p).mp ha, ?_⟩
            have hactE : P.activeUpdates (gramMstaPartial rules) (wordChooseState U p) ha = ∅ := by
              rw [SemialgebraicPresentation.activeUpdates_eq_updates, htv_const]; exact hemp
            have he := P.eval_eq_self_of_activeUpdates_empty (gramMstaPartial rules)
              (wordChooseState U p) ha hactE
            rw [part_get_of_eq' hd he] at hval
            have hv := (gramWordEquiv Γ).symm.injective (Part.some_injective (congrFun hval nilArg))
            simp [effNF, hUl, hv]
          · rintro ⟨hreq, hV⟩
            have ha := (hTestsDef_iff U p).mpr hreq
            have hactE : P.activeUpdates (gramMstaPartial rules) (wordChooseState U p) ha = ∅ := by
              rw [SemialgebraicPresentation.activeUpdates_eq_updates, htv_const]; exact hemp
            have he := P.eval_eq_self_of_activeUpdates_empty (gramMstaPartial rules)
              (wordChooseState U p) ha hactE
            have hVU : V = U := by simpa [effNF, hUl] using hV
            subst hVU
            refine ⟨by rw [he]; trivial, ?_⟩
            rw [part_get_of_eq' _ he]
            rfl
        | cons e rest =>
          have heU : e ∈ Uact := Finset.mem_toList.mp (by rw [hUl]; exact List.mem_cons_self)
          have hsing : Uact = {e} := by
            ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx ↦ Finset.card_le_one.mp hle1 x hx e heU, fun hx ↦ hx ▸ heU⟩
          constructor
          · rintro ⟨hd, hval⟩
            have ha := hd.1
            refine ⟨(hTestsDef_iff U p).mp ha, ?_⟩
            have hactS : P.activeUpdates (gramMstaPartial rules) (wordChooseState U p) ha =
                {e} := by
              rw [SemialgebraicPresentation.activeUpdates_eq_updates, htv_const]; exact hsing
            have he := P.eval_eq_const_of_activeUpdates_singleton rfl (gramMstaPartial rules)
              (wordChooseState U p) ha e hactS
            rw [part_get_of_eq' hd he] at hval
            have hv := congrFun hval nilArg
            rw [eval_gramTermNF_partial] at hv
            have hmem := Part.eq_some_iff.mp hv
            obtain ⟨W, hW, hWeq⟩ := (Part.mem_map_iff (gramWordEquiv Γ).symm).mp hmem
            have hWV := (gramWordEquiv Γ).symm.injective hWeq
            simpa [effNF, hUl, hWV] using hW
          · rintro ⟨hreq, hV⟩
            have ha := (hTestsDef_iff U p).mpr hreq
            have hactS : P.activeUpdates (gramMstaPartial rules) (wordChooseState U p) ha =
                {e} := by
              rw [SemialgebraicPresentation.activeUpdates_eq_updates, htv_const]; exact hsing
            have he := P.eval_eq_const_of_activeUpdates_singleton rfl (gramMstaPartial rules)
              (wordChooseState U p) ha e hactS
            refine ⟨by rw [he]; trivial, ?_⟩
            rw [part_get_of_eq' _ he]
            funext x
            have hx : x = nilArg := funext fun j ↦ Fin.elim0 j
            subst hx
            rw [eval_gramTermNF_partial]
            have hV' : V ∈ (gramTermNF rules e.val).eval p U := by simpa [effNF, hUl] using hV
            exact Part.eq_some_iff.mpr (Part.mem_map (gramWordEquiv Γ).symm hV')
      rcases common_matchesAt_dichotomy allReqPrefixes with hEmpty | hNever | ⟨umax, hmax⟩
      · cases hEff : effNF with
        | undef =>
          refine ⟨none, fun U V ↦ ?_⟩
          simp [hEvalOnDef, hEff]
        | idWord =>
          refine ⟨some ⟨[], []⟩, fun U V ↦ ?_⟩
          simp only [hEvalOnDef, hEmpty, List.not_mem_nil, false_implies, implies_true, true_and,
            hEff, PartialTermNF.eval_idWord, Part.mem_some_iff, Option.some.injEq, exists_eq_left']
          constructor
          · rintro ⟨_, hVU⟩; exact ⟨[], U, rfl, by simpa using hVU⟩
          · rintro ⟨P, S, hU, hV⟩; exact ⟨0, by simpa [hU] using hV⟩
        | subst u₀ v₀ =>
          refine ⟨some ⟨u₀, v₀⟩, fun U V ↦ ?_⟩
          simp only [hEvalOnDef, hEmpty, List.not_mem_nil, false_implies, implies_true, true_and,
            hEff, PartialTermNF.eval_subst, mem_partialSubst_iff, Option.some.injEq,
            exists_eq_left']
          constructor
          · rintro ⟨p, P, S, _, hU, hV⟩; exact ⟨P, S, hU, hV⟩
          · rintro ⟨P, S, hU, hV⟩; exact ⟨P.length, P, S, rfl, hU, hV⟩
      · refine ⟨none, fun U V ↦ ?_⟩
        simp only [hEvalOnDef, reduceCtorEq, false_and, exists_false, iff_false]
        rintro ⟨p, hreq, _⟩
        exact hNever p U hreq
      · cases hEff : effNF with
        | undef =>
          refine ⟨none, fun U V ↦ ?_⟩
          simp [hEvalOnDef, hEff]
        | idWord =>
          refine ⟨some ⟨umax, umax⟩, fun U V ↦ ?_⟩
          simp only [hEvalOnDef, hmax, hEff, PartialTermNF.eval_idWord, Part.mem_some_iff,
            Option.some.injEq, exists_eq_left']
          constructor
          · rintro ⟨p, ⟨P, S, _, hU⟩, hVU⟩; exact ⟨P, S, hU, hVU.trans hU⟩
          · rintro ⟨P, S, hU, hV⟩; exact ⟨P.length, ⟨P, S, rfl, hU⟩, hV.trans hU.symm⟩
        | subst u₀ v₀ =>
          by_cases h₁ : ∃ r : List Γ, umax = u₀ ++ r
          · set r := h₁.choose
            have hr : umax = u₀ ++ r := h₁.choose_spec
            refine ⟨some ⟨umax, v₀ ++ r⟩, fun U V ↦ ?_⟩
            simp only [hEvalOnDef, hmax, hEff, PartialTermNF.eval_subst, mem_partialSubst_iff,
              Option.some.injEq, exists_eq_left']
            constructor
            · rintro ⟨p, ⟨P₁, S₁, hP₁, hU₁⟩, ⟨P₂, S₂, hP₂, hU₂, hV⟩⟩
              have hU : P₁ ++ (u₀ ++ (r ++ S₁)) = P₂ ++ (u₀ ++ S₂) := by
                simpa [hr, List.append_assoc] using hU₁.symm.trans hU₂
              obtain ⟨rfl, htail⟩ := List.append_inj hU (hP₁.trans hP₂.symm)
              have hS₂ : r ++ S₁ = S₂ := List.append_cancel_left htail
              exact ⟨P₁, S₁, hU₁, by simpa [hS₂, List.append_assoc] using hV⟩
            · rintro ⟨P, S, hU, hV⟩
              refine ⟨P.length, ⟨P, S, rfl, hU⟩, P, r ++ S, rfl, ?_, ?_⟩
              · simpa [hr, List.append_assoc] using hU
              · simpa [List.append_assoc] using hV
          · by_cases h₂ : ∃ r : List Γ, u₀ = umax ++ r
            · set r := h₂.choose
              have hr : u₀ = umax ++ r := h₂.choose_spec
              refine ⟨some ⟨u₀, v₀⟩, fun U V ↦ ?_⟩
              simp only [hEvalOnDef, hmax, hEff, PartialTermNF.eval_subst, mem_partialSubst_iff,
                Option.some.injEq, exists_eq_left']
              constructor
              · rintro ⟨p, _, P, S, _, hU, hV⟩; exact ⟨P, S, hU, hV⟩
              · rintro ⟨P, S, hU, hV⟩
                refine ⟨P.length, ⟨P, r ++ S, rfl, ?_⟩, P, S, rfl, hU, hV⟩
                simpa [hr, List.append_assoc] using hU
            · refine ⟨none, fun U V ↦ ?_⟩
              simp only [hEvalOnDef, hmax, hEff, PartialTermNF.eval_subst, mem_partialSubst_iff,
                reduceCtorEq, false_and, exists_false, iff_false]
              rintro ⟨p, hm₁, P, S, hP, hU, _⟩
              have hm₂ : MatchesAt u₀ p U := ⟨P, S, hP, hU⟩
              rcases matchesAt_prefix_comparable hm₁ hm₂ with ⟨r, hr⟩ | ⟨r, hr⟩
              · exact h₂ ⟨r, hr.symm⟩
              · exact h₁ ⟨r, hr.symm⟩

/-- Converse representation theorem for repaired partial `subst_i` (Section 7):
every `PartialGrammarEMA` corresponds **literally** to a finite grammar `G : Grammar Γ` at BOTH
the one-step transition level (`A.WordStep U V ↔ G.Step U V`) and the reachability level
(`A.WordReaches U V ↔ G.Reaches U V`). -/
theorem partialGrammarEMA_to_grammar {Γ : Type u} [Fintype Γ] (A : PartialGrammarEMA Γ) :
    ∃ G : Grammar Γ,
      (∀ U V : List Γ, A.WordStep U V ↔ G.Step U V) ∧
      (∀ U V : List Γ, A.WordReaches U V ↔ G.Reaches U V) := by
  classical
  have hlist : ∀ (L : List (Assignment (gramDom Γ) gramSvar.{u} →.
        Assignment (gramDom Γ) gramSdynAll.{u})),
      (∀ Φ ∈ L, Φ ∈ A.stepFuns) →
      ∃ rs : List (GrammarRule Γ),
        ∀ U V : List Γ,
          (∃ Φ ∈ L, ∃ p : ℕ, wordToDyn V ∈ Φ (wordChooseState U p)) ↔
            ∃ r ∈ rs, ∃ P S : List Γ, U = P ++ r.lhs ++ S ∧ V = P ++ r.rhs ++ S := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], by simp⟩
    | cons Φ tl ih =>
      intro hL
      have hΦ := hL Φ List.mem_cons_self
      obtain ⟨opt, hopt⟩ := single_partial_functional_to_rule A.rules Φ
        (A.stepFuns_semialgebraic Φ hΦ)
      obtain ⟨rs, hrs⟩ := ih (fun Ψ hΨ ↦ hL Ψ (List.mem_cons_of_mem Φ hΨ))
      refine ⟨opt.toList ++ rs, fun U V ↦ ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp, List.mem_append, Option.mem_toList]
      rw [hopt U V, hrs U V]
      constructor
      · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
        · exact ⟨r, Or.inl hr, h⟩
        · exact ⟨r, Or.inr hr, h⟩
      · rintro ⟨r, hr | hr, h⟩
        · exact Or.inl ⟨r, hr, h⟩
        · exact Or.inr ⟨r, hr, h⟩
  obtain ⟨rs, hrs⟩ := hlist A.stepFuns (fun _ h ↦ h)
  let G : Grammar Γ := ⟨rs⟩
  have hStep : ∀ U V : List Γ, A.WordStep U V ↔ G.Step U V := by
    intro U V
    rw [Grammar.step_iff, ← hrs U V, PartialGrammarEMA.wordStep_iff]
    constructor
    · rintro ⟨E, Φ, hΦ, hmem⟩
      obtain ⟨p, hp⟩ := exists_nat_choice_of_ext_step (gramMstaPartial A.rules) Φ
        (A.stepFuns_semialgebraic Φ hΦ) U V E hmem
      exact ⟨Φ, hΦ, p, hp⟩
    · rintro ⟨Φ, hΦ, p, hp⟩
      exact ⟨extChoose p, Φ, hΦ, hp⟩
  refine ⟨G, hStep, fun U V ↦ ?_⟩
  have hrel : A.WordStep = G.Step := funext fun U ↦ funext fun V ↦ propext (hStep U V)
  rw [PartialGrammarEMA.wordReaches_eq, Grammar.reaches_eq, hrel]

end Papers.arxiv_1001_2160
