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

public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.APReduction
public import Papers.arxiv_1001_4987.Relations
public import Papers.arxiv_1001_4987.HypergraphReductions
public import Papers.arxiv_1001_4987.PropFifteen
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import Papers.arxiv_1001_4987.SimEqOrNand
import Papers.arxiv_1001_4987.PropSixGadgets
import Papers.arxiv_1001_4987.PropSix
import Papers.arxiv_1001_4987.Trichotomy
import Papers.arxiv_1001_4987.UnboundedIM
import Papers.arxiv_1001_4987.UnboundedComplexity

/-!
# Bounded-degree complexity classification (Theorem 16)

This module proves **Theorem 16** (`theorem:complexity`, `dyer.tex:953-993`), giving the complete
approximation-complexity classification of `#CSP_d(Γ ∪ Γ_pin)` for every finite Boolean constraint
language `Γ` and degree bound `d ≥ 3`.

## Main results

* `Papers.arxiv_1001_4987.theorem_complexity` (Theorem 16)
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Lifting `RelDSimulatesEq` and `PairDSimulatesEq` to arbitrary languages -/

private theorem dSimulatesEq_mono {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : DSimulatesEq d₁ arity sem) :
    DSimulatesEq d₂ arity sem := by
  intro k hk
  obtain ⟨ℓ, hℓ, F, m, hm, hwf, hlt, hdeg, hport, hsupp, h0, h1⟩ := h k hk
  exact ⟨ℓ, hℓ, F, m, hm, hwf, hlt, fun v => (hdeg v).trans hle,
    fun i hi => (hport i hi).trans (Nat.sub_le_sub_right hle 1), hsupp, h0, h1⟩

private theorem dSimulatesEq_of_rel {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {d : ℕ} (r₀ : Rel) (h : RelDSimulatesEq d (langRel arity sem r₀)) :
    DSimulatesEq d arity sem := by
  intro k hk
  obtain ⟨ℓ, hℓ, F, m, hm, hwf, hlt, hdeg, hport, hsupp, h0, h1⟩ := h k hk
  let liftRel : WithPins Unit → WithPins Rel
    | .base () => .base r₀
    | .pinZero => .pinZero
    | .pinOne => .pinOne
  let F' : CSP (WithPins Rel) ℕ := F.map fun c => ⟨liftRel c.rel, c.scope⟩
  have hF'_vars : F'.vars = F.vars := by
    have hgen : ∀ l : CSP (WithPins Unit) ℕ,
        CSP.vars (l.map fun c => (⟨liftRel c.rel, c.scope⟩ : Constraint (WithPins Rel) ℕ)) =
          l.vars := by
      intro l; induction l with
      | nil => simp [CSP.vars]
      | cons c tl ih =>
        simp only [CSP.vars, List.map_cons, List.flatMap_cons] at ih ⊢
        rw [ih]
    exact hgen F
  have hF'_wf : F'.WellFormed (withPinsArity arity) := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0' := hwf c₀ hc₀
    cases hc_rel : c₀.rel with
    | base u => cases u; simpa [liftRel, hc_rel] using h0'
    | pinZero => simpa [liftRel, hc_rel] using h0'
    | pinOne => simpa [liftRel, hc_rel] using h0'
  have hF'_eval : ∀ σ : ℕ → Bool,
      F'.eval (withPinsSem sem) σ = true ↔
        F.eval (withPinsSem (singleSem (langRel arity sem r₀))) σ = true := by
    intro σ
    simp only [F', CSP.eval, List.all_map, List.all_eq_true, Function.comp_apply]
    refine forall_congr' fun c => imp_congr_right fun hc => ?_
    have h0' := hwf c hc
    cases hrel : c.rel with
    | pinZero =>
      simp only [Constraint.eval, hrel, liftRel]
      cases hsc : c.scope.map σ with
      | nil => rfl
      | cons b tl => cases b <;> cases tl <;> rfl
    | pinOne =>
      simp only [Constraint.eval, hrel, liftRel]
      cases hsc : c.scope.map σ with
      | nil => rfl
      | cons b tl => cases b <;> cases tl <;> rfl
    | base u =>
      cases u
      have hlen : c.scope.length = arity r₀ := by simpa [hrel] using h0'
      have hlen' : (c.scope.map σ).length = arity r₀ := by simp [hlen]
      simp only [Constraint.eval, hrel, liftRel, withPinsSem_base,
        singleSem_of_length _ () hlen', decide_eq_true_eq, mem_langRel]
      have hof : List.ofFn (fun i : Fin (arity r₀) =>
          (c.scope.map σ)[i.val]'(by simp [hlen])) = c.scope.map σ :=
        List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
      rw [hof]
  refine ⟨ℓ, hℓ, F', m, hm, hF'_wf, by simpa [hF'_vars] using hlt,
    fun v => by simpa [hF'_vars] using hdeg v, by simpa [hF'_vars] using hport,
    fun σ hσ => hsupp σ ((hF'_eval _).mp hσ), ?_, ?_⟩
  · convert h0 using 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF'_eval]
  · convert h1 using 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF'_eval]

private theorem dSimulatesEq_of_pair {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {d : ℕ} (r₁ r₂ : Rel)
    (h : PairDSimulatesEq d (langRel arity sem r₁) (langRel arity sem r₂)) :
    DSimulatesEq d arity sem := by
  intro k hk
  obtain ⟨ℓ, hℓ, F, m, hm, hwf, hlt, hdeg, hport, hsupp, h0, h1⟩ := h k hk
  let liftRel : WithPins Bool → WithPins Rel
    | .base false => .base r₁
    | .base true => .base r₂
    | .pinZero => .pinZero
    | .pinOne => .pinOne
  let F' : CSP (WithPins Rel) ℕ := F.map fun c => ⟨liftRel c.rel, c.scope⟩
  have hF'_vars : F'.vars = F.vars := by
    have hgen : ∀ l : CSP (WithPins Bool) ℕ,
        CSP.vars (l.map fun c => (⟨liftRel c.rel, c.scope⟩ : Constraint (WithPins Rel) ℕ)) =
          l.vars := by
      intro l; induction l with
      | nil => simp [CSP.vars]
      | cons c tl ih =>
        simp only [CSP.vars, List.map_cons, List.flatMap_cons] at ih ⊢
        rw [ih]
    exact hgen F
  have hF'_wf : F'.WellFormed (withPinsArity arity) := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0' := hwf c₀ hc₀
    cases hc_rel : c₀.rel with
    | base b => cases b <;> simpa [liftRel, hc_rel] using h0'
    | pinZero => simpa [liftRel, hc_rel] using h0'
    | pinOne => simpa [liftRel, hc_rel] using h0'
  have hF'_eval : ∀ σ : ℕ → Bool,
      F'.eval (withPinsSem sem) σ = true ↔
        F.eval (withPinsSem (pairSem (langRel arity sem r₁) (langRel arity sem r₂))) σ = true := by
    intro σ
    simp only [F', CSP.eval, List.all_map, List.all_eq_true, Function.comp_apply]
    refine forall_congr' fun c => imp_congr_right fun hc => ?_
    have h0' := hwf c hc
    cases hrel : c.rel with
    | pinZero =>
      simp only [Constraint.eval, hrel, liftRel]
      cases hsc : c.scope.map σ with
      | nil => rfl
      | cons b tl => cases b <;> cases tl <;> rfl
    | pinOne =>
      simp only [Constraint.eval, hrel, liftRel]
      cases hsc : c.scope.map σ with
      | nil => rfl
      | cons b tl => cases b <;> cases tl <;> rfl
    | base b =>
      cases b
      · have hlen : c.scope.length = arity r₁ := by simpa [hrel] using h0'
        have hlen' : (c.scope.map σ).length = arity r₁ := by simp [hlen]
        simp only [Constraint.eval, hrel, liftRel, withPinsSem_base, pairSem_false,
          singleSem_of_length _ () hlen', decide_eq_true_eq, mem_langRel]
        have hof : List.ofFn (fun i : Fin (arity r₁) =>
            (c.scope.map σ)[i.val]'(by simp [hlen])) = c.scope.map σ :=
          List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
        rw [hof]
      · have hlen : c.scope.length = arity r₂ := by simpa [hrel] using h0'
        have hlen' : (c.scope.map σ).length = arity r₂ := by simp [hlen]
        simp only [Constraint.eval, hrel, liftRel, withPinsSem_base, pairSem_true,
          singleSem_of_length _ () hlen', decide_eq_true_eq, mem_langRel]
        have hof : List.ofFn (fun i : Fin (arity r₂) =>
            (c.scope.map σ)[i.val]'(by simp [hlen])) = c.scope.map σ :=
          List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
        rw [hof]
  refine ⟨ℓ, hℓ, F', m, hm, hF'_wf, by simpa [hF'_vars] using hlt,
    fun v => by simpa [hF'_vars] using hdeg v, by simpa [hF'_vars] using hport,
    fun σ hσ => hsupp σ ((hF'_eval _).mp hσ), ?_, ?_⟩
  · convert h0 using 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF'_eval]
  · convert h1 using 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF'_eval]

private theorem ppPReducible_rOr_of_isORConj_not_isNANDConj {r : ℕ} {R : BoolRel r}
    (hOR : IsORConj R) (hnNAND : ¬ IsNANDConj R) : PPPReducible rOr R := by
  have hne : R.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnNAND (hemp ▸ ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalNAND_iff]⟩)
  have hw2 : 2 ≤ relWidth R := two_le_relWidth_of_isORConj_not_isNANDConj hOR hnNAND
  obtain ⟨f, P0, P1, hdisj1, hdisj2, hcov, hsp⟩ := exists_orConj_orK_pinning hne hOR le_rfl hw2
  refine ppPReducible_of_normalForm ⟨f, P0.image (·, false) ∪ P1.image (·, true), fun a => ?_⟩
  rw [show rOr = rOrK 2 from rOrK_two.symm, hsp a]
  constructor
  · intro hm
    refine ⟨fun k => if h : ∃ i, f i = k then a (Classical.choose h)
        else if k ∈ P1 then true else false, hm, fun i => ?_, fun jc hjc => ?_⟩
    · have hex : ∃ i' : Fin 2, f i' = f i := ⟨i, rfl⟩
      have hch : Classical.choose hex = i := f.injective (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hch]
    · rcases Finset.mem_union.mp hjc with h0 | h1
      · obtain ⟨k, hk0, rfl⟩ := Finset.mem_image.mp h0
        have hnot_img : ¬ ∃ i, f i = k := fun ⟨i, hi⟩ =>
          Finset.disjoint_left.mp hdisj1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
            (Finset.mem_union_left _ hk0)
        have hnot1 : k ∉ P1 := Finset.disjoint_left.mp hdisj2 hk0
        simp [hnot_img, hnot1]
      · obtain ⟨k, hk1, rfl⟩ := Finset.mem_image.mp h1
        have hnot_img : ¬ ∃ i, f i = k := fun ⟨i, hi⟩ =>
          Finset.disjoint_left.mp hdisj1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
            (Finset.mem_union_right _ hk1)
        simp [hnot_img, hk1]
  · rintro ⟨b, hb, hbf, hbp⟩
    have hb_eq : b = fun k => if h : ∃ i, f i = k then a (Classical.choose h)
        else if k ∈ P1 then true else false := by
      funext k
      by_cases hex : ∃ i, f i = k
      · have hch := Classical.choose_spec hex
        simp only [hex, ↓reduceDIte]
        conv_lhs => rw [← hch]
        exact hbf _
      · simp only [hex, ↓reduceDIte]
        rcases hcov k with himg | hk0 | hk1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact absurd ⟨i, rfl⟩ hex
        · have hnot1 : k ∉ P1 := Finset.disjoint_left.mp hdisj2 hk0
          simp only [hnot1, ↓reduceIte]
          exact hbp (k, false) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk0, rfl⟩))
        · simp only [hk1, ↓reduceIte]
          exact hbp (k, true) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk1, rfl⟩))
    exact hb_eq ▸ hb

private theorem ppPReducible_rNand_of_isNANDConj_not_isORConj {r : ℕ} {R : BoolRel r}
    (hNAND : IsNANDConj R) (hnOR : ¬ IsORConj R) : PPPReducible rNand R := by
  have hOR' : IsORConj (bwComp R) := isORConj_bwComp_iff.mpr hNAND
  have hnNAND' : ¬ IsNANDConj (bwComp R) := fun h =>
    hnOR (by simpa [bwComp_bwComp] using isORConj_bwComp_iff.mpr h)
  have hppp := ppPReducible_rOr_of_isORConj_not_isNANDConj hOR' hnNAND'
  have hcomp := PPPReducible.bwComp hppp
  have hrOr_comp : bwComp rOr = rNand := by
    ext a
    simp only [mem_bwComp, mem_rOr, mem_rNand]
    cases a 0 <;> cases a 1 <;> simp
  simpa [hrOr_comp, bwComp_bwComp] using hcomp

private theorem numCSPd_withPins_le_AP_numCSP_aux {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (d : ℕ) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    APReducible (encDeclaredCSP (encWithPins encRel)) (encDeclaredCSP (encWithPins encRel))
      (numCSPd d (withPinsArity arity) (withPinsSem sem))
      (numCSP (withPinsArity arity) (withPinsSem sem)) := by
  classical
  cases nonempty_fintype Rel
  let invalid : DeclaredCSP (WithPins Rel) := ⟨0, [⟨.pinZero, [0]⟩]⟩
  have hinvalid : ¬ ValidCSP (withPinsArity arity) invalid := fun h => by
    have h0 := h.2 0 (by simp [invalid, CSP.vars])
    change 0 < 0 at h0; omega
  let red (I : DeclaredCSP (WithPins Rel)) : DeclaredCSP (WithPins Rel) :=
    if decide (ValidCSPd (withPinsArity arity) d I) then I else invalid
  have hred_poly : ComputableInPolyTime red (encDeclaredCSP (encWithPins encRel))
      (encDeclaredCSP (encWithPins encRel)) :=
    (computableInPolyTime_validCSPd (encWithPins encRel) (withPinsArity arity) d).ite'
      ComputableInPolyTime.id' (.const invalid)
  refine APReducible.of_exact_mul red (fun _ => 1) hred_poly (.const 1) (fun _ => le_rfl)
    (fun I => ?_) (hasPolyBitLength_numCSPd (encWithPins encRel) d (withPinsArity arity)
      (withPinsSem sem))
  rw [one_mul]
  by_cases hv : ValidCSPd (withPinsArity arity) d I
  · simp only [red, decide_eq_true hv, ↓reduceIte, numCSPd_of_valid hv, numCSP_of_valid hv.1]
  · simp only [red, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte, numCSPd_of_not_valid hv,
      numCSP_of_not_valid hinvalid]

/-! ### Theorem 16 (`theorem:complexity`, `dyer.tex:953-993`) -/

/-- **Theorem 16** (`theorem:complexity`, `dyer.tex:953-993`): complete approximation-complexity
classification of `#CSP_d(Γ ∪ Γ_pin)` for every finite Boolean constraint language `Γ` and every
degree bound `d ≥ 3`. -/
theorem theorem_complexity {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    {d : ℕ} (hd : 3 ≤ d) :
    ((∀ r : Rel, IsAffine (langRel arity sem r)) →
      numCSPd d (withPinsArity arity) (withPinsSem sem) ∈
        FP (encDeclaredCSP (encWithPins encRel))) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (∀ r : Rel, IsIMConj (langRel arity sem r)) →
      APEquiv (encDeclaredCSP (encWithPins encRel)) encBipartite
        (numCSPd d (withPinsArity arity) (withPinsSem sem)) numBIS) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (¬ ∀ r : Rel, IsIMConj (langRel arity sem r)) →
      ((∀ r : Rel, IsORConj (langRel arity sem r)) ∨
        (∀ r : Rel, IsNANDConj (langRel arity sem r))) →
      APReducible encHypergraph (encDeclaredCSP (encWithPins encRel))
        (numWHISd (langMaxWidth arity sem) d)
        (numCSPd d (withPinsArity arity) (withPinsSem sem)) ∧
      APReducible (encDeclaredCSP (encWithPins encRel)) encHypergraph
        (numCSPd d (withPinsArity arity) (withPinsSem sem))
        (numWHISd (langMaxWidth arity sem) (langMaxVarOcc arity sem * d))) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (¬ ∀ r : Rel, IsIMConj (langRel arity sem r)) →
      (¬ ∀ r : Rel, IsORConj (langRel arity sem r)) →
      (¬ ∀ r : Rel, IsNANDConj (langRel arity sem r)) →
      APEquiv (encDeclaredCSP (encWithPins encRel)) encCNF
        (numCSPd d (withPinsArity arity) (withPinsSem sem)) SharpSAT) := by
  classical
  cases nonempty_fintype Rel
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: every `R ∈ Γ` is affine → `#CSP_d(Γ ∪ Γ_pin) ∈ FP`.
    intro hAff
    exact affine_numCSPd_mem_FP (encWithPins encRel) (withPinsArity arity) (withPinsSem sem) d
      (withPins_isAffine hAff)
  · -- Case 2: non-affine `Γ ⊆ IM-conj` → `#CSP_d(Γ ∪ Γ_pin) ≡_AP #BIS` (Proposition 13).
    intro hNotAff hIM
    push Not at hNotAff
    exact prop_im_bis encRel arity sem hIM hNotAff hd
  · -- Case 3: non-affine `Γ ⊄ IM-conj` with `Γ ⊆ OR-conj` or `Γ ⊆ NAND-conj` (Props. 14–15).
    intro hNotAff _ hON
    push Not at hNotAff
    obtain ⟨r_ex, _⟩ := hNotAff
    let _ : Nonempty Rel := ⟨r_ex⟩
    obtain ⟨r_max, hr_max⟩ := exists_relWidth_eq_langMaxWidth arity sem
    have hlo : APReducible encHypergraph (encDeclaredCSP (encWithPins encRel))
        (numWHISd (langMaxWidth arity sem) d)
        (numCSPd d (withPinsArity arity) (withPinsSem sem)) := by
      rw [← hr_max]
      exact prop_HIS_to_ORconj_lang encRel arity sem r_max
        (hON.imp (fun h => h r_max) (fun h => h r_max)) (by omega)
    have hhi : APReducible (encDeclaredCSP (encWithPins encRel)) encHypergraph
        (numCSPd d (withPinsArity arity) (withPinsSem sem))
        (numWHISd (langMaxWidth arity sem) (langMaxVarOcc arity sem * d)) :=
      prop_ORconj_to_HIS_lang encRel arity sem hON
        (relWidth_le_langMaxWidth arity sem) (relMaxVarOcc_le_langMaxVarOcc arity sem)
    exact ⟨hlo, hhi⟩
  · -- Case 4: not affine, `IM-conj`, `OR-conj`, or `NAND-conj` → `#CSP_d(Γ ∪ Γ_pin) ≡_AP #SAT`.
    intro hNotAff hNotIM hNotOR hNotNAND
    have hNotAff' := hNotAff
    push Not at hNotAff'
    obtain ⟨r_ex, _⟩ := hNotAff'
    let _ : Nonempty Rel := ⟨r_ex⟩
    -- Upper bound: `#CSP_d(Γ ∪ Γ_pin) ≤_AP #CSP(Γ ∪ Γ_pin) ≤_AP #SAT`.
    have hupper : APReducible (encDeclaredCSP (encWithPins encRel)) encCNF
        (numCSPd d (withPinsArity arity) (withPinsSem sem)) SharpSAT := by
      let _ : Nonempty (WithPins Rel) := ⟨.pinZero⟩
      have h1 := numCSPd_withPins_le_AP_numCSP_aux encRel d arity sem
      have h2 := numCSP_le_AP_SharpSAT (encWithPins encRel)
        (withPinsArity arity) (withPinsSem sem)
      exact APReducible.trans
        (declaredCSPDecoder (decoderOfFintype (encWithPins encRel))) h1 h2
    -- Show `Γ` `d`-simulates equality via Theorem 11 or Lemma 9.
    have hsim : DSimulatesEq d arity sem := by
      by_cases hNeither : ∃ r₀ : Rel,
          ¬ IsORConj (langRel arity sem r₀) ∧ ¬ IsNANDConj (langRel arity sem r₀)
      · obtain ⟨r₀, hnoO, hnoN⟩ := hNeither
        rcases thrm_trichotomy (langRel arity sem r₀) with hO | hN | hEq
        · exact absurd hO hnoO
        · exact absurd hN hnoN
        · exact dSimulatesEq_mono hd (dSimulatesEq_of_rel r₀ hEq)
      · push Not at hNeither
        have hNotOR' := hNotOR; push Not at hNotOR'
        have hNotNAND' := hNotNAND; push Not at hNotNAND'
        obtain ⟨r₂, hr₂_notO⟩ := hNotOR'
        obtain ⟨r₁, hr₁_notN⟩ := hNotNAND'
        have hr₂_N : IsNANDConj (langRel arity sem r₂) := hNeither r₂ hr₂_notO
        have hr₁_O : IsORConj (langRel arity sem r₁) := by
          by_contra hnoO; exact hr₁_notN (hNeither r₁ hnoO)
        have hppp1 : PPPReducible rOr (langRel arity sem r₁) :=
          ppPReducible_rOr_of_isORConj_not_isNANDConj hr₁_O hr₁_notN
        have hppp2 : PPPReducible rNand (langRel arity sem r₂) :=
          ppPReducible_rNand_of_isNANDConj_not_isORConj hr₂_N hr₂_notO
        exact dSimulatesEq_mono hd
          (dSimulatesEq_of_pair r₁ r₂ (lemma_OR_NAND_eq hppp1 hppp2))
    -- Lower bound: `#SAT ≤_AP #CSP(Γ) ≤_AP #CSP_d(Γ ∪ Γ_pin)`.
    have hlower : APReducible encCNF (encDeclaredCSP (encWithPins encRel))
        SharpSAT (numCSPd d (withPinsArity arity) (withPinsSem sem)) := by
      have h1 : APReducible encCNF (encDeclaredCSP encRel) SharpSAT (numCSP arity sem) :=
        ((thrm_unbounded encRel arity sem).2.2 hNotAff hNotIM).2
      have h2 := prop_bound_unbound encRel arity sem hsim
      exact APReducible.trans (declaredCSPDecoder (decoderOfFintype encRel)) h1 h2
    exact ⟨hupper, hlower⟩

end Papers.arxiv_1001_4987
