module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaustuv Chaudhuri, "Classical and
   Intuitionistic Subexponential Logics are Equally Expressive", arXiv:1006.3134,
   https://arxiv.org/abs/1006.3134. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1006_3134.CSL

/-!
# Unfocused CSL, Synthetic Soundness, and Boundary Counterexamples

This module defines the unfocused two-sided Gentzen-style sequent calculus `CUnfocused` (`⊩`)
for classical subexponential logic (`main.tex:723-733`), proves synthetic soundness
(`csl_synthetic_soundness`, Fact part 1, unconditionally for every subexponential signature),
and proves two compiling counterexamples under standard Lean axioms showing why literal
Figure 1 (`main.tex:480-667`) fails unrestricted weakening without `SubexpSig.IsUnrTop` and
fails cut admissibility without `SubexpSig.IsLinMinimal`.

## Main definitions

- `CNPlus.toFormula`, `CPMinus.toFormula`, `CSeq.toUnfocused`: embedding polarised sequents
  into unfocused sequents.
- `CUnfocused`: unfocused two-sided subexponential sequent calculus `⊩` (`main.tex:723-728`).
- `incompUnrSig`, `nonMinLinSig`: counterexample subexponential signatures.

## Main results

- `csl_synthetic_soundness`: Fact (synthetic soundness for CSL, `main.tex:729`).
- `csl_unrestricted_weakening_counterexample`: literal Figure 1 fails unrestricted weakening
  when two unrestricted zones are incomparable.
- `csl_cut_counterexample_nonminimal_lin`: literal Figure 1 fails cut when `sig.lin` is not
  `≤`-minimal.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-- Embed `CNPlus` into arbitrary `CFormula`. -/
@[expose] public def CNPlus.toFormula {Z : Type u} {PA : Type v} {NA : Type w} :
    CNPlus Z PA NA → CFormula Z PA NA
  | .neg N => .inr N
  | .patom p => .inl (.atom p)

public theorem CNPlus.toFormula_neg {Z : Type u} {PA : Type v} {NA : Type w} (N : CNeg Z PA NA) :
    (CNPlus.neg N).toFormula = .inr N := rfl

public theorem CNPlus.toFormula_patom {Z : Type u} {PA : Type v} {NA : Type w} (p : PA) :
    (CNPlus.patom (Z := Z) (NA := NA) p).toFormula = .inl (.atom p) := rfl

/-- Embed `CPMinus` into arbitrary `CFormula`. -/
@[expose] public def CPMinus.toFormula {Z : Type u} {PA : Type v} {NA : Type w} :
    CPMinus Z PA NA → CFormula Z PA NA
  | .pos P => .inl P
  | .natom n => .inr (.atom n)

public theorem CPMinus.toFormula_pos {Z : Type u} {PA : Type v} {NA : Type w} (P : CPos Z PA NA) :
    (CPMinus.pos P).toFormula = .inl P := rfl

public theorem CPMinus.toFormula_natom {Z : Type u} {PA : Type v} {NA : Type w} (n : NA) :
    (CPMinus.natom (Z := Z) (PA := PA) n).toFormula = .inr (.atom n) := rfl

/-- Unfocused two-sided Gentzen-style sequent calculus `Γ ⊩ Δ` for classical subexponential logic
(`main.tex:723-728`), obtained by placing focused and active formulas in the `sig.lin` zone and
relaxing the focusing discipline. -/
public inductive CUnfocused (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    List (sig.Z × CFormula sig.Z PA NA) → List (sig.Z × CFormula sig.Z PA NA) → Prop
  | perm {Γ₁ Γ₂ Δ₁ Δ₂} (hL : Γ₁.Perm Γ₂) (hR : Δ₁.Perm Δ₂) :
      CUnfocused sig Γ₁ Δ₁ → CUnfocused sig Γ₂ Δ₂
  | weakL {Γ Δ} {u : sig.Z} (A : CFormula sig.Z PA NA) (hu : u ∈ sig.unr) :
      CUnfocused sig Γ Δ → CUnfocused sig ((u, A) :: Γ) Δ
  | weakR {Γ Δ} {u : sig.Z} (A : CFormula sig.Z PA NA) (hu : u ∈ sig.unr) :
      CUnfocused sig Γ Δ → CUnfocused sig Γ ((u, A) :: Δ)
  | contrL {Γ Δ} {u : sig.Z} (A : CFormula sig.Z PA NA) (hu : u ∈ sig.unr) :
      CUnfocused sig ((u, A) :: (u, A) :: Γ) Δ → CUnfocused sig ((u, A) :: Γ) Δ
  | contrR {Γ Δ} {u : sig.Z} (A : CFormula sig.Z PA NA) (hu : u ∈ sig.unr) :
      CUnfocused sig Γ ((u, A) :: (u, A) :: Δ) → CUnfocused sig Γ ((u, A) :: Δ)
  | derL {Γ Δ} {z : sig.Z} (N : CNeg sig.Z PA NA) :
      CUnfocused sig ((sig.lin, .inr N) :: Γ) Δ → CUnfocused sig ((z, .inr N) :: Γ) Δ
  | derR {Γ Δ} {z : sig.Z} (P : CPos sig.Z PA NA) :
      CUnfocused sig Γ ((sig.lin, .inl P) :: Δ) → CUnfocused sig Γ ((z, .inl P) :: Δ)
  | idPos {z : sig.Z} (p : PA) :
      CUnfocused sig [(z, .inl (.atom p))] [(sig.lin, .inl (.atom p))]
  | idNeg {z : sig.Z} (n : NA) :
      CUnfocused sig [(sig.lin, .inr (.atom n))] [(z, .inr (.atom n))]
  | tensR {Γ₁ Γ₂ Δ₁ Δ₂} {P Q} :
      CUnfocused sig Γ₁ ((sig.lin, .inl P) :: Δ₁) →
      CUnfocused sig Γ₂ ((sig.lin, .inl Q) :: Δ₂) →
      CUnfocused sig (Γ₁ ++ Γ₂) ((sig.lin, .inl (.tens P Q)) :: (Δ₁ ++ Δ₂))
  | tensL {Γ Δ} {P Q} :
      CUnfocused sig ((sig.lin, .inl P) :: (sig.lin, .inl Q) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inl (.tens P Q)) :: Γ) Δ
  | oneR : CUnfocused sig [] [(sig.lin, .inl .one)]
  | oneL {Γ Δ} : CUnfocused sig Γ Δ → CUnfocused sig ((sig.lin, .inl .one) :: Γ) Δ
  | plusR₁ {Γ Δ} {P Q} :
      CUnfocused sig Γ ((sig.lin, .inl P) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inl (.plus P Q)) :: Δ)
  | plusR₂ {Γ Δ} {P Q} :
      CUnfocused sig Γ ((sig.lin, .inl Q) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inl (.plus P Q)) :: Δ)
  | plusL {Γ Δ} {P Q} :
      CUnfocused sig ((sig.lin, .inl P) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inl Q) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inl (.plus P Q)) :: Γ) Δ
  | zeroL {Γ Δ} : CUnfocused sig ((sig.lin, .inl .zero) :: Γ) Δ
  | bangR {Γ Δ} {z : sig.Z} {A : CNPlus sig.Z PA NA}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1) :
      CUnfocused sig Γ ((sig.lin, A.toFormula) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inl (.bang z A)) :: Δ)
  | bangL {Γ Δ} {z : sig.Z} {A : CNPlus sig.Z PA NA} :
      CUnfocused sig ((z, A.toFormula) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inl (.bang z A)) :: Γ) Δ
  | withR {Γ Δ} {N M} :
      CUnfocused sig Γ ((sig.lin, .inr N) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inr M) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inr (.with_ N M)) :: Δ)
  | withL₁ {Γ Δ} {N M} :
      CUnfocused sig ((sig.lin, .inr N) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inr (.with_ N M)) :: Γ) Δ
  | withL₂ {Γ Δ} {N M} :
      CUnfocused sig ((sig.lin, .inr M) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inr (.with_ N M)) :: Γ) Δ
  | topR {Γ Δ} : CUnfocused sig Γ ((sig.lin, .inr .top) :: Δ)
  | parR {Γ Δ} {N M} :
      CUnfocused sig Γ ((sig.lin, .inr N) :: (sig.lin, .inr M) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inr (.par N M)) :: Δ)
  | parL {Γ₁ Γ₂ Δ₁ Δ₂} {N M} :
      CUnfocused sig ((sig.lin, .inr N) :: Γ₁) Δ₁ →
      CUnfocused sig ((sig.lin, .inr M) :: Γ₂) Δ₂ →
      CUnfocused sig ((sig.lin, .inr (.par N M)) :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)
  | botR {Γ Δ} : CUnfocused sig Γ Δ → CUnfocused sig Γ ((sig.lin, .inr .bot) :: Δ)
  | botL : CUnfocused sig [(sig.lin, .inr .bot)] []
  | impR {Γ Δ} {P N} :
      CUnfocused sig ((sig.lin, .inl P) :: Γ) ((sig.lin, .inr N) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inr (.imp P N)) :: Δ)
  | impL {Γ₁ Γ₂ Δ₁ Δ₂} {P M} :
      CUnfocused sig Γ₁ ((sig.lin, .inl P) :: Δ₁) →
      CUnfocused sig ((sig.lin, .inr M) :: Γ₂) Δ₂ →
      CUnfocused sig ((sig.lin, .inr (.imp P M)) :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)
  | qmarkR {Γ Δ} {z : sig.Z} {A : CPMinus sig.Z PA NA} :
      CUnfocused sig Γ ((z, A.toFormula) :: Δ) →
      CUnfocused sig Γ ((sig.lin, .inr (.qmark z A)) :: Δ)
  | qmarkL {Γ Δ} {z : sig.Z} {A : CPMinus sig.Z PA NA}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1) :
      CUnfocused sig ((sig.lin, A.toFormula) :: Γ) Δ →
      CUnfocused sig ((sig.lin, .inr (.qmark z A)) :: Γ) Δ

private theorem cUnfocused_weakL_list {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ₀ Γ Δ : List (sig.Z × CFormula sig.Z PA NA)} (hU : AllUnr sig.unr Γ₀)
    (h : CUnfocused sig Γ Δ) : CUnfocused sig (Γ₀ ++ Γ) Δ := by
  induction Γ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact .weakL x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

private theorem cUnfocused_weakR_list {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Δ₀ Γ Δ : List (sig.Z × CFormula sig.Z PA NA)} (hU : AllUnr sig.unr Δ₀)
    (h : CUnfocused sig Γ Δ) : CUnfocused sig Γ (Δ₀ ++ Δ) := by
  induction Δ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact .weakR x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

private theorem cUnfocused_of_ctxSplitL_acc {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    (sp : CtxSplit sig.unr Γ Γ₁ Γ₂) :
    ∀ {P Δ : List (sig.Z × CFormula sig.Z PA NA)},
      CUnfocused sig (P ++ (Γ₁.map (Prod.map id CNPlus.toFormula) ++
        Γ₂.map (Prod.map id CNPlus.toFormula))) Δ →
      CUnfocused sig (P ++ Γ.map (Prod.map id CNPlus.toFormula)) Δ := by
  induction sp with
  | nil =>
      intro P Δ h
      simpa only [List.map_nil, List.append_nil] using h
  | @unr z a l l₁ l₂ hz sp' ih =>
      intro P Δ h
      let f := Prod.map (id : sig.Z → sig.Z) (CNPlus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : CUnfocused sig (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) Δ := by
        refine .contrL a.toFormula hz (.perm ?_ (List.Perm.refl _) h)
        change (P ++ ((z, a.toFormula) :: l₁.map f ++ (z, a.toFormula) :: l₂.map f)).Perm
          ((z, a.toFormula) :: (z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [List.cons_append]
        refine List.perm_middle.trans (List.Perm.cons _ ?_)
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      refine .perm ?_ (List.Perm.refl _) (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm
  | @left z a l l₁ l₂ _ sp' ih =>
      intro P Δ h
      let f := Prod.map (id : sig.Z → sig.Z) (CNPlus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : CUnfocused sig (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) Δ := by
        refine .perm ?_ (List.Perm.refl _) h
        change (P ++ ((z, a.toFormula) :: l₁.map f ++ l₂.map f)).Perm
          ((z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [List.cons_append]
        exact List.perm_middle
      refine .perm ?_ (List.Perm.refl _) (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm
  | @right z a l l₁ l₂ _ sp' ih =>
      intro P Δ h
      let f := Prod.map (id : sig.Z → sig.Z) (CNPlus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : CUnfocused sig (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) Δ := by
        refine .perm ?_ (List.Perm.refl _) h
        change (P ++ (l₁.map f ++ (z, a.toFormula) :: l₂.map f)).Perm
          ((z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      refine .perm ?_ (List.Perm.refl _) (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm

private theorem cUnfocused_of_ctxSplitR_acc {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (sp : CtxSplit sig.unr Δ Δ₁ Δ₂) :
    ∀ {Γ P : List (sig.Z × CFormula sig.Z PA NA)},
      CUnfocused sig Γ (P ++ (Δ₁.map (Prod.map id CPMinus.toFormula) ++
        Δ₂.map (Prod.map id CPMinus.toFormula))) →
      CUnfocused sig Γ (P ++ Δ.map (Prod.map id CPMinus.toFormula)) := by
  induction sp with
  | nil =>
      intro Γ P h
      simpa only [List.map_nil, List.append_nil] using h
  | @unr z a l l₁ l₂ hz sp' ih =>
      intro Γ P h
      let f := Prod.map (id : sig.Z → sig.Z) (CPMinus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : CUnfocused sig Γ (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) := by
        refine .contrR a.toFormula hz (.perm (List.Perm.refl _) ?_ h)
        change (P ++ ((z, a.toFormula) :: l₁.map f ++ (z, a.toFormula) :: l₂.map f)).Perm
          ((z, a.toFormula) :: (z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [List.cons_append]
        refine List.perm_middle.trans (List.Perm.cons _ ?_)
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      refine .perm (List.Perm.refl _) ?_ (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm
  | @left z a l l₁ l₂ _ sp' ih =>
      intro Γ P h
      let f := Prod.map (id : sig.Z → sig.Z) (CPMinus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : CUnfocused sig Γ (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) := by
        refine .perm (List.Perm.refl _) ?_ h
        change (P ++ ((z, a.toFormula) :: l₁.map f ++ l₂.map f)).Perm
          ((z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [List.cons_append]
        exact List.perm_middle
      refine .perm (List.Perm.refl _) ?_ (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm
  | @right z a l l₁ l₂ _ sp' ih =>
      intro Γ P h
      let f := Prod.map (id : sig.Z → sig.Z) (CPMinus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : CUnfocused sig Γ (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) := by
        refine .perm (List.Perm.refl _) ?_ h
        change (P ++ (l₁.map f ++ (z, a.toFormula) :: l₂.map f)).Perm
          ((z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      refine .perm (List.Perm.refl _) ?_ (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm

/-- Map a classical sequent to its unfocused counterpart (`main.tex:724-731`). -/
@[expose] public def CSeq.toUnfocused {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    CSeq sig PA NA → List (sig.Z × CFormula sig.Z PA NA) × List (sig.Z × CFormula sig.Z PA NA)
  | .focusR Γ P Δ =>
      (Γ.map (Prod.map id CNPlus.toFormula),
        (sig.lin, .inl P) :: Δ.map (Prod.map id CPMinus.toFormula))
  | .focusL Γ N Δ =>
      ((sig.lin, .inr N) :: Γ.map (Prod.map id CNPlus.toFormula),
        Δ.map (Prod.map id CPMinus.toFormula))
  | .active Γ Ω Ξ Δ =>
      (Γ.map (Prod.map id CNPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)),
        Ξ.map (fun A ↦ (sig.lin, A.toFormula)) ++ Δ.map (Prod.map id CPMinus.toFormula))
  | .neutral ⟨Γ, Δ⟩ =>
      (Γ.map (Prod.map id CNPlus.toFormula), Δ.map (Prod.map id CPMinus.toFormula))

private theorem csl_soundness_aux {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    ∀ {sq : CSeq sig PA NA}, CProof sig sq → CUnfocused sig sq.toUnfocused.1 sq.toUnfocused.2 := by
  classical
  intro sq d
  induction d with
  | @pr Γ Γ' Δ z p sel hΓ hΔ =>
      dsimp only [CSeq.toUnfocused]
      refine .perm (sel.toPerm.map (Prod.map id CNPlus.toFormula)).symm (List.Perm.refl _) ?_
      have hUΓ : AllUnr sig.unr (Γ'.map (Prod.map id CNPlus.toFormula)) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      have hUΔ : AllUnr sig.unr (Δ.map (Prod.map id CPMinus.toFormula)) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΔ
      refine .perm (List.perm_append_singleton _ _) (List.perm_append_singleton _ _) ?_
      exact cUnfocused_weakL_list hUΓ (cUnfocused_weakR_list hUΔ (@CUnfocused.idPos sig PA NA z p))
  | @tensR Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ P Q spL spR _ _ ih₁ ih₂ =>
      dsimp only [CSeq.toUnfocused] at ih₁ ih₂ ⊢
      have h := CUnfocused.tensR ih₁ ih₂
      have h1 := cUnfocused_of_ctxSplitL_acc spL (P := [])
        (by simpa only [List.nil_append] using h)
      have h2 := cUnfocused_of_ctxSplitR_acc spR (P := [(sig.lin, .inl (.tens P Q))])
        (by simpa only [List.singleton_append] using h1)
      simpa only [List.nil_append, List.singleton_append] using h2
  | oneR hΓ hΔ =>
      dsimp only [CSeq.toUnfocused]
      have hUΓ : AllUnr sig.unr (List.map (Prod.map id CNPlus.toFormula) _) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      have hUΔ : AllUnr sig.unr (List.map (Prod.map id CPMinus.toFormula) _) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΔ
      refine .perm (List.Perm.of_eq (List.append_nil _)) (List.perm_append_singleton _ _) ?_
      exact cUnfocused_weakL_list hUΓ (cUnfocused_weakR_list hUΔ .oneR)
  | plusR₁ _ ih => exact .plusR₁ ih
  | plusR₂ _ ih => exact .plusR₂ ih
  | bangR hΓ hΔ _ ih =>
      refine .bangR ?_ ?_ (by simpa only [CSeq.toUnfocused, List.map_nil, List.append_nil,
        List.map_cons, List.singleton_append] using ih)
      · intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hΓ y hy
      · intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hΔ y hy
  | @nl Γ Δ Δ' z n sel hΓ hΔ =>
      dsimp only [CSeq.toUnfocused]
      refine .perm (List.Perm.refl _) (sel.toPerm.map (Prod.map id CPMinus.toFormula)).symm ?_
      have hUΓ : AllUnr sig.unr (Γ.map (Prod.map id CNPlus.toFormula)) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      have hUΔ : AllUnr sig.unr (Δ'.map (Prod.map id CPMinus.toFormula)) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΔ
      refine .perm (List.perm_append_singleton _ _) (List.perm_append_singleton _ _) ?_
      exact cUnfocused_weakL_list hUΓ (cUnfocused_weakR_list hUΔ (@CUnfocused.idNeg sig PA NA z n))
  | withL₁ _ ih => exact .withL₁ ih
  | withL₂ _ ih => exact .withL₂ ih
  | @parL Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ N M spL spR _ _ ih₁ ih₂ =>
      dsimp only [CSeq.toUnfocused] at ih₁ ih₂ ⊢
      have h := CUnfocused.parL ih₁ ih₂
      have h1 := cUnfocused_of_ctxSplitL_acc spL (P := [(sig.lin, .inr (.par N M))])
        (by simpa only [List.singleton_append] using h)
      have h2 := cUnfocused_of_ctxSplitR_acc spR (P := [])
        (by simpa only [List.nil_append] using h1)
      simpa only [List.nil_append, List.singleton_append] using h2
  | botL hΓ hΔ =>
      dsimp only [CSeq.toUnfocused]
      have hUΓ : AllUnr sig.unr (List.map (Prod.map id CNPlus.toFormula) _) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      have hUΔ : AllUnr sig.unr (List.map (Prod.map id CPMinus.toFormula) _) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΔ
      refine .perm (List.perm_append_singleton _ _) (List.Perm.of_eq (List.append_nil _)) ?_
      exact cUnfocused_weakL_list hUΓ (cUnfocused_weakR_list hUΔ .botL)
  | @impL Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ P M spL spR _ _ ih₁ ih₂ =>
      dsimp only [CSeq.toUnfocused] at ih₁ ih₂ ⊢
      have h := CUnfocused.impL ih₁ ih₂
      have h1 := cUnfocused_of_ctxSplitL_acc spL (P := [(sig.lin, .inr (.imp P M))])
        (by simpa only [List.singleton_append] using h)
      have h2 := cUnfocused_of_ctxSplitR_acc spR (P := [])
        (by simpa only [List.nil_append] using h1)
      simpa only [List.nil_append, List.singleton_append] using h2
  | qmarkL hΓ hΔ _ ih =>
      dsimp only [CSeq.toUnfocused, List.map_cons, List.map_nil, List.nil_append] at ih ⊢
      refine .qmarkL ?_ ?_ (.perm (List.perm_append_singleton _ _) (List.Perm.refl _) ih)
      · intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hΓ y hy
      · intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hΔ y hy
  | arPos sel _ ih =>
      dsimp only [CSeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm (List.Perm.refl _) ?_ ih
      refine ((List.Perm.refl _).append (List.perm_append_singleton _ _)).trans ?_
      refine List.perm_middle.trans ?_
      exact ((sel.toPerm.map (fun A ↦ (sig.lin, A.toFormula))).symm).append_right _
  | arNeg sel _ ih =>
      dsimp only [CSeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm (List.Perm.refl _) ?_ ih
      refine ((List.Perm.refl _).append (List.perm_append_singleton _ _)).trans ?_
      refine List.perm_middle.trans ?_
      exact ((sel.toPerm.map (fun A ↦ (sig.lin, A.toFormula))).symm).append_right _
  | withR sel _ _ ih₁ ih₂ =>
      refine .perm (List.Perm.refl _) (((sel.toPerm.map _).symm).append_right _) (.withR ih₁ ih₂)
  | topR sel =>
      refine .perm (List.Perm.refl _) (((sel.toPerm.map _).symm).append_right _) .topR
  | parR sel _ ih =>
      refine .perm (List.Perm.refl _) (((sel.toPerm.map _).symm).append_right _) (.parR ih)
  | botR sel _ ih =>
      refine .perm (List.Perm.refl _) (((sel.toPerm.map _).symm).append_right _) (.botR ih)
  | impR sel _ ih =>
      refine .perm (List.Perm.refl _) (((sel.toPerm.map _).symm).append_right _) (.impR ?_)
      exact .perm List.perm_middle (List.Perm.refl _) ih
  | qmarkR sel _ ih =>
      dsimp only [CSeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm (List.Perm.refl _) (((sel.toPerm.map _).symm).append_right _) (.qmarkR ?_)
      refine .perm (List.Perm.refl _) ?_ ih
      exact ((List.Perm.refl _).append (List.perm_append_singleton _ _)).trans List.perm_middle
  | alPos sel _ ih =>
      dsimp only [CSeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm ?_ (List.Perm.refl _) ih
      refine ((List.perm_append_singleton _ _).append_right _).trans ?_
      refine List.perm_middle.symm.trans ?_
      exact (List.Perm.refl _).append
        (sel.toPerm.map (fun (A : CPMinus sig.Z PA NA) ↦ (sig.lin, A.toFormula))).symm
  | alNeg sel _ ih =>
      dsimp only [CSeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm ?_ (List.Perm.refl _) ih
      refine ((List.perm_append_singleton _ _).append_right _).trans ?_
      refine List.perm_middle.symm.trans ?_
      exact (List.Perm.refl _).append
        (sel.toPerm.map (fun (A : CPMinus sig.Z PA NA) ↦ (sig.lin, A.toFormula))).symm
  | tensL sel _ ih =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) (List.Perm.refl _) ?_
      refine .perm List.perm_middle.symm (List.Perm.refl _) (.tensL ?_)
      refine .perm ?_ (List.Perm.refl _) ih
      exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  | oneL sel _ ih =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) (List.Perm.refl _) ?_
      exact .perm List.perm_middle.symm (List.Perm.refl _) (.oneL ih)
  | plusL sel _ _ ih₁ ih₂ =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) (List.Perm.refl _) ?_
      refine .perm List.perm_middle.symm (List.Perm.refl _) (.plusL ?_ ?_)
      · exact .perm List.perm_middle (List.Perm.refl _) ih₁
      · exact .perm List.perm_middle (List.Perm.refl _) ih₂
  | zeroL sel =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) (List.Perm.refl _) ?_
      exact .perm List.perm_middle.symm (List.Perm.refl _) .zeroL
  | bangL sel _ ih =>
      dsimp only [CSeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) (List.Perm.refl _) ?_
      refine .perm List.perm_middle.symm (List.Perm.refl _) (.bangL ?_)
      exact .perm ((List.perm_append_singleton _ _).append_right _) (List.Perm.refl _) ih
  | activeDone _ ih =>
      simpa only [CSeq.toUnfocused, List.map_nil, List.append_nil, List.nil_append] using ih
  | rdr sel _ _ ih =>
      exact .perm (List.Perm.refl _) (sel.toPerm.map (Prod.map id CPMinus.toFormula)).symm
        (.derR _ ih)
  | udr mem hu _ ih =>
      have hPerm := List.perm_cons_erase
        (List.mem_map_of_mem (f := Prod.map id CPMinus.toFormula) mem.mem)
      refine .perm (List.Perm.refl _) hPerm.symm (.contrR _ hu ?_)
      exact .derR _ (.perm (List.Perm.refl _) (List.Perm.cons _ hPerm) ih)
  | rdl sel _ _ ih =>
      exact .perm (sel.toPerm.map (Prod.map id CNPlus.toFormula)).symm (List.Perm.refl _)
        (.derL _ ih)
  | udl mem hu _ ih =>
      have hPerm := List.perm_cons_erase
        (List.mem_map_of_mem (f := Prod.map id CNPlus.toFormula) mem.mem)
      refine .perm hPerm.symm (List.Perm.refl _) (.contrL _ hu ?_)
      exact .derL _ (.perm (List.Perm.cons _ hPerm) (List.Perm.refl _) ih)

/-- **Fact (synthetic soundness for CSL)** (`main.tex:729`, part 1): every focused CSL derivation
of a neutral sequent `Γ ; · ⊢ · ; Δ` translates to an unfocused derivation `Γ ⊩ Δ`. Holds
unconditionally for every subexponential signature `sig`. -/
public theorem csl_synthetic_soundness {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (d : CProof sig (.neutral ⟨Γ, Δ⟩)) :
    CUnfocused sig (Γ.map (Prod.map id CNPlus.toFormula))
      (Δ.map (Prod.map id CPMinus.toFormula)) :=
  csl_soundness_aux d

/-! ### Counterexamples to unrestricted weakening and cut in literal Figure 1 -/

/-- Three-zone signature `{l, u₁, u₂}` with `l ≤ u₁`, `l ≤ u₂`, `u₁` and `u₂` incomparable, and
`U = {u₁, u₂}` witnessing failure of unrestricted weakening in literal Figure 1. -/
public inductive IncompUnrZone : Type
  | lin
  | unr₁
  | unr₂
  deriving DecidableEq

/-- Preorder on `IncompUnrZone`. -/
@[expose] public def incompUnrLe : IncompUnrZone → IncompUnrZone → Prop
  | .lin, _ => True
  | .unr₁, .unr₁ => True
  | .unr₂, .unr₂ => True
  | _, _ => False

/-- Preorder structure on `IncompUnrZone`. -/
@[expose, instance_reducible] public def incompUnrPreorder : Preorder IncompUnrZone where
  le := incompUnrLe
  le_refl z := by cases z <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [incompUnrLe]

/-- Signature `⟨{l, u₁, u₂}, l ≤ u₁, l ≤ u₂, l, {u₁, u₂}⟩`. -/
@[expose] public def incompUnrSig : SubexpSig.{0} where
  Z := IncompUnrZone
  preorder := incompUnrPreorder
  lin := .lin
  unr := {IncompUnrZone.unr₁, IncompUnrZone.unr₂}
  unr_upward := fun {z₁ z₂} hle h1 ↦ by
    cases z₁ <;> cases z₂
    · exact h1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim hle
    · exact h1
    · exact False.elim hle
    · exact False.elim hle
    · exact False.elim hle
    · exact h1

/-- Counterexample showing that literal Figure 1 (`main.tex:507-513`) does not admit unrestricted
weakening without `IsUnrTop`: `· ; · ⊢ · ; u₂ : !_{u₂} ⊤` is derivable, whereas
`u₁ : n ; · ⊢ · ; u₂ : !_{u₂} ⊤` is not derivable (even though `u₁ ∈ U`). -/
public theorem csl_unrestricted_weakening_counterexample :
    Nonempty (CProof incompUnrSig (PA := Unit) (NA := Unit)
      (.neutral ⟨[], [(.unr₂, .pos (.bang .unr₂ (.neg .top)))]⟩)) ∧
    IsEmpty (CProof incompUnrSig (PA := Unit) (NA := Unit)
      (.neutral ⟨[(.unr₁, .neg (.atom ()))], [(.unr₂, .pos (.bang .unr₂ (.neg .top)))]⟩)) := by
  constructor
  · refine ⟨.udr (.here []) (Or.inr rfl) (.bangR (fun _ h ↦ nomatch h) ?_ ?_)⟩
    · intro y hy
      rcases List.mem_singleton.mp hy with rfl
      trivial
    · exact .topR (.here [])
  · refine ⟨fun d ↦ ?_⟩
    cases d with
    | rdr sel hr _ =>
        cases sel with
        | here => exact hr (Or.inr rfl)
        | there _ s => exact nomatch s
    | udr mem _ d' =>
        cases mem with
        | here =>
            cases d' with
            | bangR hΓ _ _ => exact hΓ (.unr₁, .neg (.atom ())) List.mem_cons_self
        | there _ m => exact nomatch m
    | rdl sel hr _ =>
        cases sel with
        | here => exact hr (Or.inl rfl)
        | there _ s => exact nomatch s
    | udl mem _ d' =>
        cases mem with
        | here =>
            cases d' with
            | nl sel _ _ =>
                cases sel with
                | there _ s => exact nomatch s
        | there _ m => exact nomatch m

/-- Two-zone signature `{below, lin}` with `below < lin` and `U = ∅`, witnessing failure of cut
admissibility in literal Figure 1 when `sig.lin` is not `≤`-minimal. -/
public inductive NonMinZone : Type
  | below
  | lin
  deriving DecidableEq

/-- Preorder on `NonMinZone` with `below < lin`. -/
@[expose] public def nonMinLe : NonMinZone → NonMinZone → Prop
  | .below, _ => True
  | .lin, .lin => True
  | .lin, .below => False

/-- Preorder structure on `NonMinZone`. -/
@[expose, instance_reducible] public def nonMinPreorder : Preorder NonMinZone where
  le := nonMinLe
  le_refl z := by cases z <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [nonMinLe]

/-- Signature `⟨{below, lin}, below < lin, lin, ∅⟩`. -/
@[expose] public def nonMinLinSig : SubexpSig.{0} where
  Z := NonMinZone
  preorder := nonMinPreorder
  lin := .lin
  unr := ∅
  unr_upward := fun _ h ↦ h

/-- Counterexample showing that literal Figure 1 (`main.tex:480-667`) fails cut admissibility when
`sig.lin` is not `≤`-minimal: both `below : p ⊢ [!_below (?_below p)] ; ·` and
`· ; !_below (?_below p) ⊢ · ; lin : !_lin p` are derivable, yet
`below : p ; · ⊢ · ; lin : !_lin p` is not derivable. -/
public theorem csl_cut_counterexample_nonminimal_lin :
    let A : CPos NonMinZone Unit Unit := .bang .below (.neg (.qmark .below (.pos (.atom ()))))
    Nonempty (CProof nonMinLinSig (.focusR [(.below, .patom ())] A [])) ∧
    Nonempty (CProof nonMinLinSig
      (.active [] [.pos A] [] [(.lin, .pos (.bang .lin (.patom ())))])) ∧
    IsEmpty (CProof nonMinLinSig (PA := Unit) (NA := Unit)
      (.neutral ⟨[(.below, .patom ())], [(.lin, .pos (.bang .lin (.patom ())))]⟩)) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · refine .bangR (fun x hx ↦ ?_) (fun _ h ↦ nomatch h) ?_
    · rcases List.mem_singleton.mp hx with rfl; trivial
    · refine .qmarkR (.here []) (.activeDone (.rdr (.here []) (Set.notMem_empty _) ?_))
      exact .pr (.here []) AllUnr.nil AllUnr.nil
  · refine .bangL (.here []) (.activeDone (.rdl (.here []) (Set.notMem_empty _) ?_))
    refine .qmarkL (fun _ h ↦ nomatch h) (fun y hy ↦ ?_) ?_
    · rcases List.mem_singleton.mp hy with rfl; trivial
    · refine .alPos (.here []) (.activeDone (.rdr (.here []) (Set.notMem_empty _) ?_))
      refine .bangR (fun x hx ↦ ?_) (fun _ h ↦ nomatch h) ?_
      · rcases List.mem_singleton.mp hx with rfl; trivial
      · refine .arPos (.here []) (.activeDone (.rdr (.here []) (Set.notMem_empty _) ?_))
        exact .pr (.here []) AllUnr.nil AllUnr.nil
  · intro d
    cases d with
    | rdr sel _ d' =>
        cases sel with
        | here =>
            cases d' with
            | bangR hΓ _ _ => exact hΓ (.below, .patom ()) List.mem_cons_self
        | there _ s => exact nomatch s
    | udr _ hu _ => exact hu
    | rdl sel _ _ =>
        cases sel with
        | there _ s => exact nomatch s
    | udl _ hu _ => exact hu

end Papers.arxiv_1006_3134

end
