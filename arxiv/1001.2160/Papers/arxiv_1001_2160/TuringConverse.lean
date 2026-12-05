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

public import Papers.arxiv_1001_2160.Turing
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

/-!
# Converse EMA Representation Theorem and Bounded Nondeterminism for Turing Machines

This module completes Section 3 (`thm:TuringABRIDGED` converse, partiality sharpness
counterexample, transition-function bijection for `thm:main`, and the static-`0` remark) and
Section 6 (uniformly bounded nondeterminism for window Turing machines) of Serge Grigorieff and
Pierre Valarcher, *"Evolving MultiAlgebras unify all usual sequential computation models"*
(`arXiv:1001.2160`).

## Main definitions

* `Papers.arxiv_1001_2160.turingFamilyRadius`: maximum cell offset radius of a
  `𝒞^{(n)}_{wT}` semialgebraic presentation family.
* `Papers.arxiv_1001_2160.BoundedNondetWindowTM`, `BoundedNondetTuringEMA`: Section 6
  uniformly bounded nondeterministic window Turing machines and EMAs.

## Main results

* `turingEMA_to_partialWindowTM`: every EMA in `𝒞^{(n)}_{wT}` is literally identical on total
  configurations and runs to a `PartialWindowTM` of finite window radius `k`.
* `turingEMA_to_windowTM`: every total-on-total-configurations EMA in `𝒞^{(n)}_{wT}` is
  literally identical to a deterministic `k`-window `n`-tape `WindowTM` (`thm:TuringABRIDGED`).
* `turingEMA_partial_counterexample`: exhibits a strictly partial EMA in `𝒞^{(n)}_{wT}` that
  matches no total `WindowTM`.
* `turing_step_bijection`: exact bijection (`thm:main` instance for Turing machines).
* `turing_with_zero_can_jump_to_zero`: adding static `0` enables head jumps to cell `0`
  (`main.tex:997-1003`).
* `boundedNondet_turing_forward`, `boundedNondet_turing_converse`: Section 6 extension.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

/-! ### Run-level correspondence (`thm:TuringABRIDGED`) -/

/-- Run-level correspondence whenever a `PartialWindowTM` and a `TuringEMA` agree on one-step
transitions of total configurations and share `initState`. -/
theorem turing_isRun_iff_of_step_eq {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (M : PartialWindowTM n k Q Γ) (A : TuringEMA n Q Γ)
    (hinit : A.initState = M.initState)
    (hstep : ∀ cfg, A.toDetEMA.step (turingConfigToState cfg) =
      (M.step cfg).map turingConfigToState)
    (I : Set ℕ) (cfg : ∀ t : ℕ, t ∈ I → WindowTMConfig n Q Γ) :
    M.IsRun I cfg ↔
      A.toDetEMA.IsRun I (fun t ht ↦ turingConfigToState (cfg t ht)) := by
  have hstep_dom : ∀ c, (M.step c).Dom ↔
      (A.toDetEMA.stateStatus (turingConfigToState c) = Part.some (ULift.up Status.go) ∧
        (A.toDetEMA.stepFun (turingConfigToState c)).Dom) := by
    intro c
    have hd : (A.toDetEMA.step (turingConfigToState c)).Dom ↔ (M.step c).Dom := by
      rw [hstep c]; rfl
    rw [← hd]
    constructor
    · intro h
      have hdom : (A.stepFun (turingConfigToState c)).Dom := h
      exact ⟨A.stepFun_dom_status _ hdom, hdom⟩
    · intro h
      exact h.2
  constructor
  · intro hM
    refine ⟨hM.zero_mem, hM.down_closed, ?_, ?_, ?_, ?_⟩
    · intro θ
      cases θ with
      | pos i =>
        funext _; change Part.some _ = Part.some _; rw [hM.init_head i]
      | state =>
        funext _; change Part.some _ = Part.some _; rw [hM.init_state, hinit]
      | status =>
        funext _; change Part.some _ = Part.some _; rw [hM.init_status]
    · intro _ _ θ; exact PEmpty.elim θ
    · intro t ht
      rw [hM.step_mem_iff t ht, hstep_dom]
    · intro t ht1
      have hst := hstep (cfg t (hM.down_closed t ht1))
      have hmemM : cfg (t + 1) ht1 ∈ M.step (cfg t (hM.down_closed t ht1)) := by
        rw [hM.step_eq t ht1]
        exact Part.get_mem _
      have hmemA : turingConfigToState (cfg (t + 1) ht1) ∈
          A.toDetEMA.step (turingConfigToState (cfg t (hM.down_closed t ht1))) := by
        rw [hst]
        exact Part.mem_map turingConfigToState hmemM
      rcases hmemA with ⟨hdom, heq⟩
      funext θ
      have hθ := congrFun heq (Sum.inr θ)
      exact hθ.symm
  · intro hA
    refine ⟨hA.zero_mem, hA.down_closed, ?_, ?_, ?_, ?_, ?_⟩
    · have hs : Part.some ((turingStatusEquiv n Q Γ).symm (cfg 0 hA.zero_mem).status) =
          Part.some ((turingStatusEquiv n Q Γ).symm Status.go) :=
        congrFun (hA.init_dyn .status) nilArg
      exact (turingStatusEquiv n Q Γ).symm.injective (Part.some_injective hs)
    · have hq : Part.some ((turingStateEquiv n Q Γ).symm (cfg 0 hA.zero_mem).state) =
          Part.some ((turingStateEquiv n Q Γ).symm A.initState) :=
        congrFun (hA.init_dyn .state) nilArg
      exact ((turingStateEquiv n Q Γ).symm.injective (Part.some_injective hq)).trans hinit
    · intro i
      have hp : Part.some ((turingTapeEquiv n Q Γ i).symm ((cfg 0 hA.zero_mem).head i)) =
          Part.some ((turingTapeEquiv n Q Γ i).symm 0) :=
        congrFun (hA.init_dyn (.pos i)) nilArg
      exact (turingTapeEquiv n Q Γ i).symm.injective (Part.some_injective hp)
    · intro t ht
      rw [hA.step_mem_iff t ht, ← hstep_dom]
    · intro t ht1
      have hdomM : (M.step (cfg t (hA.down_closed t ht1))).Dom :=
        (hstep_dom _).mpr ((hA.step_mem_iff t (hA.down_closed t ht1)).mp ht1)
      have hst := hstep (cfg t (hA.down_closed t ht1))
      have hmemA : turingConfigToState (cfg (t + 1) ht1) ∈
          A.toDetEMA.step (turingConfigToState (cfg t (hA.down_closed t ht1))) := by
        refine ⟨((hA.step_mem_iff t (hA.down_closed t ht1)).mp ht1).2, ?_⟩
        funext φ
        cases φ with
        | inl ψ => exact PEmpty.elim ψ
        | inr ψ =>
          exact (congrFun (hA.step_eq t ht1) ψ).symm
      rw [hst] at hmemA
      have hmem2 : turingConfigToState ((M.step (cfg t (hA.down_closed t ht1))).get hdomM) ∈
          (M.step (cfg t (hA.down_closed t ht1))).map turingConfigToState :=
        Part.mem_map turingConfigToState (Part.get_mem hdomM)
      exact turingConfigToState_injective (Part.mem_unique hmemA hmem2)

/-! ### Converse direction: `TuringEMA` → `PartialWindowTM` / `WindowTM` (`main.tex:905-994`) -/

/-- Maximum window radius appearing in a single `SemialgebraicPresentation` of `𝒞^{(n)}_{wT}`. -/
@[expose] def turingPresRadius {n : ℕ} {Q Γ : Type u}
    {m : (turingSvar.{u} n).Sym}
    (P : SemialgebraicPresentation (turingSsta n Q Γ) (turingSvar.{u} n) m) : ℕ :=
  max
    (Finset.univ.sup fun i : Fin P.numTests ↦
      max (turingTermRadius (P.tests i).lhs) (turingTermRadius (P.tests i).rhs))
    (Finset.univ.sup fun b : Fin P.numTests → Bool ↦
      (P.updates b).sup fun e ↦
        max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j)) (turingTermRadius e.val))

/-- Maximum window radius `k` across all components of a `𝒞^{(n)}_{wT}` presentation family
(`main.tex:923-926`). -/
@[expose] def turingFamilyRadius {n : ℕ} {Q Γ : Type u}
    (pres : PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl)) : ℕ :=
  Finset.univ.sup fun φ : (turingSdynAll.{u} n).Sym ↦ turingPresRadius (pres φ)

private theorem test_lhs_radius_le {n : ℕ} {Q Γ : Type u}
    (pres : PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl))
    (φ : (turingSdynAll.{u} n).Sym) (i : Fin (pres φ).numTests) :
    turingTermRadius ((pres φ).tests i).lhs ≤ turingFamilyRadius pres := by
  have h1 : turingTermRadius ((pres φ).tests i).lhs ≤
      max (turingTermRadius ((pres φ).tests i).lhs) (turingTermRadius ((pres φ).tests i).rhs) :=
    le_max_left _ _
  have h2 := Finset.le_sup (f := fun i : Fin (pres φ).numTests ↦
    max (turingTermRadius ((pres φ).tests i).lhs) (turingTermRadius ((pres φ).tests i).rhs))
    (Finset.mem_univ i)
  have h3 : _ ≤ turingPresRadius (pres φ) := le_max_left _ _
  have h4 := Finset.le_sup (f := fun ψ ↦ turingPresRadius (pres ψ)) (Finset.mem_univ φ)
  exact h1.trans (h2.trans (h3.trans h4))

private theorem test_rhs_radius_le {n : ℕ} {Q Γ : Type u}
    (pres : PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl))
    (φ : (turingSdynAll.{u} n).Sym) (i : Fin (pres φ).numTests) :
    turingTermRadius ((pres φ).tests i).rhs ≤ turingFamilyRadius pres := by
  have h1 : turingTermRadius ((pres φ).tests i).rhs ≤
      max (turingTermRadius ((pres φ).tests i).lhs) (turingTermRadius ((pres φ).tests i).rhs) :=
    le_max_right _ _
  have h2 := Finset.le_sup (f := fun i : Fin (pres φ).numTests ↦
    max (turingTermRadius ((pres φ).tests i).lhs) (turingTermRadius ((pres φ).tests i).rhs))
    (Finset.mem_univ i)
  have h3 : _ ≤ turingPresRadius (pres φ) := le_max_left _ _
  have h4 := Finset.le_sup (f := fun ψ ↦ turingPresRadius (pres ψ)) (Finset.mem_univ φ)
  exact h1.trans (h2.trans (h3.trans h4))

private theorem update_arg_radius_le {n : ℕ} {Q Γ : Type u}
    (pres : PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl))
    (φ : (turingSdynAll.{u} n).Sym) (b : Fin (pres φ).numTests → Bool)
    {e} (he : e ∈ (pres φ).updates b) (j) :
    turingTermRadius (e.args j) ≤ turingFamilyRadius pres := by
  have h0 := Finset.le_sup (f := fun j ↦ turingTermRadius (e.args j)) (Finset.mem_univ j)
  have h1 : _ ≤ max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j))
      (turingTermRadius e.val) := le_max_left _ _
  have h2 := Finset.le_sup (f := fun e ↦
    max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j)) (turingTermRadius e.val)) he
  have h3 := Finset.le_sup (f := fun b ↦ ((pres φ).updates b).sup fun e ↦
    max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j)) (turingTermRadius e.val))
    (Finset.mem_univ b)
  have h4 : _ ≤ turingPresRadius (pres φ) := le_max_right _ _
  have h5 := Finset.le_sup (f := fun ψ ↦ turingPresRadius (pres ψ)) (Finset.mem_univ φ)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))

private theorem update_val_radius_le {n : ℕ} {Q Γ : Type u}
    (pres : PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl))
    (φ : (turingSdynAll.{u} n).Sym) (b : Fin (pres φ).numTests → Bool)
    {e} (he : e ∈ (pres φ).updates b) :
    turingTermRadius e.val ≤ turingFamilyRadius pres := by
  have h1 : turingTermRadius e.val ≤
      max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j))
        (turingTermRadius e.val) := le_max_right _ _
  have h2 := Finset.le_sup (f := fun e ↦
    max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j)) (turingTermRadius e.val)) he
  have h3 := Finset.le_sup (f := fun b ↦ ((pres φ).updates b).sup fun e ↦
    max (Finset.univ.sup fun j ↦ turingTermRadius (e.args j)) (turingTermRadius e.val))
    (Finset.mem_univ b)
  have h4 : _ ≤ turingPresRadius (pres φ) := le_max_right _ _
  have h5 := Finset.le_sup (f := fun ψ ↦ turingPresRadius (pres ψ)) (Finset.mem_univ φ)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Build a canonical representative `WindowTMConfig` realizing a given local configuration
`lc = (q, win)` with status `go`, heads at `0`, and blank/arbitrary symbol outside the window. -/
@[expose] noncomputable def repConfigOfLocal {n k : ℕ} {Q Γ : Type u} [Nonempty Γ]
    (lc : Q × (Fin n → WindowOffset k → Γ)) : WindowTMConfig n Q Γ where
  status := Status.go
  state := lc.1
  head := fun _ ↦ 0
  tape := fun i z ↦
    if h : z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) then lc.2 i ⟨z, h⟩ else Classical.arbitrary Γ

private theorem repConfigOfLocal_localCfg {n k : ℕ} {Q Γ : Type u} [Nonempty Γ]
    (lc : Q × (Fin n → WindowOffset k → Γ)) :
    (repConfigOfLocal lc).localCfg k = lc := by
  apply Prod.ext
  · rfl
  · funext i d
    simp only [WindowTMConfig.localCfg_snd, repConfigOfLocal, zero_add]
    split_ifs with h
    · rfl
    · exact False.elim (h d.property)

private theorem part_get_eq_of_eq_some {α : Type*} {p : Part α} {a : α}
    (hdom : p.Dom) (heq : p = Part.some a) : p.get hdom = a := by
  subst heq
  rfl

/-- Extract the local action `(s', q', w', m')` of a presentation family `pres` on a total
configuration `cfg` with `cfg.status = Status.go`, proving that every presentation family in
`𝒞^{(n)}_{wT}` acts as a `k`-window local action (`main.tex:972-991`). -/
private theorem turingPres_acts_locally {n : ℕ} {Q Γ : Type u} [Nonempty Γ]
    (pres : PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl))
    (cfg : WindowTMConfig n Q Γ) (hgo : cfg.status = Status.go) :
    let k := turingFamilyRadius pres
    let F := turingConfigToState cfg
    let F_rep := turingConfigToState (repConfigOfLocal (cfg.localCfg k))
    ((evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres F).Dom ↔
     (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres F_rep).Dom) ∧
    (∀ (hdom : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres F).Dom)
       (hdomR : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres F_rep).Dom),
      let G := (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres F).get hdom
      let GR :=
        (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres F_rep).get hdomR
      ∃ (s' : Status) (q' : Q) (w' : Fin n → WindowOffset k → Γ) (m' : Fin n → WindowOffset k),
        G = turingConfigToDyn (applyWindowAction cfg s' q' w' m') ∧
        GR = turingConfigToDyn
          (applyWindowAction (repConfigOfLocal (cfg.localCfg k)) s' q' w' m')) := by
  classical
  set k := turingFamilyRadius pres
  set rep := repConfigOfLocal (cfg.localCfg k)
  have hrep_go : rep.status = Status.go := rfl
  have hrep_loc : cfg.localCfg k = rep.localCfg k := (repConfigOfLocal_localCfg _).symm
  have ha_cfg : ∀ φ, (pres φ).TestsDefined (turingMsta n Q Γ) (turingConfigToState cfg) :=
    fun φ i ↦ ⟨eval_turingTerm_dom cfg _, eval_turingTerm_dom cfg _⟩
  have ha_rep : ∀ φ, (pres φ).TestsDefined (turingMsta n Q Γ) (turingConfigToState rep) :=
    fun φ i ↦ ⟨eval_turingTerm_dom rep _, eval_turingTerm_dom rep _⟩
  have htv : ∀ φ,
      (pres φ).testVec (turingMsta n Q Γ) (turingConfigToState cfg) (ha_cfg φ) =
      (pres φ).testVec (turingMsta n Q Γ) (turingConfigToState rep) (ha_rep φ) := by
    intro φ
    funext i
    rw [SemialgebraicPresentation.testVec_apply, SemialgebraicPresentation.testVec_apply]
    apply decide_eq_decide.mpr
    exact turing_test_eq_of_localCfg_eq hgo hrep_go hrep_loc
      ((pres φ).tests i).lhs ((pres φ).tests i).rhs
      (test_lhs_radius_le pres φ i) (test_rhs_radius_le pres φ i)
  have hact_eq : ∀ φ,
      (pres φ).activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg) (ha_cfg φ) =
      (pres φ).activeUpdates (turingMsta n Q Γ) (turingConfigToState rep) (ha_rep φ) := by
    intro φ
    simp only [SemialgebraicPresentation.activeUpdates_eq_updates, htv φ]
  have hb_cfg : ∀ φ, (pres φ).ArgsDefined (turingMsta n Q Γ) (turingConfigToState cfg) (ha_cfg φ) :=
    fun φ e _ j ↦ eval_turingTerm_dom cfg (e.args j)
  have hb_rep : ∀ φ, (pres φ).ArgsDefined (turingMsta n Q Γ) (turingConfigToState rep) (ha_rep φ) :=
    fun φ e _ j ↦ eval_turingTerm_dom rep (e.args j)
  have hc_iff : ∀ φ,
      (pres φ).ArgsInjective (turingMsta n Q Γ) (turingConfigToState cfg) (ha_cfg φ) (hb_cfg φ) ↔
      (pres φ).ArgsInjective (turingMsta n Q Γ)
        (turingConfigToState rep) (ha_rep φ) (hb_rep φ) := by
    intro φ
    cases φ with
    | inl ψ =>
      cases ψ with
      | cell i =>
        constructor
        · intro hc e₁ he₁ e₂ he₂ hne
          rw [← hact_eq (Sum.inl (.cell i))] at he₁ he₂
          obtain ⟨j, hj⟩ := hc e₁ he₁ e₂ he₂ hne
          refine ⟨j, ?_⟩
          rw [Fin.eq_zero j] at hj ⊢
          simp only [eval_turingTapeTerm _ _ i rfl, Part.get_some] at hj ⊢
          intro heq
          apply hj
          have h1 := (turingTapeEquiv n Q Γ i).symm.injective heq
          have h2 : turingTapeTermOffset (e₁.args 0) = turingTapeTermOffset (e₂.args 0) := by omega
          rw [h2]
        · intro hc e₁ he₁ e₂ he₂ hne
          rw [hact_eq (Sum.inl (.cell i))] at he₁ he₂
          obtain ⟨j, hj⟩ := hc e₁ he₁ e₂ he₂ hne
          refine ⟨j, ?_⟩
          rw [Fin.eq_zero j] at hj ⊢
          simp only [eval_turingTapeTerm _ _ i rfl, Part.get_some] at hj ⊢
          intro heq
          apply hj
          have h1 := (turingTapeEquiv n Q Γ i).symm.injective heq
          have h2 : turingTapeTermOffset (e₁.args 0) = turingTapeTermOffset (e₂.args 0) := by omega
          rw [h2]
    | inr ψ =>
      have h0 : ((turingSvar.{u} n).typeOf (Sum.inr (Sum.inr ψ))).arity = 0 := by
        cases ψ <;> rfl
      rw [(pres (Sum.inr ψ)).argsInjective_of_arity_zero h0,
        (pres (Sum.inr ψ)).argsInjective_of_arity_zero h0, hact_eq (Sum.inr ψ)]
  have hdom_iff :
      (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
          (turingConfigToState cfg)).Dom ↔
      (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
          (turingConfigToState rep)).Dom := by
    constructor
    · intro h φ
      obtain ⟨_, _, hc⟩ := h φ
      exact ⟨ha_rep φ, hb_rep φ, (hc_iff φ).mp hc⟩
    · intro h φ
      obtain ⟨_, _, hc⟩ := h φ
      exact ⟨ha_cfg φ, hb_cfg φ, (hc_iff φ).mpr hc⟩
  refine ⟨hdom_iff, fun hdom hdomR ↦ ?_⟩
  -- Helper: any nonempty subset of a subsingleton finset is a singleton.
  have hSubSing : ∀ {α : Type u} (S : Finset α), (∀ x ∈ S, ∀ y ∈ S, x = y) →
      S = ∅ ∨ ∃ e, S = {e} := by
    intro α S hsub
    by_cases hne : S.Nonempty
    · obtain ⟨e, he⟩ := hne
      right
      refine ⟨e, Finset.ext fun x ↦ ?_⟩
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ hsub x hx e he, fun hx ↦ hx ▸ he⟩
    · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
  -- Common evaluator for sort `Σ` terms of radius ≤ k on cfg and rep
  have hSymValEq : ∀ (t : GroundTerm (turingFullSig n Q Γ) (turingSymSort n)),
      turingTermRadius t ≤ k →
      (match turingSymTermNF t with
       | .inl a => a
       | .inr (j, d) => cfg.tape j (cfg.head j + d)) =
      (match turingSymTermNF t with
       | .inl a => a
       | .inr (j, d) => rep.tape j (rep.head j + d)) := by
    intro t hr
    cases hnf : turingSymTermNF t with
    | inl a => rfl
    | inr p =>
      rcases p with ⟨j, d⟩
      have hd : d.natAbs ≤ k := (turingSymTermNF_offset_le_radius t hnf).trans hr
      exact congrFun (congrFun (congrArg Prod.snd hrep_loc) j) (WindowOffset.ofNatAbsLe d hd)
  -- 1. Extract s' : Status
  have hs_ex : ∃ s' : Status,
      ((pres (Sum.inr .status)).eval (turingMsta n Q Γ) (turingConfigToState cfg)).get
        (hdom (Sum.inr .status)) = constDType ((turingStatusEquiv n Q Γ).symm s') ∧
      ((pres (Sum.inr .status)).eval (turingMsta n Q Γ) (turingConfigToState rep)).get
        (hdomR (Sum.inr .status)) = constDType ((turingStatusEquiv n Q Γ).symm s') := by
    set P := pres (Sum.inr .status)
    obtain ⟨_, _, hc⟩ := hdom (Sum.inr .status)
    have hsub := (P.argsInjective_of_arity_zero rfl _ _ (ha_cfg (Sum.inr .status))
      (hb_cfg (Sum.inr .status))).mp hc
    rcases hSubSing _ hsub with hempty | ⟨e, hsing⟩
    · refine ⟨Status.go, ?_, ?_⟩
      · have he1 := P.eval_eq_self_of_activeUpdates_empty _ _ (ha_cfg (Sum.inr .status)) hempty
        rw [part_get_eq_of_eq_some (hdom (Sum.inr .status)) he1]
        funext x; rw [turingConfigToState_status, constDType_apply, hgo]
      · have hemptyR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
            (ha_rep (Sum.inr .status)) = ∅ := by rw [← hact_eq (Sum.inr .status), hempty]
        have he2 := P.eval_eq_self_of_activeUpdates_empty _ _ (ha_rep (Sum.inr .status)) hemptyR
        rw [part_get_eq_of_eq_some (hdomR (Sum.inr .status)) he2]
        funext x; rw [turingConfigToState_status, constDType_apply, hrep_go]
    · refine ⟨(turingStatusTermNF e.val).getD Status.go, ?_, ?_⟩
      · have he1 := P.eval_eq_const_of_activeUpdates_singleton rfl _ _
          (ha_cfg (Sum.inr .status)) e hsing
        rw [part_get_eq_of_eq_some (hdom (Sum.inr .status)) he1]
        funext _
        simp [eval_turingStatusTerm cfg e.val rfl, hgo, constDType_apply]
      · have hsingR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
            (ha_rep (Sum.inr .status)) = {e} := by rw [← hact_eq (Sum.inr .status), hsing]
        have he2 := P.eval_eq_const_of_activeUpdates_singleton rfl _ _
          (ha_rep (Sum.inr .status)) e hsingR
        rw [part_get_eq_of_eq_some (hdomR (Sum.inr .status)) he2]
        funext _
        simp [eval_turingStatusTerm rep e.val rfl, hrep_go, constDType_apply]
  -- 2. Extract q' : Q
  have hq_ex : ∃ q' : Q,
      ((pres (Sum.inr .state)).eval (turingMsta n Q Γ) (turingConfigToState cfg)).get
        (hdom (Sum.inr .state)) = constDType ((turingStateEquiv n Q Γ).symm q') ∧
      ((pres (Sum.inr .state)).eval (turingMsta n Q Γ) (turingConfigToState rep)).get
        (hdomR (Sum.inr .state)) = constDType ((turingStateEquiv n Q Γ).symm q') := by
    set P := pres (Sum.inr .state)
    obtain ⟨_, _, hc⟩ := hdom (Sum.inr .state)
    have hsub := (P.argsInjective_of_arity_zero rfl _ _ (ha_cfg (Sum.inr .state))
      (hb_cfg (Sum.inr .state))).mp hc
    have hqeq : rep.state = cfg.state := (congrArg Prod.fst hrep_loc).symm
    rcases hSubSing _ hsub with hempty | ⟨e, hsing⟩
    · refine ⟨cfg.state, ?_, ?_⟩
      · have he1 := P.eval_eq_self_of_activeUpdates_empty _ _ (ha_cfg (Sum.inr .state)) hempty
        rw [part_get_eq_of_eq_some (hdom (Sum.inr .state)) he1]
        funext x; rw [turingConfigToState_state, constDType_apply]
      · have hemptyR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
            (ha_rep (Sum.inr .state)) = ∅ := by rw [← hact_eq (Sum.inr .state), hempty]
        have he2 := P.eval_eq_self_of_activeUpdates_empty _ _ (ha_rep (Sum.inr .state)) hemptyR
        rw [part_get_eq_of_eq_some (hdomR (Sum.inr .state)) he2]
        funext x; rw [turingConfigToState_state, constDType_apply, hqeq]
    · refine ⟨(turingStateTermNF e.val).getD cfg.state, ?_, ?_⟩
      · have he1 := P.eval_eq_const_of_activeUpdates_singleton rfl _ _
          (ha_cfg (Sum.inr .state)) e hsing
        rw [part_get_eq_of_eq_some (hdom (Sum.inr .state)) he1]
        funext _
        simp [eval_turingStateTerm cfg e.val rfl, constDType_apply]
      · have hsingR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
            (ha_rep (Sum.inr .state)) = {e} := by rw [← hact_eq (Sum.inr .state), hsing]
        have he2 := P.eval_eq_const_of_activeUpdates_singleton rfl _ _
          (ha_rep (Sum.inr .state)) e hsingR
        rw [part_get_eq_of_eq_some (hdomR (Sum.inr .state)) he2]
        funext _
        simp [eval_turingStateTerm rep e.val rfl, hqeq, constDType_apply]
  -- 3. Extract m' : Fin n → WindowOffset k
  have hm_ex : ∀ i : Fin n, ∃ m' : WindowOffset k,
      ((pres (Sum.inr (.pos i))).eval (turingMsta n Q Γ) (turingConfigToState cfg)).get
        (hdom (Sum.inr (.pos i))) =
          constDType ((turingTapeEquiv n Q Γ i).symm (cfg.head i + m'.val)) ∧
      ((pres (Sum.inr (.pos i))).eval (turingMsta n Q Γ) (turingConfigToState rep)).get
        (hdomR (Sum.inr (.pos i))) =
          constDType ((turingTapeEquiv n Q Γ i).symm (rep.head i + m'.val)) := by
    intro i
    set P := pres (Sum.inr (.pos i))
    obtain ⟨_, _, hc⟩ := hdom (Sum.inr (.pos i))
    have hsub := (P.argsInjective_of_arity_zero rfl _ _ (ha_cfg (Sum.inr (.pos i)))
      (hb_cfg (Sum.inr (.pos i)))).mp hc
    rcases hSubSing _ hsub with hempty | ⟨e, hsing⟩
    · refine ⟨WindowOffset.zero k, ?_, ?_⟩
      · have he1 := P.eval_eq_self_of_activeUpdates_empty _ _ (ha_cfg (Sum.inr (.pos i))) hempty
        rw [part_get_eq_of_eq_some (hdom (Sum.inr (.pos i))) he1]
        funext x; change Part.some ((turingTapeEquiv n Q Γ i).symm (cfg.head i)) =
          Part.some ((turingTapeEquiv n Q Γ i).symm (cfg.head i + 0)); rw [add_zero]
      · have hemptyR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
            (ha_rep (Sum.inr (.pos i))) = ∅ := by rw [← hact_eq (Sum.inr (.pos i)), hempty]
        have he2 := P.eval_eq_self_of_activeUpdates_empty _ _ (ha_rep (Sum.inr (.pos i))) hemptyR
        rw [part_get_eq_of_eq_some (hdomR (Sum.inr (.pos i))) he2]
        funext x; change Part.some ((turingTapeEquiv n Q Γ i).symm (rep.head i)) =
          Part.some ((turingTapeEquiv n Q Γ i).symm (rep.head i + 0)); rw [add_zero]
    · have he_mem : e ∈ P.activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg)
          (ha_cfg (Sum.inr (.pos i))) := by simp [hsing]
      have hrad : (turingTapeTermOffset e.val).natAbs ≤ k :=
        (turingTapeTermOffset_le_radius e.val).trans
          (update_val_radius_le pres (Sum.inr (.pos i)) _ he_mem)
      refine ⟨WindowOffset.ofNatAbsLe (turingTapeTermOffset e.val) hrad, ?_, ?_⟩
      · have he1 := P.eval_eq_const_of_activeUpdates_singleton rfl _ _
          (ha_cfg (Sum.inr (.pos i))) e hsing
        rw [part_get_eq_of_eq_some (hdom (Sum.inr (.pos i))) he1]
        funext _
        simp [eval_turingTapeTerm cfg e.val i rfl, constDType_apply]
      · have hsingR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
            (ha_rep (Sum.inr (.pos i))) = {e} := by rw [← hact_eq (Sum.inr (.pos i)), hsing]
        have he2 := P.eval_eq_const_of_activeUpdates_singleton rfl _ _
          (ha_rep (Sum.inr (.pos i))) e hsingR
        rw [part_get_eq_of_eq_some (hdomR (Sum.inr (.pos i))) he2]
        funext _
        simp [eval_turingTapeTerm rep e.val i rfl, constDType_apply]
  -- 4. Extract w' : Fin n → WindowOffset k → Σ
  have hw_ex : ∀ i : Fin n, ∃ w' : WindowOffset k → Γ,
      ((pres (Sum.inl (.cell i))).eval (turingMsta n Q Γ) (turingConfigToState cfg)).get
        (hdom (Sum.inl (.cell i))) =
          (fun x ↦ Part.some ((turingSymEquiv n Q Γ).symm
            (updateWindowTape (cfg.tape i) (cfg.head i) w' (turingTapeEquiv n Q Γ i (x 0))))) ∧
      ((pres (Sum.inl (.cell i))).eval (turingMsta n Q Γ) (turingConfigToState rep)).get
        (hdomR (Sum.inl (.cell i))) =
          (fun x ↦ Part.some ((turingSymEquiv n Q Γ).symm
            (updateWindowTape (rep.tape i) (rep.head i) w' (turingTapeEquiv n Q Γ i (x 0))))) := by
    intro i
    set P := pres (Sum.inl (.cell i))
    set S := P.activeUpdates (turingMsta n Q Γ)
      (turingConfigToState cfg) (ha_cfg (Sum.inl (.cell i)))
    have hSR : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState rep)
        (ha_rep (Sum.inl (.cell i))) = S := (hact_eq (Sum.inl (.cell i))).symm
    obtain ⟨_, _, hc⟩ := hdom (Sum.inl (.cell i))
    obtain ⟨_, _, hcR⟩ := hdomR (Sum.inl (.cell i))
    let w' : WindowOffset k → Γ := fun d ↦
      if hex : ∃ e ∈ S, turingTapeTermOffset (e.args 0) = d.val then
        match turingSymTermNF hex.choose.val with
        | .inl a => a
        | .inr (j, off) => cfg.tape j (cfg.head j + off)
      else cfg.tape i (cfg.head i + d.val)
    have hcell_gen : ∀ (c : WindowTMConfig n Q Γ)
        (ha : P.TestsDefined (turingMsta n Q Γ) (turingConfigToState c))
        (hb : P.ArgsDefined (turingMsta n Q Γ) (turingConfigToState c) ha)
        (hc' : P.ArgsInjective (turingMsta n Q Γ) (turingConfigToState c) ha hb)
        (hS : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState c) ha = S)
        (hval_eq : ∀ e ∈ S,
          (match turingSymTermNF e.val with
           | .inl a => a
           | .inr (j, off) => c.tape j (c.head j + off)) =
          (match turingSymTermNF e.val with
           | .inl a => a
           | .inr (j, off) => cfg.tape j (cfg.head j + off)))
        (hwin_eq : ∀ d : WindowOffset k,
          c.tape i (c.head i + d.val) = cfg.tape i (cfg.head i + d.val)),
        (P.eval (turingMsta n Q Γ) (turingConfigToState c)).get ⟨ha, hb, hc'⟩ =
          fun x ↦ Part.some ((turingSymEquiv n Q Γ).symm
            (updateWindowTape (c.tape i) (c.head i) w' (turingTapeEquiv n Q Γ i (x 0)))) := by
      intro c ha hb hc' hS hval_eq hwin_eq
      have hev := P.eval_eq_some (turingMsta n Q Γ) (turingConfigToState c) ha hb hc'
      rw [part_get_eq_of_eq_some (⟨ha, hb, hc'⟩ : (P.eval (turingMsta n Q Γ)
        (turingConfigToState c)).Dom) hev]
      funext x
      set z := turingTapeEquiv n Q Γ i (x 0)
      by_cases hz : z - c.head i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
      · set d : WindowOffset k := ⟨z - c.head i, hz⟩
        by_cases hex : ∃ e ∈ S, turingTapeTermOffset (e.args 0) = d.val
        · obtain ⟨e, heS, heoff⟩ := hex
          have he : e ∈ P.activeUpdates (turingMsta n Q Γ) (turingConfigToState c) ha :=
            hS.symm ▸ heS
          have hevalArgs : P.evalArgs (turingMsta n Q Γ) (turingConfigToState c)
              ha hb e he = x := by
            funext j
            rw [Fin.eq_zero j]
            simp only [SemialgebraicPresentation.evalArgs_apply, eval_turingTapeTerm c _ i rfl,
              Part.get_some, heoff, d]
            have : c.head i + (z - c.head i) = z := by omega
            rw [this]
            simp [z]
          have hxZ : x ∈ P.overrideSet (turingMsta n Q Γ) (turingConfigToState c) ha hb :=
            ⟨e, he, hevalArgs⟩
          have hG := P.overrideGraph_evalArgs (turingMsta n Q Γ) (turingConfigToState c)
            ha hb hc' e he
          rw [hevalArgs] at hG
          rw [pfunOverride_apply_of_mem _ _ hxZ, hG, eval_turingSymTerm c e.val rfl]
          rw [updateWindowTape_of_mem _ _ _ _ hz]
          congr 2
          dsimp only [w']
          split_ifs with hex'
          · have hchoose_eq : hex'.choose = e := by
              by_contra hne
              have h1 : hex'.choose ∈ P.activeUpdates (turingMsta n Q Γ)
                  (turingConfigToState c) ha := hS.symm ▸ hex'.choose_spec.1
              obtain ⟨j, hj⟩ := hc' hex'.choose h1 e he hne
              rw [Fin.eq_zero j] at hj
              simp only [eval_turingTapeTerm c _ i rfl, Part.get_some] at hj
              apply hj
              rw [hex'.choose_spec.2, heoff]
            rw [hchoose_eq]
            exact congrArg (turingSymEquiv n Q Γ).symm (hval_eq e heS)
          · exact False.elim (hex' ⟨e, heS, heoff⟩)
        · have hxZ : x ∉ P.overrideSet (turingMsta n Q Γ) (turingConfigToState c) ha hb := by
            rintro ⟨e, he, heq⟩
            have h0 := congrFun heq 0
            simp only [SemialgebraicPresentation.evalArgs_apply, eval_turingTapeTerm c _ i rfl,
              Part.get_some] at h0
            have hzeq : c.head i + turingTapeTermOffset (e.args 0) = z := by
              have := congrArg (turingTapeEquiv n Q Γ i) h0
              simpa [z] using this
            exact hex ⟨e, hS ▸ he, by change turingTapeTermOffset (e.args 0) = z - c.head i; omega⟩
          rw [pfunOverride_apply_of_notMem _ _ hxZ, turingConfigToState_cell,
            updateWindowTape_of_mem _ _ _ _ hz]
          congr 2
          dsimp only [w']
          split_ifs with hex'
          · exact False.elim (hex hex')
          · have hz_eq : c.head i + d.val = z := by change c.head i + (z - c.head i) = z; omega
            have hw := hwin_eq d
            rw [hz_eq] at hw
            simpa [z, d] using hw
      · have hxZ : x ∉ P.overrideSet (turingMsta n Q Γ) (turingConfigToState c) ha hb := by
          rintro ⟨e, he, heq⟩
          have h0 := congrFun heq 0
          simp only [SemialgebraicPresentation.evalArgs_apply, eval_turingTapeTerm c _ i rfl,
            Part.get_some] at h0
          have hzeq : c.head i + turingTapeTermOffset (e.args 0) = z := by
            have := congrArg (turingTapeEquiv n Q Γ i) h0
            simpa [z] using this
          have hrad : (turingTapeTermOffset (e.args 0)).natAbs ≤ k :=
            (turingTapeTermOffset_le_radius (e.args 0)).trans
              (update_arg_radius_le pres (Sum.inl (.cell i)) _ (hS ▸ he) 0)
          have hin : z - c.head i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact hz hin
        rw [pfunOverride_apply_of_notMem _ _ hxZ, turingConfigToState_cell,
          updateWindowTape_of_notMem _ _ _ _ hz]
    refine ⟨w', ?_, ?_⟩
    · exact hcell_gen cfg (ha_cfg (Sum.inl (.cell i))) (hb_cfg (Sum.inl (.cell i))) hc rfl
        (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    · exact hcell_gen rep (ha_rep (Sum.inl (.cell i))) (hb_rep (Sum.inl (.cell i))) hcR hSR
        (fun e heS ↦ (hSymValEq e.val (update_val_radius_le pres (Sum.inl (.cell i)) _ heS)).symm)
        (fun d ↦ (congrFun (congrFun (congrArg Prod.snd hrep_loc) i) d).symm)
  obtain ⟨s', hs1, hs2⟩ := hs_ex
  obtain ⟨q', hq1, hq2⟩ := hq_ex
  refine ⟨s', q', fun i ↦ (hw_ex i).choose, fun i ↦ (hm_ex i).choose, ?_, ?_⟩
  · funext φ
    cases φ with
    | inl ψ =>
      cases ψ with
      | cell i => exact (hw_ex i).choose_spec.1
    | inr ψ =>
      cases ψ with
      | pos i => exact (hm_ex i).choose_spec.1
      | state => exact hq1
      | status => exact hs1
  · funext φ
    cases φ with
    | inl ψ =>
      cases ψ with
      | cell i => exact (hw_ex i).choose_spec.2
    | inr ψ =>
      cases ψ with
      | pos i => exact (hm_ex i).choose_spec.2
      | state => exact hq2
      | status => exact hs2

private theorem applyWindowAction_rep_inj {n k : ℕ} {Q Γ : Type u} [Nonempty Γ]
    {lc : Q × (Fin n → WindowOffset k → Γ)}
    {s₁ s₂ : Status} {q₁ q₂ : Q}
    {w₁ w₂ : Fin n → WindowOffset k → Γ} {m₁ m₂ : Fin n → WindowOffset k}
    (h : applyWindowAction (repConfigOfLocal lc) s₁ q₁ w₁ m₁ =
         applyWindowAction (repConfigOfLocal lc) s₂ q₂ w₂ m₂) :
    s₁ = s₂ ∧ q₁ = q₂ ∧ w₁ = w₂ ∧ m₁ = m₂ := by
  have hs : s₁ = s₂ := congrArg WindowTMConfig.status h
  have hq : q₁ = q₂ := congrArg WindowTMConfig.state h
  have hm : m₁ = m₂ := by
    funext i
    have hi := congrFun (congrArg WindowTMConfig.head h) i
    simp only [applyWindowAction_head, repConfigOfLocal, zero_add] at hi
    exact Subtype.ext hi
  have hw : w₁ = w₂ := by
    funext i d
    have hz := congrFun (congrFun (congrArg WindowTMConfig.tape h) i) d.val
    rw [applyWindowAction_tape, applyWindowAction_tape] at hz
    change updateWindowTape _ 0 _ d.val = updateWindowTape _ 0 _ d.val at hz
    have hmem : d.val - 0 ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp [d.property]
    rw [updateWindowTape_of_mem _ _ _ _ hmem, updateWindowTape_of_mem _ _ _ _ hmem] at hz
    simpa using hz
  exact ⟨hs, hq, hw, hm⟩

/-- Converse representation theorem for arbitrary (possibly partial) EMAs in `𝒞^{(n)}_{wT}`:
every EMA in `𝒞^{(n)}_{wT}` is literally identical on total configurations (and runs) to some
`PartialWindowTM` of finite window radius `k` (`thm:TuringABRIDGED`, converse). -/
theorem turingEMA_to_partialWindowTM {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (A : TuringEMA n Q Γ) :
    ∃ (k : ℕ) (M : PartialWindowTM n k Q Γ),
      M.initState = A.initState ∧
      (∀ cfg : WindowTMConfig n Q Γ,
        A.toDetEMA.step (turingConfigToState cfg) = (M.step cfg).map turingConfigToState) ∧
      (∀ I cfg, M.IsRun I cfg ↔
        A.toDetEMA.IsRun I (fun t ht ↦ turingConfigToState (cfg t ht))) := by
  classical
  obtain ⟨pres, hpres⟩ := A.stepFun_semialgebraic
  set k := turingFamilyRadius pres
  have hrep_act : ∀ (lc : Q × (Fin n → WindowOffset k → Γ))
      (hdom : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
        (turingConfigToState (repConfigOfLocal lc))).Dom),
      ∃ act : Status × Q × (Fin n → WindowOffset k → Γ) × (Fin n → WindowOffset k),
        (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
          (turingConfigToState (repConfigOfLocal lc))).get hdom =
        turingConfigToDyn (applyWindowAction (repConfigOfLocal lc)
          act.1 act.2.1 act.2.2.1 act.2.2.2) := by
    intro lc hdom
    have hloc := (turingPres_acts_locally pres (repConfigOfLocal lc) rfl).2
    have hrep_eq : (repConfigOfLocal lc).localCfg k = lc := repConfigOfLocal_localCfg lc
    have hdom' : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
        (turingConfigToState (repConfigOfLocal ((repConfigOfLocal lc).localCfg k)))).Dom := by
      rwa [hrep_eq]
    obtain ⟨s', q', w', m', hG, _⟩ := hloc hdom hdom'
    exact ⟨(s', q', w', m'), hG⟩
  let trans : Q × (Fin n → WindowOffset k → Γ) →
      Option (Status × Q × (Fin n → WindowOffset k → Γ) × (Fin n → WindowOffset k)) :=
    fun lc ↦
      if hdom : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
          (turingConfigToState (repConfigOfLocal lc))).Dom then
        some (hrep_act lc hdom).choose
      else none
  let M : PartialWindowTM n k Q Γ := ⟨A.initState, trans⟩
  have hstep : ∀ cfg : WindowTMConfig n Q Γ,
      A.toDetEMA.step (turingConfigToState cfg) = (M.step cfg).map turingConfigToState := by
    intro cfg
    by_cases hgo : cfg.status = Status.go
    · have hst : getStatusVal (dataDom := turingDataDom n Q Γ)
          (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
          (Sum.inr TuringDynSym.status) rfl (turingConfigToState cfg) =
          Part.some (ULift.up Status.go) := by
        rw [getStatusVal_turingConfigToState, hgo]
      have hAeq : A.stepFun (turingConfigToState cfg) =
          evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
            (turingConfigToState cfg) := hpres _ hst
      have hloc := turingPres_acts_locally pres cfg hgo
      set lc := cfg.localCfg k
      by_cases hdomR : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
          (turingConfigToState (repConfigOfLocal lc))).Dom
      · have hdom : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
            (turingConfigToState cfg)).Dom := hloc.1.mpr hdomR
        obtain ⟨s₁, q₁, w₁, m₁, hG1, hGR1⟩ := hloc.2 hdom hdomR
        set act := (hrep_act lc hdomR).choose
        have htr : M.trans lc = some act := by simp [M, trans, hdomR, act]
        have hGR2 : (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
            (turingConfigToState (repConfigOfLocal lc))).get hdomR =
            turingConfigToDyn (applyWindowAction (repConfigOfLocal lc)
              act.1 act.2.1 act.2.2.1 act.2.2.2) :=
          (hrep_act lc hdomR).choose_spec
        rcases act with ⟨s', q', w', m'⟩
        have hactEq :=
          applyWindowAction_rep_inj (turingConfigToDyn_injective (hGR1.symm.trans hGR2))
        rcases hactEq with ⟨rfl, rfl, rfl, rfl⟩
        rw [PartialWindowTM.step_of_go M hgo]
        change (A.stepFun (turingConfigToState cfg)).map _ = _
        simp only [lc, htr, Part.map_some, hAeq]
        apply Part.ext'
        · exact ⟨fun _ ↦ trivial, fun _ ↦ hdom⟩
        · intro _ _
          funext φ
          cases φ with
          | inl ψ => exact PEmpty.elim ψ
          | inr ψ => exact congrFun hG1 ψ
      · have hndom : ¬ (evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl) pres
            (turingConfigToState cfg)).Dom := fun h ↦ hdomR (hloc.1.mp h)
        have htr : M.trans lc = none := by simp [M, trans, hdomR]
        rw [PartialWindowTM.step_of_go M hgo]
        change (A.stepFun (turingConfigToState cfg)).map _ = _
        simp only [lc, htr, Part.map_none, hAeq]
        exact Part.eq_none_iff'.mpr hndom
    · have hndom : ¬ (A.stepFun (turingConfigToState cfg)).Dom := by
        intro hdom
        have hst := A.stepFun_dom_status _ hdom
        rw [getStatusVal_turingConfigToState, Part.some_inj] at hst
        exact hgo (congrArg ULift.down hst)
      rw [PartialWindowTM.step_of_ne_go M hgo, Part.map_none]
      change (A.stepFun (turingConfigToState cfg)).map _ = Part.none
      exact Part.eq_none_iff'.mpr hndom
  exact ⟨k, M, rfl, hstep, fun I cfg ↦ turing_isRun_iff_of_step_eq M A rfl hstep I cfg⟩

/-- Converse representation theorem for total EMAs in `𝒞^{(n)}_{wT}` (`thm:TuringABRIDGED`):
every EMA in `𝒞^{(n)}_{wT}` whose functional is total on total configurations with `𝔰 = go`
is literally identical to a deterministic `k`-window `n`-tape Turing machine (`WindowTM`). -/
theorem turingEMA_to_windowTM {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (A : TuringEMA n Q Γ)
    (htot : ∀ cfg : WindowTMConfig n Q Γ, cfg.status = Status.go →
      (A.stepFun (turingConfigToState cfg)).Dom) :
    ∃ (k : ℕ) (M : WindowTM n k Q Γ),
      M.initState = A.initState ∧
      (∀ cfg : WindowTMConfig n Q Γ,
        A.toDetEMA.step (turingConfigToState cfg) = (M.step cfg).map turingConfigToState) ∧
      (∀ I cfg, M.toPartial.IsRun I cfg ↔
        A.toDetEMA.IsRun I (fun t ht ↦ turingConfigToState (cfg t ht))) := by
  obtain ⟨k, M, hinit, hstep, hrun⟩ := turingEMA_to_partialWindowTM A
  have hMtot : ∀ lc : Q × (Fin n → WindowOffset k → Γ), (M.trans lc).isSome := by
    intro lc
    have hdomA : (A.toDetEMA.step (turingConfigToState (repConfigOfLocal lc))).Dom :=
      htot (repConfigOfLocal lc) rfl
    rw [hstep (repConfigOfLocal lc)] at hdomA
    change (M.step (repConfigOfLocal lc)).Dom at hdomA
    rw [PartialWindowTM.step_of_go M rfl, repConfigOfLocal_localCfg] at hdomA
    cases htr : M.trans lc with
    | none => rw [htr] at hdomA; exact False.elim hdomA
    | some _ => rfl
  let Mtot : WindowTM n k Q Γ := M.toTotal hMtot
  have hstep' : ∀ cfg : WindowTMConfig n Q Γ,
      A.toDetEMA.step (turingConfigToState cfg) = (Mtot.step cfg).map turingConfigToState := by
    intro cfg
    rw [hstep cfg, PartialWindowTM.toTotal_step]
  refine ⟨k, Mtot, hinit, hstep', fun I cfg ↦ ?_⟩
  exact turing_isRun_iff_of_step_eq Mtot.toPartial A hinit.symm
    (fun c ↦ by rw [WindowTM.toPartial_step]; exact hstep' c) I cfg

/-! ### Partiality sharpness counterexample and bijection (`thm:main` for Turing machines) -/

/-- Counterexample showing that a general (partial) EMA in `𝒞^{(n)}_{wT}` can get stuck on a
total configuration with `𝔰 = go` (via Condition (c)), so the literal converse into strictly
total `WindowTM`s requires either totality of `Φ` on total configurations or partial TM
transitions (`PartialWindowTM`). -/
theorem turingEMA_partial_counterexample :
    ∃ A : TuringEMA 1 Bool Bool,
      ∀ (k : ℕ) (M : WindowTM 1 k Bool Bool),
        ∃ cfg : WindowTMConfig 1 Bool Bool,
          A.toDetEMA.step (turingConfigToState cfg) ≠ (M.step cfg).map turingConfigToState := by
  let Mstuck : PartialWindowTM 1 0 Bool Bool := ⟨false, fun _ ↦ none⟩
  refine ⟨Mstuck.toTuringEMA, fun k M ↦ ?_⟩
  let cfg : WindowTMConfig 1 Bool Bool := ⟨Status.go, false, fun _ ↦ 0, fun _ _ ↦ false⟩
  refine ⟨cfg, ?_⟩
  rw [partialWindowTM_to_turingEMA_step, PartialWindowTM.step_of_go Mstuck rfl,
    WindowTM.step_of_go M rfl]
  simp only [Mstuck, Part.map_none, Part.map_some]
  intro h
  have := Part.eq_none_iff'.mp h.symm
  exact this trivial

/-- Two `WindowTM`s (possibly of different window radii) are transition-equivalent if they
induce the same one-step transition function on configurations and share `initState`. -/
@[expose] def WindowTM.StepEquiv {n k₁ k₂ : ℕ} {Q Γ : Type u}
    (M₁ : WindowTM n k₁ Q Γ) (M₂ : WindowTM n k₂ Q Γ) : Prop :=
  M₁.initState = M₂.initState ∧ ∀ cfg, M₁.step cfg = M₂.step cfg

/-- The semantic transition signature `(q_0, step)` of a total-on-total-configurations EMA in
`𝒞^{(n)}_{wT}` is in exact bijection with transition-equivalence classes of deterministic
`n`-tape window Turing machines (`thm:main` instance for Turing machines). -/
theorem turing_step_bijection (n : ℕ) (Q Γ : Type u)
    [Fintype Q] [Fintype Γ] [Nonempty Γ] :
    let Eset : Set (Q × (WindowTMConfig n Q Γ → Part (WindowTMConfig n Q Γ))) :=
      { p | ∃ A : TuringEMA n Q Γ,
          (∀ cfg, cfg.status = Status.go → (A.stepFun (turingConfigToState cfg)).Dom) ∧
          A.initState = p.1 ∧
          ∀ cfg, A.toDetEMA.step (turingConfigToState cfg) = (p.2 cfg).map turingConfigToState }
    let Tset : Set (Q × (WindowTMConfig n Q Γ → Part (WindowTMConfig n Q Γ))) :=
      { p | ∃ (k : ℕ) (M : WindowTM n k Q Γ),
          M.initState = p.1 ∧ ∀ cfg, M.step cfg = p.2 cfg }
    Eset = Tset := by
  ext ⟨q₀, f⟩
  constructor
  · rintro ⟨A, htot, hinit, hstep⟩
    obtain ⟨k, M, hMinit, hMstep, _⟩ := turingEMA_to_windowTM A htot
    refine ⟨k, M, hMinit.trans hinit, fun cfg ↦ ?_⟩
    have h1 := (hMstep cfg).symm.trans (hstep cfg)
    apply Part.ext
    intro y
    have hy : turingConfigToState y ∈ (M.step cfg).map turingConfigToState ↔
        turingConfigToState y ∈ (f cfg).map turingConfigToState := by rw [h1]
    simp only [Part.mem_map_iff] at hy
    constructor
    · intro hm
      obtain ⟨y', hy', heq⟩ := hy.mp ⟨y, hm, rfl⟩
      rwa [turingConfigToState_injective heq] at hy'
    · intro hf
      obtain ⟨y', hy', heq⟩ := hy.mpr ⟨y, hf, rfl⟩
      rwa [turingConfigToState_injective heq] at hy'
  · rintro ⟨k, M, hinit, hstep⟩
    refine ⟨M.toPartial.toTuringEMA, ?_, hinit, fun cfg ↦ ?_⟩
    · intro cfg hgo
      have hd : (M.toPartial.toTuringEMA.toDetEMA.step (turingConfigToState cfg)).Dom := by
        rw [windowTM_to_turingEMA_step, WindowTM.step_of_go M hgo]
        trivial
      exact hd
    · rw [windowTM_to_turingEMA_step, hstep]

/-! ### Remark (`main.tex:997-1003`): Adding static constant `0` allows head jumps to cell `0` -/

/-- Adding a static constant `0` of sort `ℤ^{(0)}` to `𝒞^{(1)}_{wT}` allows a single-step
semialgebraic update `pos^{(0)} := 0` that jumps from any cell `z` directly to `0`;
no `k`-window Turing machine can realize this transition for any `k : ℕ` (`main.tex:997-1003`). -/
theorem turing_with_zero_can_jump_to_zero :
    let jumpStep : WindowTMConfig 1 Bool Bool → Part (WindowTMConfig 1 Bool Bool) :=
      fun cfg ↦
        if cfg.status = Status.go then
          Part.some ⟨Status.go, cfg.state, fun _ ↦ 0, cfg.tape⟩
        else Part.none
    ∀ (k : ℕ) (M : WindowTM 1 k Bool Bool),
      ∃ cfg : WindowTMConfig 1 Bool Bool, M.step cfg ≠ jumpStep cfg := by
  intro jumpStep k M
  let cfg : WindowTMConfig 1 Bool Bool :=
    ⟨Status.go, false, fun _ ↦ (k : ℤ) + 1, fun _ _ ↦ false⟩
  refine ⟨cfg, fun h ↦ ?_⟩
  rw [WindowTM.step_of_go M rfl] at h
  simp only [jumpStep, cfg, ↓reduceIte, Part.some_inj] at h
  have hhead := congrFun (congrArg WindowTMConfig.head h) 0
  simp only [applyWindowAction_head] at hhead
  have hbound : -(k : ℤ) ≤ (M.move 0 (cfg.localCfg k)).val :=
    (Finset.mem_Icc.mp (M.move 0 (cfg.localCfg k)).property).1
  dsimp only [cfg] at hbound
  omega

/-! ### Section 6: Uniformly bounded nondeterminism for window Turing machines -/

/-- Uniformly bounded nondeterministic `k`-window `n`-tape Turing machine (Section 6):
a finite list of partial `k`-window transition branches sharing `initState`. -/
structure BoundedNondetWindowTM (n k : ℕ) (Q : Type u) (Γ : Type u) : Type u where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Finite list of partial `k`-window transition tables. -/
  branches : List (PartialWindowTM n k Q Γ)
  /-- All branches share `initState`. -/
  branches_init : ∀ M ∈ branches, M.initState = initState

/-- One-step nondeterministic transition relation of a `BoundedNondetWindowTM`. -/
@[expose] def BoundedNondetWindowTM.Step {n k : ℕ} {Q Γ : Type u}
    (M : BoundedNondetWindowTM n k Q Γ) (cfg cfg' : WindowTMConfig n Q Γ) : Prop :=
  ∃ B ∈ M.branches, cfg' ∈ B.step cfg

/-- Uniformly bounded nondeterministic EMA in `𝒞^{(n)}_{wT}` (Section 6). -/
structure BoundedNondetTuringEMA (n : ℕ) (Q : Type u) (Γ : Type u)
    [Fintype Q] [Fintype Γ] [Nonempty Γ] : Type (u + 1) where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Finite list of semialgebraic transition functionals `Φ_1, ..., Φ_m`. -/
  stepFuns : List (Assignment (turingDom n Q Γ) (turingSvar.{u} n) →.
    Assignment (turingDom n Q Γ) (turingSdynAll.{u} n))
  /-- Each functional is only defined when `𝔰 = go`. -/
  stepFuns_dom_status : ∀ Φ ∈ stepFuns, ∀ F, (Φ F).Dom →
    getStatusVal (dataDom := turingDataDom n Q Γ)
      (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
      (Sum.inr TuringDynSym.status) rfl F = Part.some (ULift.up Status.go)
  /-- Each functional is `(S, M_sta)`-semialgebraic on states with `𝔰 = go`. -/
  stepFuns_semialgebraic : ∀ Φ ∈ stepFuns,
    IsSemialgebraicOn (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl)
      (fun F ↦ getStatusVal (dataDom := turingDataDom n Q Γ)
        (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
        (Sum.inr TuringDynSym.status) rfl F = Part.some (ULift.up Status.go))
      Φ

/-- Realize a `BoundedNondetTuringEMA` as a `BoundedNondetEMA`. -/
@[expose] def BoundedNondetTuringEMA.toEMA {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (A : BoundedNondetTuringEMA n Q Γ) : BoundedNondetEMA.{u, u} where
  numDataSorts := n + 2
  dataDom := turingDataDom n Q Γ
  dataNonempty := turingDataDom_nonempty A.initState
  Ssta := turingSsta n Q Γ
  SstaIn := turingSstaIn n
  SdynIn := turingSdynIn n
  Sdyn := turingSdyn n
  finSsta := inferInstance
  finSstaIn := inferInstanceAs (Fintype PEmpty)
  finSdynIn := inferInstance
  finSdyn := inferInstance
  statusSym := Sum.inr TuringDynSym.status
  statusSym_type := rfl
  Msta := turingMsta n Q Γ
  Mini := turingMini n A.initState
  stepFuns := A.stepFuns
  stepFuns_dom_status := A.stepFuns_dom_status
  stepFuns_semialgebraic := A.stepFuns_semialgebraic

/-- Pad a `PartialWindowTM` from window radius `k` to any larger radius `k' ≥ k`. -/
@[expose] def PartialWindowTM.widen {n k k' : ℕ} {Q Γ : Type u} (hk : k ≤ k')
    (M : PartialWindowTM n k Q Γ) : PartialWindowTM n k' Q Γ where
  initState := M.initState
  trans lc :=
    let lcSmall : Q × (Fin n → WindowOffset k → Γ) :=
      (lc.1, fun i d ↦ lc.2 i ⟨d.val, Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Icc.mp d.property).1; omega, by
        have := (Finset.mem_Icc.mp d.property).2; omega⟩⟩)
    match M.trans lcSmall with
    | none => none
    | some (s', q', w', m') =>
      some (s', q',
        fun i d ↦
          if hd : d.val ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) then w' i ⟨d.val, hd⟩
          else lc.2 i d,
        fun i ↦ ⟨(m' i).val, Finset.mem_Icc.mpr ⟨by
          have := (Finset.mem_Icc.mp (m' i).property).1; omega, by
          have := (Finset.mem_Icc.mp (m' i).property).2; omega⟩⟩)

theorem PartialWindowTM.widen_step {n k k' : ℕ} {Q Γ : Type u} (hk : k ≤ k')
    (M : PartialWindowTM n k Q Γ) (cfg : WindowTMConfig n Q Γ) :
    (M.widen hk).step cfg = M.step cfg := by
  by_cases hgo : cfg.status = Status.go
  · rw [PartialWindowTM.step_of_go (M.widen hk) hgo, PartialWindowTM.step_of_go M hgo]
    dsimp only [PartialWindowTM.widen]
    have hlc : (cfg.localCfg k').1 = (cfg.localCfg k).1 ∧
        (fun i (d : WindowOffset k) ↦ (cfg.localCfg k').2 i ⟨d.val, Finset.mem_Icc.mpr ⟨by
          have := (Finset.mem_Icc.mp d.property).1; omega, by
          have := (Finset.mem_Icc.mp d.property).2; omega⟩⟩) = (cfg.localCfg k).2 :=
      ⟨rfl, rfl⟩
    have hlcEq :
        ((cfg.localCfg k').1, fun i (d : WindowOffset k) ↦
          (cfg.localCfg k').2 i ⟨d.val, Finset.mem_Icc.mpr ⟨by
            have := (Finset.mem_Icc.mp d.property).1; omega, by
            have := (Finset.mem_Icc.mp d.property).2; omega⟩⟩) =
        cfg.localCfg k := Prod.ext hlc.1 hlc.2
    rw [hlcEq]
    cases htr : M.trans (cfg.localCfg k) with
    | none => rfl
    | some act =>
      rcases act with ⟨s', q', w', m'⟩
      simp only [Part.some_inj]
      ext i z
      · rfl
      · rfl
      · rfl
      · rw [applyWindowAction_tape, applyWindowAction_tape]
        by_cases h1 : z - cfg.head i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
        · have h2 : z - cfg.head i ∈ Finset.Icc (-(k' : ℤ)) (k' : ℤ) :=
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h1).1; omega,
              by have := (Finset.mem_Icc.mp h1).2; omega⟩
          rw [updateWindowTape_of_mem _ _ _ _ h2, updateWindowTape_of_mem _ _ _ _ h1]
          simp [h1]
        · by_cases h2 : z - cfg.head i ∈ Finset.Icc (-(k' : ℤ)) (k' : ℤ)
          · rw [updateWindowTape_of_mem _ _ _ _ h2, updateWindowTape_of_notMem _ _ _ _ h1]
            simp only [h1, ↓reduceDIte, WindowTMConfig.localCfg_snd]
            have hz : cfg.head i + (z - cfg.head i) = z := by omega
            rw [hz]
          · rw [updateWindowTape_of_notMem _ _ _ _ h2, updateWindowTape_of_notMem _ _ _ _ h1]
  · rw [PartialWindowTM.step_of_ne_go _ hgo, PartialWindowTM.step_of_ne_go _ hgo]

/-- Section 6 forward extension: every uniformly bounded nondeterministic window Turing machine
corresponds literally to a `BoundedNondetTuringEMA` in `𝒞^{(n)}_{wT}`. -/
theorem boundedNondet_turing_forward {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (M : BoundedNondetWindowTM n k Q Γ) :
    ∃ A : BoundedNondetTuringEMA n Q Γ,
      A.initState = M.initState ∧
      ∀ cfg cfg' : WindowTMConfig n Q Γ,
        A.toEMA.Step (turingConfigToState cfg) (turingConfigToState cfg') ↔ M.Step cfg cfg' := by
  let A : BoundedNondetTuringEMA n Q Γ :=
    { initState := M.initState
      stepFuns := M.branches.map (fun B ↦ B.toTuringEMA.stepFun)
      stepFuns_dom_status := by
        intro Φ hΦ F hdom
        rw [List.mem_map] at hΦ
        obtain ⟨B, _, rfl⟩ := hΦ
        exact B.toTuringEMA.stepFun_dom_status F hdom
      stepFuns_semialgebraic := by
        intro Φ hΦ
        rw [List.mem_map] at hΦ
        obtain ⟨B, _, rfl⟩ := hΦ
        exact B.toTuringEMA.stepFun_semialgebraic }
  refine ⟨A, rfl, fun cfg cfg' ↦ ?_⟩
  change ((∀ φ : PEmpty, _) ∧ ∃ Φ ∈ M.branches.map (fun B ↦ B.toTuringEMA.stepFun),
    (fun φ ↦ turingConfigToState cfg' (Sum.inr φ)) ∈ Φ (turingConfigToState cfg)) ↔
    ∃ B ∈ M.branches, cfg' ∈ B.step cfg
  constructor
  · rintro ⟨_, Φ, hΦ, hmem⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hΦ
    refine ⟨B, hB, ?_⟩
    have hst := partialWindowTM_to_turingEMA_step B cfg
    have hmemA : turingConfigToState cfg' ∈
        B.toTuringEMA.toDetEMA.step (turingConfigToState cfg) := by
      rcases hmem with ⟨hdom, heq⟩
      refine ⟨hdom, ?_⟩
      funext φ
      cases φ with
      | inl ψ => exact PEmpty.elim ψ
      | inr ψ => exact congrFun heq ψ
    rw [hst] at hmemA
    obtain ⟨c, hc, heq⟩ := (Part.mem_map_iff turingConfigToState).mp hmemA
    rwa [turingConfigToState_injective heq] at hc
  · rintro ⟨B, hB, hc⟩
    refine ⟨fun φ ↦ PEmpty.elim φ, B.toTuringEMA.stepFun, List.mem_map_of_mem hB, ?_⟩
    have hst := partialWindowTM_to_turingEMA_step B cfg
    have hmemA : turingConfigToState cfg' ∈
        B.toTuringEMA.toDetEMA.step (turingConfigToState cfg) := by
      rw [hst]
      exact Part.mem_map turingConfigToState hc
    rcases hmemA with ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    funext φ
    exact congrFun heq (Sum.inr φ)

/-- Section 6 converse extension: every `BoundedNondetTuringEMA` in `𝒞^{(n)}_{wT}` corresponds
literally to a `BoundedNondetWindowTM` of some uniform finite window radius `k`. -/
theorem boundedNondet_turing_converse {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (A : BoundedNondetTuringEMA n Q Γ) :
    ∃ (k : ℕ) (M : BoundedNondetWindowTM n k Q Γ),
      M.initState = A.initState ∧
      ∀ cfg cfg' : WindowTMConfig n Q Γ,
        A.toEMA.Step (turingConfigToState cfg) (turingConfigToState cfg') ↔ M.Step cfg cfg' := by
  classical
  have hbranch : ∀ Φ ∈ A.stepFuns,
      ∃ (kΦ : ℕ) (B : PartialWindowTM n kΦ Q Γ),
        B.initState = A.initState ∧
        ∀ cfg cfg' : WindowTMConfig n Q Γ,
          ((fun φ ↦ turingConfigToState cfg' (Sum.inr φ)) ∈ Φ (turingConfigToState cfg)) ↔
            cfg' ∈ B.step cfg := by
    intro Φ hΦ
    let AΦ : TuringEMA n Q Γ :=
      ⟨A.initState, Φ, A.stepFuns_dom_status Φ hΦ, A.stepFuns_semialgebraic Φ hΦ⟩
    obtain ⟨kΦ, B, hinit, hstep, _⟩ := turingEMA_to_partialWindowTM AΦ
    refine ⟨kΦ, B, hinit, fun cfg cfg' ↦ ?_⟩
    have hst := hstep cfg
    constructor
    · intro hmem
      have hmemA : turingConfigToState cfg' ∈
          AΦ.toDetEMA.step (turingConfigToState cfg) := by
        rcases hmem with ⟨hdom, heq⟩
        refine ⟨hdom, ?_⟩
        funext φ
        cases φ with
        | inl ψ => exact PEmpty.elim ψ
        | inr ψ => exact congrFun heq ψ
      rw [hst] at hmemA
      obtain ⟨c, hc, heq⟩ := (Part.mem_map_iff turingConfigToState).mp hmemA
      rwa [turingConfigToState_injective heq] at hc
    · intro hc
      have hmemA : turingConfigToState cfg' ∈
          AΦ.toDetEMA.step (turingConfigToState cfg) := by
        rw [hst]; exact Part.mem_map turingConfigToState hc
      rcases hmemA with ⟨hdom, heq⟩
      refine ⟨hdom, ?_⟩
      funext φ
      exact congrFun heq (Sum.inr φ)
  -- Collect finite uniform radius k across A.stepFuns by induction on the list
  have hlist : ∀ (L : List (Assignment (turingDom n Q Γ) (turingSvar.{u} n) →.
        Assignment (turingDom n Q Γ) (turingSdynAll.{u} n))),
      (∀ Φ ∈ L, Φ ∈ A.stepFuns) →
      ∃ (k : ℕ) (Bs : List (PartialWindowTM n k Q Γ)),
        (∀ B ∈ Bs, B.initState = A.initState) ∧
        ∀ cfg cfg', (∃ Φ ∈ L, (fun φ ↦ turingConfigToState cfg' (Sum.inr φ)) ∈
            Φ (turingConfigToState cfg)) ↔
          ∃ B ∈ Bs, cfg' ∈ B.step cfg := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨0, [], by simp, by simp⟩
    | cons Φ tl ih =>
      intro hL
      obtain ⟨k₁, B₁, hinit₁, hB₁⟩ := hbranch Φ (hL Φ List.mem_cons_self)
      obtain ⟨k₂, Bs, hinit₂, hBs⟩ := ih (fun Ψ hΨ ↦ hL Ψ (List.mem_cons_of_mem Φ hΨ))
      let k := max k₁ k₂
      have hk₁ : k₁ ≤ k := le_max_left k₁ k₂
      have hk₂ : k₂ ≤ k := le_max_right k₁ k₂
      refine ⟨k, B₁.widen hk₁ :: Bs.map (PartialWindowTM.widen hk₂), ?_, fun cfg cfg' ↦ ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hinit₁
        · rw [List.mem_map] at hB'
          obtain ⟨B₀, hB₀, rfl⟩ := hB'
          exact hinit₂ B₀ hB₀
      · simp only [List.mem_cons, exists_eq_or_imp, List.mem_map]
        rw [hB₁ cfg cfg', PartialWindowTM.widen_step hk₁ B₁ cfg]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · right
            obtain ⟨B₀, hB₀, hst⟩ := (hBs cfg cfg').mp h
            exact ⟨B₀.widen hk₂, ⟨B₀, hB₀, rfl⟩, by rwa [PartialWindowTM.widen_step]⟩
        · rintro (h | ⟨B, ⟨B₀, hB₀, rfl⟩, hst⟩)
          · exact Or.inl h
          · right
            rw [PartialWindowTM.widen_step] at hst
            exact (hBs cfg cfg').mpr ⟨B₀, hB₀, hst⟩
  obtain ⟨k, Bs, hinit, hstep⟩ := hlist A.stepFuns (fun _ h ↦ h)
  refine ⟨k, ⟨A.initState, Bs, hinit⟩, rfl, fun cfg cfg' ↦ ?_⟩
  change ((∀ φ : PEmpty, _) ∧ ∃ Φ ∈ A.stepFuns,
    (fun φ ↦ turingConfigToState cfg' (Sum.inr φ)) ∈ Φ (turingConfigToState cfg)) ↔
    ∃ B ∈ Bs, cfg' ∈ B.step cfg
  constructor
  · rintro ⟨_, h⟩; exact (hstep cfg cfg').mp h
  · intro h; exact ⟨fun φ ↦ PEmpty.elim φ, (hstep cfg cfg').mpr h⟩

end Papers.arxiv_1001_2160
