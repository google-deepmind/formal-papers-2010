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
public import Papers.arxiv_1001_4987.Relations
public import Papers.arxiv_1001_4987.UnboundedGadgets
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Pin-and-amplifier gadgets for unbounded-degree `#CSP`

This module proves the `#SAT`-hardness direction (`SharpSAT_le_AP_numCSP`) and assembles the full
unbounded-degree trichotomy (**Theorem 12**, `thrm_unbounded`, Dyer–Goldberg–Jerrum 2007 Theorem 3):

* If every relation in `Γ` is affine, then `#CSP(Γ) ∈ FP`.
* Otherwise, if `Γ ⊆ IM-conj`, then `#CSP(Γ) ≡_AP #BIS`.
* Otherwise, `#CSP(Γ) ≡_AP #SAT`.

The `#SAT ≤_AP #CSP(Γ)` direction uses `APReducible.of_SAT_threshold_gap` (`StockmeyerAP.lean`) on
a `(n + 10)`-blowup of Karp's independent-set graph (`UnboundedGadgets.lean`) combined with a
unified pin-and-amplifier gadget classification covering all five `(0-valid, 1-valid,
complement-closed)` regimes.

## Main results

* `Papers.arxiv_1001_4987.PinAmpGadget`
* `Papers.arxiv_1001_4987.exists_pinAmpGadget`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib.Logic.PL

/-! ### Unified pin-and-amplifier gadget across all five regimes -/

/-- Unified pin-enforcement and amplification gadget for `#SAT ≤_AP #CSP(Γ)`:
pairs a `NandOrEdgeGadget` with a pin-constraint formula `pinForm` on `{0, 1}` and an amplifier
gadget `ampForm` on `{0, 1, 2, ..., 2 + ampAux - 1}` such that:
* Every `isGood (b₀, b₁) = true` pair satisfies `pinForm`, has amplifier multiplicity `N₁`, and
  makes `edge` implement exact multiplicity-1 `rOr` or `rNand` (as indicated by `goodUseOr`).
* Every non-good `(b₀, b₁)` either fails `pinForm` or (`ampNeeded = true ∧ 2 ≤ N₁`) has amplifier
  multiplicity at most `1`. -/
structure PinAmpGadget {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) where
  /-- Underlying binary edge gadget implementing `rOr` or `rNand` on good pin assignments. -/
  edge : NandOrEdgeGadget arity sem
  /-- Pin-constraint formula on variables `{0, 1}` filtering bad pin pairs. -/
  pinForm : CSP Rel ℕ
  pinForm_wf : pinForm.WellFormed arity
  pinForm_vars : ∀ v ∈ pinForm.vars, v < 2
  /-- Number of auxiliary variables in the amplifier gadget `ampForm`. -/
  ampAux : ℕ
  /-- Amplifier formula on `{0, 1}` plus `ampAux` auxiliary variables. -/
  ampForm : CSP Rel ℕ
  ampForm_wf : ampForm.WellFormed arity
  ampForm_vars : ∀ v ∈ ampForm.vars, v < 2 + ampAux
  /-- Whether polynomial amplification (`ampForm`) is required to suppress non-good pins. -/
  ampNeeded : Bool
  /-- Uniform amplifier multiplicity on every good pin assignment. -/
  N₁ : ℕ
  N₁_pos : 1 ≤ N₁
  ampNeeded_le : ampNeeded = true → 2 ≤ N₁
  /-- Predicate selecting the good pin assignments `(b₀, b₁)`. -/
  isGood : Bool × Bool → Bool
  good_01 : isGood (false, true) = true
  /-- Indicator selecting whether `edge` implements `rOr` (`true`) or `rNand` (`false`) at a good
  pin assignment. -/
  goodUseOr : Bool × Bool → Bool
  edge_spec_good : ∀ b₀ b₁ : Bool, isGood (b₀, b₁) = true →
    ∀ x y : Bool,
      (Finset.univ.filter fun τ : Fin edge.aux → Bool =>
        edge.formula.eval sem (fun v =>
          if v = 0 then b₀ else if v = 1 then b₁
          else if v = 2 then x else if v = 3 then y
          else if h : v - 4 < edge.aux then τ ⟨v - 4, h⟩ else false) = true).card =
      if (if goodUseOr (b₀, b₁) then (x || y) else !(x && y)) then 1 else 0
  pin_amp_spec : ∀ b₀ b₁ : Bool,
    let ampCount : ℕ :=
      (Finset.univ.filter fun τ : Fin ampAux → Bool =>
        ampForm.eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
          else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card
    let pinOK : Bool := pinForm.eval sem (fun v => if v = 0 then b₀ else b₁)
    if isGood (b₀, b₁) then pinOK = true ∧ ampCount = N₁
    else pinOK = false ∨ (ampNeeded = true ∧ ampCount ≤ 1)

/-- Helper: CSP evaluation depends only on the assignment's values on variables occurring in `F`. -/
theorem csp_eval_eq_of_eq_on_vars {Rel : Type} {sem : Rel → List Bool → Bool}
    (F : CSP Rel ℕ) (σ₁ σ₂ : ℕ → Bool) (h : ∀ v ∈ F.vars, σ₁ v = σ₂ v) :
    F.eval sem σ₁ = F.eval sem σ₂ := by
  induction F with
  | nil => simp [CSP.eval]
  | cons c cs ih =>
    simp only [CSP.eval, List.all_cons]
    congr 1
    · simp only [Constraint.eval]
      congr 1
      refine List.map_congr_left fun v hv => h v (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, hv⟩)
    · exact ih fun v hv => h v (by
        obtain ⟨c', hc', hv'⟩ := List.mem_flatMap.mp hv
        exact List.mem_flatMap.mpr ⟨c', List.mem_cons_of_mem _ hc', hv'⟩)

/-- Helper: evaluate a single-constraint `List.ofFn` scope on an assignment `σ`. -/
private theorem eval_single_ofFn {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (r : Rel) (col : Fin (arity r) → ℕ) (σ : ℕ → Bool) :
    CSP.eval sem σ ([⟨r, List.ofFn col⟩] : CSP Rel ℕ) = true ↔
      (fun k => σ (col k)) ∈ langRel arity sem r := by
  rw [mem_langRel]
  simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Constraint.eval]
  refine Eq.to_iff (congrArg (fun l => sem r l = true) ?_)
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  simp

/-- Helper: under complement-closure of all relations in `Γ`, flipping every bit preserves CSP
evaluation. -/
private theorem csp_eval_comp_of_closed {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool}
    (hcomp : ∀ r : Rel, ∀ a : Fin (arity r) → Bool,
      a ∈ langRel arity sem r ↔ (fun k => !a k) ∈ langRel arity sem r)
    {F : CSP Rel ℕ} (hwf : F.WellFormed arity) (σ : ℕ → Bool) :
    F.eval sem (fun v => !σ v) = F.eval sem σ := by
  induction F with
  | nil => simp [CSP.eval]
  | cons c cs ih =>
    have hc : c.scope.length = arity c.rel := hwf c List.mem_cons_self
    have hcs : CSP.WellFormed arity cs := fun cl hcl => hwf cl (List.mem_cons_of_mem _ hcl)
    change (c.eval sem (fun v => !σ v) && CSP.eval sem (fun v => !σ v) cs) =
      (c.eval sem σ && CSP.eval sem σ cs)
    rw [ih hcs]
    congr 1
    let a : Fin (arity c.rel) → Bool := fun k => σ (c.scope[k.val]'(hc.symm ▸ k.2))
    have h1 : c.eval sem σ = decide (a ∈ langRel arity sem c.rel) := by
      rw [Bool.eq_iff_iff]
      simp only [Constraint.eval, decide_eq_true_eq, mem_langRel]
      refine Eq.to_iff (congrArg (fun l => sem c.rel l = true) ?_)
      refine List.ext_getElem (by simp [hc]) fun k hk1 hk2 => ?_
      simp [a]
    have h2 : c.eval sem (fun v => !σ v) = decide ((fun k => !a k) ∈ langRel arity sem c.rel) := by
      rw [Bool.eq_iff_iff]
      simp only [Constraint.eval, decide_eq_true_eq, mem_langRel]
      refine Eq.to_iff (congrArg (fun l => sem c.rel l = true) ?_)
      refine List.ext_getElem (by simp [hc]) fun k hk1 hk2 => ?_
      simp [a]
    rw [h1, h2]
    exact decide_eq_decide.mpr (hcomp c.rel a).symm

/-- Helper for `0`-valid languages: given a non-affine relation `r₁` whose nonempty language is
`0`-valid, either there is a `z₁`-free `0`-aux `rNand` constraint using only `z₀`, or there is a
single-constraint amplifier on `{0, 1}` with `ampAux ∈ {1, 2}` giving `ampCount (0, 1) = N₁ ≥ 2`
and `ampCount (0, 0) = 1`. -/
private theorem zeroValid_nand_or_amp {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool}
    (h0all : ∀ r : Rel, (langRel arity sem r).Nonempty → IsZeroValid (langRel arity sem r))
    (hNotAff : ∃ r₁ : Rel, ¬ IsAffine (langRel arity sem r₁)) :
    (∃ (r : Rel) (col : Fin (arity r) → Fin 4),
      (∀ k, col k ≠ 1) ∧
      ∀ b₁ x y : Bool,
        (fun k => match col k with | 0 => false | 1 => b₁ | 2 => x | 3 => y) ∈
          langRel arity sem r ↔ !(x && y) = true) ∨
    (∃ (ampAux : ℕ) (ampForm : CSP Rel ℕ) (N₁ : ℕ),
      2 ≤ N₁ ∧
      ampForm.WellFormed arity ∧
      (∀ v ∈ ampForm.vars, v < 2 + ampAux) ∧
      (Finset.univ.filter fun τ : Fin ampAux → Bool =>
        ampForm.eval sem (fun v => if v = 0 then false else if v = 1 then true
          else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card = N₁ ∧
      (Finset.univ.filter fun τ : Fin ampAux → Bool =>
        ampForm.eval sem (fun v => if v = 0 then false else if v = 1 then false
          else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card = 1) := by
  classical
  by_cases hdisj : ∃ (r : Rel) (a b : Fin (arity r) → Bool),
      a ∈ langRel arity sem r ∧ b ∈ langRel arity sem r ∧
      (∀ k, (a k && b k) = false) ∧ (fun k => a k || b k) ∉ langRel arity sem r
  · left
    obtain ⟨r, a, b, ha, hb, hdis, hor⟩ := hdisj
    have h0r : (fun _ : Fin (arity r) => false) ∈ langRel arity sem r := h0all r ⟨a, ha⟩
    let col : Fin (arity r) → Fin 4 := fun k =>
      if a k then 2 else if b k then 3 else 0
    refine ⟨r, col, fun k => by dsimp only [col]; split_ifs <;> decide, fun b₁ x y => ?_⟩
    have h00 : (fun k => match col k with | 0 => false | 1 => b₁ | 2 => x | 3 => y) =
        if x then (if y then fun k => a k || b k else a)
        else (if y then b else fun _ => false) := by
      funext k
      have hk := hdis k
      dsimp only [col]
      cases ha' : a k <;> cases hb' : b k <;> cases x <;> cases y <;> simp_all
    rw [h00]
    cases x <;> cases y <;> simp [h0r, ha, hb, hor]
  · right
    push Not at hdisj
    obtain ⟨r₁, hr₁⟩ := hNotAff
    have hr₁_ne : (langRel arity sem r₁).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hr₁ (hemp ▸ isAffine_empty)
    have h0r₁ : (fun _ : Fin (arity r₁) => false) ∈ langRel arity sem r₁ := h0all r₁ hr₁_ne
    have hxor_fail : ∃ a ∈ langRel arity sem r₁, ∃ b ∈ langRel arity sem r₁,
        (fun k => a k ^^ b k) ∉ langRel arity sem r₁ := by
      by_contra hall
      push Not at hall
      apply hr₁
      rw [isAffine_iff_parity]
      intro M hM
      have h01 := hall (fun k => M 0 k) (hM 0) (fun k => M 1 k) (hM 1)
      have h012 := hall _ h01 (fun k => M 2 k) (hM 2)
      rw [Finset.mem_coe]
      convert h012 using 1
      funext k
      rw [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_three]
      simp only [Bool.add_eq_xor]
    obtain ⟨a, ha, b, hb, hab_xor⟩ := hxor_fail
    let vec (u v w t : Bool) : Fin (arity r₁) → Bool := fun k =>
      match a k, b k with
      | false, false => u
      | true, true => v
      | true, false => w
      | false, true => t
    have hv0000 : vec false false false false ∈ langRel arity sem r₁ := by
      convert h0r₁ using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl
    have hv0110 : vec false true true false ∈ langRel arity sem r₁ := by
      convert ha using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl
    have hv0101 : vec false true false true ∈ langRel arity sem r₁ := by
      convert hb using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl
    have hv0011 : vec false false true true ∉ langRel arity sem r₁ := by
      convert hab_xor using 2; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl
    -- Helper: build a 1-aux-var amplifier (`ampAux = 1`) from a column map `col : Fin (arity r₁) →
    -- Fin 3`.
    let mkAmp1 (col : Fin (arity r₁) → Fin 3)
        (h01_0 : (fun k => match col k with | 0 => false | 1 => true | 2 => false) ∈
          langRel arity sem r₁)
        (h01_1 : (fun k => match col k with | 0 => false | 1 => true | 2 => true) ∈
          langRel arity sem r₁)
        (h00_0 : (fun k => match col k with | 0 => false | 1 => false | 2 => false) ∈
          langRel arity sem r₁)
        (h00_1 : (fun k => match col k with | 0 => false | 1 => false | 2 => true) ∉
          langRel arity sem r₁) :
        ∃ (ampAux : ℕ) (ampForm : CSP Rel ℕ) (N₁ : ℕ),
          2 ≤ N₁ ∧ ampForm.WellFormed arity ∧ (∀ v ∈ ampForm.vars, v < 2 + ampAux) ∧
          (Finset.univ.filter fun τ : Fin ampAux → Bool =>
            ampForm.eval sem (fun v => if v = 0 then false else if v = 1 then true
              else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card = N₁ ∧
          (Finset.univ.filter fun τ : Fin ampAux → Bool =>
            ampForm.eval sem (fun v => if v = 0 then false else if v = 1 then false
              else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card = 1 := by
      let F : CSP Rel ℕ := [⟨r₁, List.ofFn fun k => (col k).val⟩]
      have hstep3 : ∀ (b₁ : Bool) (τ : Fin 1 → Bool) (t : Fin 3),
          (if t.val = 0 then false else if t.val = 1 then b₁
            else if h : t.val - 2 < 1 then τ ⟨t.val - 2, h⟩ else false) =
          match t with | 0 => false | 1 => b₁ | 2 => τ 0 := by
        intro b₁ τ t; fin_cases t <;> rfl
      refine ⟨1, F, 2, le_rfl, fun c hc => by
          simp only [F, List.mem_singleton] at hc; subst hc; simp,
        fun v hv => by
          simp only [F, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_ofFn] at hv
          obtain ⟨k, rfl⟩ := hv; exact (col k).2, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun τ : Fin 1 → Bool =>
            F.eval sem (fun v => if v = 0 then false else if v = 1 then true
              else if h : v - 2 < 1 then τ ⟨v - 2, h⟩ else false) = true) = Finset.univ := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, F, eval_single_ofFn]
          cases hτ : τ 0
          · convert h01_0 using 1; funext k; simpa [hτ] using hstep3 true τ (col k)
          · convert h01_1 using 1; funext k; simpa [hτ] using hstep3 true τ (col k)
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one]
      · have hfilt : (Finset.univ.filter fun τ : Fin 1 → Bool =>
            F.eval sem (fun v => if v = 0 then false else if v = 1 then false
              else if h : v - 2 < 1 then τ ⟨v - 2, h⟩ else false) = true) =
            {fun _ : Fin 1 => false} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, F,
            eval_single_ofFn]
          constructor
          · intro hm
            cases hτ : τ 0
            · funext i; fin_cases i; exact hτ
            · exfalso; apply h00_1
              convert hm using 1; funext k; simpa [hτ] using (hstep3 false τ (col k)).symm
          · rintro rfl
            convert h00_0 using 1; funext k; exact hstep3 false (fun _ => false) (col k)
        rw [hfilt, Finset.card_singleton]
    by_cases hv0100 : vec false true false false ∈ langRel arity sem r₁
    · by_cases hv0010 : vec false false true false ∈ langRel arity sem r₁
      · have hv0001 : vec false false false true ∉ langRel arity sem r₁ := by
          intro h01
          have h := hdisj r₁ _ _ hv0010 h01 (fun k => by
            dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          apply hv0011
          convert h using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl
        exact mkAmp1 (fun k => match a k, b k with
            | false, false => 0 | true, true => 1 | true, false => 0 | false, true => 2)
          (by convert hv0100 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0101 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0000 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0001 using 2; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
      · exact mkAmp1 (fun k => match a k, b k with
            | false, false => 0 | true, true => 1 | true, false => 2 | false, true => 0)
          (by convert hv0100 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0110 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0000 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0010 using 2; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
    · by_cases hv0010 : vec false false true false ∈ langRel arity sem r₁
      · exact mkAmp1 (fun k => match a k, b k with
            | false, false => 0 | true, true => 2 | true, false => 1 | false, true => 0)
          (by convert hv0010 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0110 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0000 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
          (by convert hv0100 using 2; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
      · by_cases hv0001 : vec false false false true ∈ langRel arity sem r₁
        · exact mkAmp1 (fun k => match a k, b k with
              | false, false => 0 | true, true => 2 | true, false => 0 | false, true => 1)
            (by convert hv0001 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
            (by convert hv0101 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
            (by convert hv0000 using 1; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
            (by convert hv0100 using 2; funext k; dsimp only [vec]; cases a k <;> cases b k <;> rfl)
        · -- `ampAux = 2`: `(0, 1)` has `≥ 2` solutions (`(1, 0)`, `(0, 1)`), `(0, 0)` has `1`.
          let col : Fin (arity r₁) → Fin 4 := fun k =>
            match a k, b k with
            | false, false => 0 | true, true => 1 | true, false => 2 | false, true => 3
          let F : CSP Rel ℕ := [⟨r₁, List.ofFn fun k => (col k).val⟩]
          have hstep4 : ∀ (b₁ : Bool) (τ : Fin 2 → Bool) (t : Fin 4),
              (if t.val = 0 then false else if t.val = 1 then b₁
                else if h : t.val - 2 < 2 then τ ⟨t.val - 2, h⟩ else false) =
              match t with | 0 => false | 1 => b₁ | 2 => τ 0 | 3 => τ 1 := by
            intro b₁ τ t; fin_cases t <;> rfl
          set S01 := Finset.univ.filter fun τ : Fin 2 → Bool =>
            F.eval sem (fun v => if v = 0 then false else if v = 1 then true
              else if h : v - 2 < 2 then τ ⟨v - 2, h⟩ else false) = true
          have hS01_ge : 2 ≤ S01.card := by
            let τ1 : Fin 2 → Bool := fun i => if i = 0 then true else false
            let τ2 : Fin 2 → Bool := fun i => if i = 0 then false else true
            have hne : τ1 ≠ τ2 := fun h => by have := congrFun h 0; simp [τ1, τ2] at this
            have h1 : τ1 ∈ S01 := by
              simp only [S01, Finset.mem_filter, Finset.mem_univ, true_and, F, eval_single_ofFn]
              convert hv0110 using 1; funext k
              rw [hstep4 true τ1 (col k)]; dsimp only [col, vec, τ1]
              cases a k <;> cases b k <;> rfl
            have h2 : τ2 ∈ S01 := by
              simp only [S01, Finset.mem_filter, Finset.mem_univ, true_and, F, eval_single_ofFn]
              convert hv0101 using 1; funext k
              rw [hstep4 true τ2 (col k)]; dsimp only [col, vec, τ2]
              cases a k <;> cases b k <;> rfl
            have hsub : ({τ1, τ2} : Finset (Fin 2 → Bool)) ⊆ S01 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            simpa [Finset.card_pair hne] using Finset.card_le_card hsub
          refine ⟨2, F, S01.card, hS01_ge, fun c hc => by
              simp only [F, List.mem_singleton] at hc; subst hc; simp,
            fun v hv => by
              simp only [F, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_ofFn] at hv
              obtain ⟨k, rfl⟩ := hv; exact (col k).2, rfl, ?_⟩
          have hfilt : (Finset.univ.filter fun τ : Fin 2 → Bool =>
              F.eval sem (fun v => if v = 0 then false else if v = 1 then false
                else if h : v - 2 < 2 then τ ⟨v - 2, h⟩ else false) = true) =
              {fun _ : Fin 2 => false} := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, F,
              eval_single_ofFn]
            constructor
            · intro hm
              have hve : vec false false (τ 0) (τ 1) ∈ langRel arity sem r₁ := by
                convert hm using 1; funext k
                rw [hstep4 false τ (col k)]; dsimp only [col, vec]
                cases a k <;> cases b k <;> rfl
              cases h0 : τ 0 <;> cases h1 : τ 1
              · funext i; fin_cases i <;> assumption
              · rw [h0, h1] at hve; exact absurd hve hv0001
              · rw [h0, h1] at hve; exact absurd hve hv0010
              · rw [h0, h1] at hve; exact absurd hve hv0011
            · rintro rfl
              convert hv0000 using 1; funext k
              rw [hstep4 false (fun _ => false) (col k)]; dsimp only [col, vec]
              cases a k <;> cases b k <;> rfl
          rw [hfilt, Finset.card_singleton]

/-- Remap variables in a CSP by swapping `0 ↔ 1` (leaving all `v ≥ 2` fixed). -/
private def swap01Var (v : ℕ) : ℕ := if v = 0 then 1 else if v = 1 then 0 else v

private def swap01CSP {Rel : Type} (F : CSP Rel ℕ) : CSP Rel ℕ :=
  F.map fun c => ⟨c.rel, c.scope.map swap01Var⟩

private theorem swap01CSP_wf {Rel : Type} {arity : Rel → ℕ} {F : CSP Rel ℕ}
    (h : F.WellFormed arity) : (swap01CSP F).WellFormed arity := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  simpa using h c' hc'

private theorem swap01CSP_vars {Rel : Type} {F : CSP Rel ℕ} {B : ℕ} (hB : 2 ≤ B)
    (h : ∀ v ∈ F.vars, v < B) : ∀ v ∈ (swap01CSP F).vars, v < B := by
  intro v hv
  obtain ⟨c', hc', hv'⟩ := List.mem_flatMap.mp hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
  have huB := h u (List.mem_flatMap.mpr ⟨c, hc, hu⟩)
  dsimp only [swap01Var]; split_ifs <;> omega

private theorem swap01CSP_eval {Rel : Type} {sem : Rel → List Bool → Bool} (F : CSP Rel ℕ)
    (σ : ℕ → Bool) :
    (swap01CSP F).eval sem σ = F.eval sem (fun v => σ (swap01Var v)) := by
  induction F with
  | nil => simp [swap01CSP, CSP.eval]
  | cons c cs ih =>
    simp only [swap01CSP, List.map_cons, CSP.eval, List.all_cons, Constraint.eval, List.map_map,
      Function.comp_def]
    change (sem c.rel (c.scope.map fun x => σ (swap01Var x)) &&
        CSP.eval sem σ (swap01CSP cs)) =
      (sem c.rel (c.scope.map fun x => σ (swap01Var x)) &&
        CSP.eval sem (fun v => σ (swap01Var v)) cs)
    rw [ih]

/-- Every non-affine language `Γ ⊄ IM-conj` admits a `PinAmpGadget`. -/
theorem exists_pinAmpGadget {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (hNotIM : ∃ r₀ : Rel, ¬ IsIMConj (langRel arity sem r₀))
    (hNotAff : ∃ r₁ : Rel, ¬ IsAffine (langRel arity sem r₁)) :
    Nonempty (PinAmpGadget arity sem) := by
  classical
  -- Helper: build a `PinAmpGadget` for any language whose nonempty relations are all `0`-valid
  -- and that has a nonempty non-`1`-valid relation (Case 2).
  have mkCase2 : ∀ (sem' : Rel → List Bool → Bool),
      (∃ r₀, ¬ IsIMConj (langRel arity sem' r₀)) →
      (∃ r₁, ¬ IsAffine (langRel arity sem' r₁)) →
      (∀ r, (langRel arity sem' r).Nonempty → IsZeroValid (langRel arity sem' r)) →
      (∃ rb, (langRel arity sem' rb).Nonempty ∧ ¬ IsOneValid (langRel arity sem' rb)) →
      Nonempty (PinAmpGadget arity sem') := by
    intro sem' hNIM' hNA' h0all' ⟨rb, hrb_ne, hrb_n1⟩
    have hrb_0 : (fun _ : Fin (arity rb) => false) ∈ langRel arity sem' rb := h0all' rb hrb_ne
    let pinF : CSP Rel ℕ := [⟨rb, List.ofFn fun _ : Fin (arity rb) => 0⟩]
    have hpinF_wf : pinF.WellFormed arity := fun c hc => by
      simp only [pinF, List.mem_singleton] at hc; subst hc; simp
    have hpinF_vars : ∀ v ∈ pinF.vars, v < 2 := fun v hv => by
      simp only [pinF, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_ofFn] at hv
      obtain ⟨_, rfl⟩ := hv; omega
    have hpinF_eval : ∀ b₀ b₁ : Bool,
        pinF.eval sem' (fun v => if v = 0 then b₀ else b₁) = !b₀ := by
      intro b₀ b₁
      cases b₀
      · simp only [Bool.not_false, pinF, eval_single_ofFn]; exact hrb_0
      · simp only [Bool.not_true, Bool.eq_false_iff, ne_eq, pinF, eval_single_ofFn]; exact hrb_n1
    rcases zeroValid_nand_or_amp h0all' hNA' with
      ⟨r, col, hcol_ne1, hcol_spec⟩ | ⟨ampAux, ampForm, N₁, hN₁, hamp_wf, hamp_vars, h01, h00⟩
    · -- Subcase 2.1: `z₁`-free `rNand` edge (`good = {(0, 0), (0, 1)}`, no amplifier needed!).
      let EF : CSP Rel ℕ := [⟨r, List.ofFn fun k => (col k).val⟩]
      have hEF_eval : ∀ b₁ x y : Bool, ∀ τ : Fin 0 → Bool,
          EF.eval sem' (fun v => if v = 0 then false else if v = 1 then b₁
            else if v = 2 then x else if v = 3 then y
            else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false) = true ↔ !(x && y) = true := by
        intro b₁ x y τ
        have hstepE : ∀ (t : Fin 4),
            (if t.val = 0 then false else if t.val = 1 then b₁ else if t.val = 2 then x
              else if t.val = 3 then y else if h : t.val - 4 < 0 then τ ⟨t.val - 4, h⟩
              else false) =
            match t with | 0 => false | 1 => b₁ | 2 => x | 3 => y := by
          intro t; fin_cases t <;> rfl
        dsimp only [EF]
        rw [eval_single_ofFn, ← hcol_spec b₁ x y]
        refine Eq.to_iff (congrArg (· ∈ langRel arity sem' r) ?_)
        funext k; exact hstepE (col k)
      have hEF_card : ∀ b₁ x y : Bool,
          (Finset.univ.filter fun τ : Fin 0 → Bool =>
            EF.eval sem' (fun v => if v = 0 then false else if v = 1 then b₁
              else if v = 2 then x else if v = 3 then y
              else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false) = true).card =
          if !(x && y) then 1 else 0 := by
        intro b₁ x y
        cases h : !(x && y)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro τ _; rw [hEF_eval]; simp [h]
        · simp only [↓reduceIte]
          have hfilt : (Finset.univ.filter fun τ : Fin 0 → Bool =>
              EF.eval sem' (fun v => if v = 0 then false else if v = 1 then b₁
                else if v = 2 then x else if v = 3 then y
                else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false) = true) = Finset.univ := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (hEF_eval b₁ x y τ).mpr h
          rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      let E : NandOrEdgeGadget arity sem' :=
        { useOr := false, aux := 0, formula := EF,
          wf := fun c hc => by simp only [EF, List.mem_singleton] at hc; subst hc; simp,
          vars_lt := fun v hv => by
            simp only [EF, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_ofFn] at hv
            obtain ⟨k, rfl⟩ := hv; exact (col k).2,
          spec_01 := fun x y => by simpa using hEF_card true x y }
      refine ⟨⟨E, pinF, hpinF_wf, hpinF_vars, 0, [], (fun _ hc => nomatch hc),
        (fun _ hv => nomatch hv), false, 1, le_rfl, (by simp), fun p => !p.1, rfl, fun _ => false,
        fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
      · have hb0 : b₀ = false := by cases b₀ <;> simp_all
        subst hb0
        simpa [E] using hEF_card b₁ x y
      · dsimp only
        rw [hpinF_eval]
        cases b₀
        · simp [CSP.eval]
        · simp
    · -- Subcase 2.2: `good = {(0, 1)}`, amplifier separates `(0, 1)` (`≥ 2`) from `(0, 0)` (`1`).
      obtain ⟨E⟩ := exists_nandOrEdgeGadget hNIM' hNA'
      refine ⟨⟨E, pinF, hpinF_wf, hpinF_vars, ampAux, ampForm, hamp_wf, hamp_vars, true, N₁,
        by omega, fun _ => hN₁, fun p => !p.1 && p.2, rfl, fun _ => E.useOr,
        fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
      · cases b₀ <;> cases b₁ <;> simp at hgood
        exact E.spec_01 x y
      · dsimp only
        rw [hpinF_eval]
        cases b₀ <;> cases b₁
        · rw [h00]; simp
        · rw [h01]; simp
        · simp
        · simp
  by_cases h0all : ∀ r : Rel, (langRel arity sem r).Nonempty → IsZeroValid (langRel arity sem r)
  · by_cases h1all : ∀ r : Rel, (langRel arity sem r).Nonempty → IsOneValid (langRel arity sem r)
    · -- Both `0`-valid and `1`-valid on all nonempty relations: split on complement-closure!
      by_cases hcomp : ∀ r : Rel, ∀ a : Fin (arity r) → Bool,
          a ∈ langRel arity sem r ↔ (fun k => !a k) ∈ langRel arity sem r
      · -- Case 5: `0`-valid, `1`-valid, complement-closed.
        rcases zeroValid_nand_or_amp h0all hNotAff with
          ⟨r, col, hcol_ne1, hcol_spec⟩ | ⟨ampAux, ampForm, N₁, hN₁, hamp_wf, hamp_vars, h01, h00⟩
        · -- Subcase 5.1: ALL 4 `(b₀, b₁)` are good (`0 ↦ rNand`, `1 ↦ rOr` by complement).
          let EF : CSP Rel ℕ := [⟨r, List.ofFn fun k => (col k).val⟩]
          have hEF_wf : EF.WellFormed arity := fun c hc => by
            simp only [EF, List.mem_singleton] at hc; subst hc; simp
          have hEF_eval : ∀ b₀ b₁ x y : Bool, ∀ τ : Fin 0 → Bool,
              EF.eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
                else if v = 2 then x else if v = 3 then y
                else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false) = true ↔
              (if b₀ then (x || y) else !(x && y)) = true := by
            intro b₀ b₁ x y τ
            have hstepE : ∀ (c₀ : Bool) (t : Fin 4),
                (if t.val = 0 then c₀ else if t.val = 1 then b₁ else if t.val = 2 then x
                  else if t.val = 3 then y else if h : t.val - 4 < 0 then τ ⟨t.val - 4, h⟩
                  else false) =
                match t with | 0 => c₀ | 1 => b₁ | 2 => x | 3 => y := by
              intro c₀ t; fin_cases t <;> rfl
            cases b₀
            · simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [EF]
              rw [eval_single_ofFn]
              have heq : (fun k => if (col k).val = 0 then false else if (col k).val = 1 then b₁
                  else if (col k).val = 2 then x else if (col k).val = 3 then y
                  else if h : (col k).val - 4 < 0 then τ ⟨(col k).val - 4, h⟩ else false) =
                  (fun k => match col k with | 0 => false | 1 => b₁ | 2 => x | 3 => y) :=
                funext fun k => hstepE false (col k)
              rw [heq]
              exact hcol_spec b₁ x y
            · simp only [↓reduceIte]
              have hflip := csp_eval_comp_of_closed hcomp hEF_wf
                (fun v => if v = 0 then true else if v = 1 then b₁
                  else if v = 2 then x else if v = 3 then y
                  else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false)
              rw [← hflip]
              dsimp only [EF]
              rw [eval_single_ofFn]
              have heq : (fun k => !(if (col k).val = 0 then true
                  else if (col k).val = 1 then b₁
                  else if (col k).val = 2 then x
                  else if (col k).val = 3 then y
                  else if h : (col k).val - 4 < 0 then τ ⟨(col k).val - 4, h⟩ else false)) =
                  (fun k => match col k with | 0 => false | 1 => !b₁ | 2 => !x | 3 => !y) := by
                funext k; rw [hstepE true (col k)]
                cases hck : col k using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases i using Fin.cases with
                  | zero => rfl
                  | succ j =>
                    cases j using Fin.cases with
                    | zero => rfl
                    | succ l => fin_cases l; rfl
              rw [heq, hcol_spec (!b₁) (!x) (!y)]; cases x <;> cases y <;> simp
          have hEF_card : ∀ b₀ b₁ x y : Bool,
              (Finset.univ.filter fun τ : Fin 0 → Bool =>
                EF.eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
                  else if v = 2 then x else if v = 3 then y
                  else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false) = true).card =
              if (if b₀ then (x || y) else !(x && y)) then 1 else 0 := by
            intro b₀ b₁ x y
            cases h : (if b₀ then (x || y) else !(x && y))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro τ _; rw [hEF_eval, h]; decide
            · simp only [↓reduceIte]
              have hfilt : (Finset.univ.filter fun τ : Fin 0 → Bool =>
                  EF.eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
                    else if v = 2 then x else if v = 3 then y
                    else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false) = true) = Finset.univ := by
                ext τ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact (hEF_eval b₀ b₁ x y τ).mpr h
              rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
          let E : NandOrEdgeGadget arity sem :=
            { useOr := false, aux := 0, formula := EF, wf := hEF_wf,
              vars_lt := fun v hv => by
                simp only [EF, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_ofFn] at hv
                obtain ⟨k, rfl⟩ := hv; exact (col k).2,
              spec_01 := fun x y => by simpa using hEF_card false true x y }
          refine ⟨⟨E, [], (fun _ hc => nomatch hc), (fun _ hv => nomatch hv), 0, [],
            (fun _ hc => nomatch hc), (fun _ hv => nomatch hv), false, 1, le_rfl, (by simp),
            fun _ => true, rfl, fun p => p.1, fun b₀ b₁ _ x y => hEF_card b₀ b₁ x y,
            fun b₀ b₁ => by dsimp only; simp [CSP.eval]⟩⟩
        · -- Subcase 5.2: `good = {(0, 1), (1, 0)}`, amplifier separates them (`≥ 2`) from `1`.
          obtain ⟨E⟩ := exists_nandOrEdgeGadget hNotIM hNotAff
          have hamp_sym : ∀ b₀ b₁ : Bool,
              (Finset.univ.filter fun τ : Fin ampAux → Bool =>
                ampForm.eval sem (fun v => if v = 0 then !b₀ else if v = 1 then !b₁
                  else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card =
              (Finset.univ.filter fun τ : Fin ampAux → Bool =>
                ampForm.eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
                  else if h : v - 2 < ampAux then τ ⟨v - 2, h⟩ else false) = true).card := by
            intro b₀ b₁
            refine Finset.card_bij (fun τ _ => fun i => !τ i) (fun τ hτ => ?_)
              (fun τ₁ _ τ₂ _ h => funext fun i => by
                have := congrFun h i
                cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp [h1, h2] at this ⊢)
              (fun τ hτ => ⟨fun i => !τ i, ?_, funext fun i => by simp⟩)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
              rw [← csp_eval_comp_of_closed hcomp hamp_wf] at hτ
              refine (csp_eval_eq_of_eq_on_vars ampForm _ _ fun v hv => ?_).trans hτ
              have hvlt := hamp_vars v hv
              rcases v with _ | _ | v'
              · simp
              · simp
              · simp [show v' < ampAux by omega]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
              rw [← csp_eval_comp_of_closed hcomp hamp_wf]
              refine (csp_eval_eq_of_eq_on_vars ampForm _ _ fun v hv => ?_).trans hτ
              have hvlt := hamp_vars v hv
              rcases v with _ | _ | v'
              · simp
              · simp
              · simp [show v' < ampAux by omega]
          refine ⟨⟨E, [], (fun _ hc => nomatch hc), (fun _ hv => nomatch hv), ampAux, ampForm,
            hamp_wf, hamp_vars, true, N₁, by omega, fun _ => hN₁, fun p => p.1 != p.2, rfl,
            fun p => if p.1 then !E.useOr else E.useOr, fun b₀ b₁ hgood x y => ?_,
            fun b₀ b₁ => ?_⟩⟩
          · cases b₀ <;> cases b₁ <;> simp at hgood
            · simpa using E.spec_01 x y
            · have hcard : (Finset.univ.filter fun τ : Fin E.aux → Bool =>
                  E.formula.eval sem (fun v => if v = 0 then true else if v = 1 then false
                    else if v = 2 then x else if v = 3 then y
                    else if h : v - 4 < E.aux then τ ⟨v - 4, h⟩ else false) = true).card =
                  (Finset.univ.filter fun τ : Fin E.aux → Bool =>
                    E.formula.eval sem (fun v => if v = 0 then false else if v = 1 then true
                      else if v = 2 then !x else if v = 3 then !y
                      else if h : v - 4 < E.aux then τ ⟨v - 4, h⟩ else false) = true).card := by
                refine Finset.card_bij (fun τ _ => fun i => !τ i) (fun τ hτ => ?_)
                  (fun τ₁ _ τ₂ _ h => funext fun i => by
                    have := congrFun h i
                    cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp [h1, h2] at this ⊢)
                  (fun τ hτ => ⟨fun i => !τ i, ?_, funext fun i => by simp⟩)
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                  rw [← csp_eval_comp_of_closed hcomp E.wf] at hτ
                  refine (csp_eval_eq_of_eq_on_vars E.formula _ _ fun v hv => ?_).trans hτ
                  have hvlt := E.vars_lt v hv
                  rcases v with _ | _ | _ | _ | v'
                  · simp
                  · simp
                  · simp
                  · simp
                  · simp [show v' < E.aux by omega]
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                  rw [← csp_eval_comp_of_closed hcomp E.wf]
                  refine (csp_eval_eq_of_eq_on_vars E.formula _ _ fun v hv => ?_).trans hτ
                  have hvlt := E.vars_lt v hv
                  rcases v with _ | _ | _ | _ | v'
                  · simp
                  · simp
                  · simp
                  · simp
                  · simp [show v' < E.aux by omega]
              rw [hcard, E.spec_01 (!x) (!y)]
              cases E.useOr <;> cases x <;> cases y <;> rfl
          · dsimp only
            cases b₀ <;> cases b₁
            · rw [h00]; simp
            · rw [h01]; simp [CSP.eval]
            · have h10 := hamp_sym false true
              simp only [Bool.not_false, Bool.not_true] at h10
              rw [h10, h01]; simp [CSP.eval]
            · have h11 := hamp_sym false false
              simp only [Bool.not_false] at h11
              rw [h11, h00]; simp
      · -- Case 4: `0`-valid, `1`-valid, `¬comp-closed` → `rImp` pin + 2-vs-1 amplifier!
        push Not at hcomp
        have hdir : ∃ (rd : Rel) (d : Fin (arity rd) → Bool),
            d ∈ langRel arity sem rd ∧ (fun k => !d k) ∉ langRel arity sem rd := by
          obtain ⟨rd, d, hd⟩ := hcomp
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨rd, d, h1, h2⟩
          · exact ⟨rd, fun k => !d k, h2, by simpa using h1⟩
        obtain ⟨rd, d, hd_in, hd_out⟩ := hdir
        have h0d : (fun _ : Fin (arity rd) => false) ∈ langRel arity sem rd := h0all rd ⟨d, hd_in⟩
        have h1d : (fun _ : Fin (arity rd) => true) ∈ langRel arity sem rd := h1all rd ⟨d, hd_in⟩
        let impC (u v : ℕ) : Constraint Rel ℕ :=
          ⟨rd, List.ofFn fun k => if d k then v else u⟩
        have himp_eval : ∀ (σ : ℕ → Bool) (u v : ℕ),
            (impC u v).eval sem σ = true ↔ (σ u = true → σ v = true) := by
          intro σ u v
          have h1 : CSP.eval sem σ ([impC u v] : CSP Rel ℕ) = true ↔
              (fun k => σ (if d k then v else u)) ∈ langRel arity sem rd :=
            eval_single_ofFn rd (fun k => if d k then v else u) σ
          simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true] at h1
          rw [h1]
          cases hu : σ u <;> cases hv : σ v
          · simp only [Bool.false_eq_true, false_implies, iff_true]
            convert h0d using 1; funext k; cases d k <;> simp [hu, hv]
          · simp only [Bool.false_eq_true, false_implies, iff_true]
            convert hd_in using 1; funext k; cases d k <;> simp [hu, hv]
          · simp only [Bool.false_eq_true, imp_false, not_true_eq_false, iff_false]
            convert hd_out using 2; funext k; cases d k <;> simp [hu, hv]
          · simp only [implies_true, iff_true]
            convert h1d using 1; funext k; cases d k <;> simp [hu, hv]
        obtain ⟨E⟩ := exists_nandOrEdgeGadget hNotIM hNotAff
        refine ⟨⟨E, [impC 0 1], fun c hc => by
            simp only [List.mem_singleton] at hc; subst hc; simp [impC],
          fun v hv => by
            simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil, impC,
              List.mem_ofFn] at hv
            obtain ⟨k, rfl⟩ := hv; cases d k <;> simp,
          1, [impC 0 2, impC 2 1], fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> simp [impC],
          fun v hv => by
            simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, impC, List.mem_ofFn] at hv
            rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases d k <;> simp,
          true, 2, by omega, fun _ => le_rfl, fun p => !p.1 && p.2, rfl, fun _ => E.useOr,
          fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
        · cases b₀ <;> cases b₁ <;> simp at hgood; exact E.spec_01 x y
        · cases b₀ <;> cases b₁
          · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            right; refine ⟨by simp, ?_⟩
            have hfilt : (Finset.univ.filter fun τ : Fin 1 → Bool =>
                CSP.eval sem (fun v => if v = 0 then false else if v = 1 then false
                  else if h : v - 2 < 1 then τ ⟨v - 2, h⟩ else false)
                  ([impC 0 2, impC 2 1] : CSP Rel ℕ) = true) =
                {fun _ : Fin 1 => false} := by
              ext τ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, himp_eval]
              constructor
              · rintro ⟨_, h2⟩; funext i; fin_cases i
                cases hτ : τ 0
                · exact hτ
                · exfalso; exact Bool.false_ne_true (h2 (by simpa using hτ))
              · rintro rfl; simp
            rw [hfilt, Finset.card_singleton]
          · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, himp_eval]; simp
            · have hfilt : (Finset.univ.filter fun τ : Fin 1 → Bool =>
                  CSP.eval sem (fun v => if v = 0 then false else if v = 1 then true
                    else if h : v - 2 < 1 then τ ⟨v - 2, h⟩ else false)
                    ([impC 0 2, impC 2 1] : CSP Rel ℕ) = true) =
                      Finset.univ := by
                ext τ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
                  CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, himp_eval]
                simp
              rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                pow_one]
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            left
            rw [Bool.eq_false_iff]; intro h
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, himp_eval] at h
            exact Bool.false_ne_true (h rfl)
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            right; refine ⟨by simp, ?_⟩
            have hfilt : (Finset.univ.filter fun τ : Fin 1 → Bool =>
                CSP.eval sem (fun v => if v = 0 then true else if v = 1 then true
                  else if h : v - 2 < 1 then τ ⟨v - 2, h⟩ else false)
                  ([impC 0 2, impC 2 1] : CSP Rel ℕ) = true) =
                {fun _ : Fin 1 => true} := by
              ext τ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, himp_eval]
              constructor
              · rintro ⟨h1, _⟩; funext i; fin_cases i; exact h1 rfl
              · rintro rfl; simp
            rw [hfilt, Finset.card_singleton]
    · -- Case 2: `0`-valid on all nonempty relations, `¬1`-valid on some nonempty `rb`.
      push Not at h1all
      exact mkCase2 sem hNotIM hNotAff h0all h1all
  · by_cases h1all : ∀ r : Rel, (langRel arity sem r).Nonempty → IsOneValid (langRel arity sem r)
    · -- Case 3: `¬0`-valid, `1`-valid — exact bit-flip + `0↔1` swap dual of Case 2!
      push Not at h0all
      let semComp : Rel → List Bool → Bool := fun r xs => sem r (xs.map (!·))
      have hlangComp : ∀ r : Rel, langRel arity semComp r = bwComp (langRel arity sem r) := by
        intro r; ext a
        simp only [mem_langRel, mem_bwComp, semComp, List.map_ofFn, Function.comp_def]
      have hNIM' : ∃ r₀, ¬ IsIMConj (langRel arity semComp r₀) := by
        obtain ⟨r₀, hr₀⟩ := hNotIM
        refine ⟨r₀, fun h => hr₀ ?_⟩
        rw [hlangComp] at h
        rcases h with hemp | ⟨P₀, P₁, E, hR⟩
        · have hemp' : langRel arity sem r₀ = ∅ := by
            ext a; simp only [Finset.notMem_empty, iff_false]
            intro ha
            have : (fun i => !a i) ∈ bwComp (langRel arity sem r₀) := by
              rw [mem_bwComp]; simpa using ha
            rw [hemp] at this; exact Finset.notMem_empty _ this
          exact hemp' ▸ isIMConj_empty
        · refine Or.inr ⟨P₁, P₀, E.image Prod.swap, fun a => ?_⟩
          have h1 : (fun i => !a i) ∈ bwComp (langRel arity sem r₀) ↔ a ∈ langRel arity sem r₀ := by
            rw [mem_bwComp]; simp
          rw [← h1, hR]
          constructor
          · rintro ⟨hP0, hP1, hE⟩
            refine ⟨fun i hi => by simpa using hP1 i hi, fun i hi => by simpa using hP0 i hi,
              fun e he h1 => ?_⟩
            obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
            dsimp only [Prod.swap] at h1 ⊢
            cases h2 : a u
            · have hv := hE (u, v) huv (by simp [h2])
              rw [h1] at hv; exact Bool.noConfusion hv
            · rfl
          · rintro ⟨hP1, hP0, hE⟩
            refine ⟨fun i hi => by simpa using hP0 i hi, fun i hi => by simpa using hP1 i hi,
              fun e he h1 => ?_⟩
            cases h2 : a e.2
            · rfl
            · have hv := hE (e.2, e.1) (Finset.mem_image.mpr ⟨e, he, rfl⟩) h2
              rw [hv] at h1; exact Bool.noConfusion h1
      have hNA' : ∃ r₁, ¬ IsAffine (langRel arity semComp r₁) := by
        obtain ⟨r₁, hr₁⟩ := hNotAff
        refine ⟨r₁, fun h => hr₁ ?_⟩
        rw [hlangComp, isAffine_iff_parity] at h
        rw [isAffine_iff_parity]
        intro M hM
        have hM' : ∀ i : Fin 3, (fun k => !M i k) ∈ (bwComp (langRel arity sem r₁) : Set _) :=
          fun i => by
            have hi := hM i
            simp only [Finset.mem_coe] at hi ⊢
            rw [mem_bwComp]; simpa using hi
        have hout := h (fun i k => !M i k) hM'
        simp only [Finset.mem_coe, mem_bwComp] at hout ⊢
        convert hout using 1
        funext k
        simp only [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_three, Bool.add_eq_xor]
        cases M 0 k <;> cases M 1 k <;> cases M 2 k <;> rfl
      have h0all' : ∀ r, (langRel arity semComp r).Nonempty →
        IsZeroValid (langRel arity semComp r) := by
        intro r ⟨a, ha⟩
        rw [hlangComp, mem_bwComp] at ha
        rw [isZeroValid_iff, hlangComp, mem_bwComp]
        have h1 := isOneValid_iff.mp (h1all r ⟨_, ha⟩)
        simpa using h1
      have hn1' : ∃ rb, (langRel arity semComp rb).Nonempty ∧
          ¬ IsOneValid (langRel arity semComp rb) := by
        obtain ⟨ra, ⟨a, ha⟩, hra⟩ := h0all
        refine ⟨ra, ⟨fun k => !a k, by rw [hlangComp, mem_bwComp]; simpa using ha⟩,
          fun h1 => hra ?_⟩
        rw [isOneValid_iff, hlangComp, mem_bwComp] at h1
        rw [isZeroValid_iff]
        simpa using h1
      obtain ⟨G⟩ := mkCase2 semComp hNIM' hNA' h0all' hn1'
      -- Dualize `G` back to `sem` via `swap01CSP` + bit complement!
      have heval_dual : ∀ (F : CSP Rel ℕ) (σ : ℕ → Bool),
          (swap01CSP F).eval sem σ = F.eval semComp (fun v => !σ (swap01Var v)) := by
        intro F σ
        rw [swap01CSP_eval]
        induction F with
        | nil => simp [CSP.eval]
        | cons c cs ih =>
          simp only [CSP.eval, List.all_cons, Constraint.eval, semComp, List.map_map,
            Function.comp_def, Bool.not_not]
          change (sem c.rel (c.scope.map fun x => σ (swap01Var x)) &&
              CSP.eval sem (fun v => σ (swap01Var v)) cs) =
            (sem c.rel (c.scope.map fun x => σ (swap01Var x)) &&
              CSP.eval semComp (fun v => !σ (swap01Var v)) cs)
          rw [ih]
      let E' : NandOrEdgeGadget arity sem :=
        { useOr := !G.edge.useOr
          aux := G.edge.aux
          formula := swap01CSP G.edge.formula
          wf := swap01CSP_wf G.edge.wf
          vars_lt := swap01CSP_vars (by omega) G.edge.vars_lt
          spec_01 := fun x y => by
            have hcard : (Finset.univ.filter fun τ : Fin G.edge.aux → Bool =>
                (swap01CSP G.edge.formula).eval sem (fun v =>
                  if v = 0 then false else if v = 1 then true
                  else if v = 2 then x else if v = 3 then y
                  else if h : v - 4 < G.edge.aux then τ ⟨v - 4, h⟩ else false) = true).card =
                (Finset.univ.filter fun τ : Fin G.edge.aux → Bool =>
                  G.edge.formula.eval semComp (fun v =>
                    if v = 0 then false else if v = 1 then true
                    else if v = 2 then !x else if v = 3 then !y
                    else if h : v - 4 < G.edge.aux then τ ⟨v - 4, h⟩ else false) = true).card := by
              refine Finset.card_bij (fun τ _ => fun i => !τ i) (fun τ hτ => ?_)
                (fun τ₁ _ τ₂ _ h => funext fun i => by
                  have := congrFun h i
                  cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp [h1, h2] at this ⊢)
                (fun τ hτ => ⟨fun i => !τ i, ?_, funext fun i => by simp⟩)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_dual] at hτ ⊢
                refine (csp_eval_eq_of_eq_on_vars G.edge.formula _ _ fun v hv => ?_).trans hτ
                have hvlt := G.edge.vars_lt v hv
                rcases v with _ | _ | _ | _ | v'
                · simp [swap01Var]
                · simp [swap01Var]
                · simp [swap01Var]
                · simp [swap01Var]
                · simp [swap01Var, show v' < G.edge.aux by omega]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_dual] at hτ ⊢
                refine (csp_eval_eq_of_eq_on_vars G.edge.formula _ _ fun v hv => ?_).trans hτ
                have hvlt := G.edge.vars_lt v hv
                rcases v with _ | _ | _ | _ | v'
                · simp [swap01Var]
                · simp [swap01Var]
                · simp [swap01Var]
                · simp [swap01Var]
                · simp [swap01Var, show v' < G.edge.aux by omega]
            rw [hcard, G.edge.spec_01 (!x) (!y)]
            cases G.edge.useOr <;> cases x <;> cases y <;> rfl }
      refine ⟨⟨E', swap01CSP G.pinForm, swap01CSP_wf G.pinForm_wf,
        swap01CSP_vars le_rfl G.pinForm_vars,
        G.ampAux, swap01CSP G.ampForm, swap01CSP_wf G.ampForm_wf,
          swap01CSP_vars (by omega) G.ampForm_vars,
        G.ampNeeded, G.N₁, G.N₁_pos, G.ampNeeded_le, fun p => G.isGood (!p.2, !p.1),
        by simpa using G.good_01, fun p => !G.goodUseOr (!p.2, !p.1),
        fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
      · have hcard : (Finset.univ.filter fun τ : Fin E'.aux → Bool =>
            E'.formula.eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
              else if v = 2 then x else if v = 3 then y
              else if h : v - 4 < E'.aux then τ ⟨v - 4, h⟩ else false) = true).card =
            (Finset.univ.filter fun τ : Fin G.edge.aux → Bool =>
              G.edge.formula.eval semComp (fun v => if v = 0 then !b₁ else if v = 1 then !b₀
                else if v = 2 then !x else if v = 3 then !y
                else if h : v - 4 < G.edge.aux then τ ⟨v - 4, h⟩ else false) = true).card := by
          refine Finset.card_bij (fun τ _ => fun i => !τ i) (fun τ hτ => ?_)
            (fun τ₁ _ τ₂ _ h => funext fun i => by
              have := congrFun h i
              cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp [h1, h2] at this ⊢)
            (fun τ hτ => ⟨fun i => !τ i, ?_, funext fun i => by simp⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E', heval_dual] at hτ ⊢
            refine (csp_eval_eq_of_eq_on_vars G.edge.formula _ _ fun v hv => ?_).trans hτ
            have hvlt := G.edge.vars_lt v hv
            rcases v with _ | _ | _ | _ | v'
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var, show v' < G.edge.aux by omega]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E', heval_dual] at hτ ⊢
            refine (csp_eval_eq_of_eq_on_vars G.edge.formula _ _ fun v hv => ?_).trans hτ
            have hvlt := G.edge.vars_lt v hv
            rcases v with _ | _ | _ | _ | v'
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var, show v' < G.edge.aux by omega]
        rw [hcard, G.edge_spec_good (!b₁) (!b₀) hgood (!x) (!y)]
        cases G.goodUseOr (!b₁, !b₀) <;> cases x <;> cases y <;> rfl
      · have hpin_eq : (swap01CSP G.pinForm).eval sem (fun v => if v = 0 then b₀ else b₁) =
            G.pinForm.eval semComp (fun v => if v = 0 then !b₁ else !b₀) := by
          rw [heval_dual]
          refine csp_eval_eq_of_eq_on_vars _ _ _ fun v hv => ?_
          have hv2 := G.pinForm_vars v hv
          rcases v with _ | _ | v'
          · simp [swap01Var]
          · simp [swap01Var]
          · omega
        have hamp_eq : (Finset.univ.filter fun τ : Fin G.ampAux → Bool =>
            (swap01CSP G.ampForm).eval sem (fun v => if v = 0 then b₀ else if v = 1 then b₁
              else if h : v - 2 < G.ampAux then τ ⟨v - 2, h⟩ else false) = true).card =
            (Finset.univ.filter fun τ : Fin G.ampAux → Bool =>
              G.ampForm.eval semComp (fun v => if v = 0 then !b₁ else if v = 1 then !b₀
                else if h : v - 2 < G.ampAux then τ ⟨v - 2, h⟩ else false) = true).card := by
          refine Finset.card_bij (fun τ _ => fun i => !τ i) (fun τ hτ => ?_)
            (fun τ₁ _ τ₂ _ h => funext fun i => by
              have := congrFun h i
              cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp [h1, h2] at this ⊢)
            (fun τ hτ => ⟨fun i => !τ i, ?_, funext fun i => by simp⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_dual] at hτ ⊢
            refine (csp_eval_eq_of_eq_on_vars G.ampForm _ _ fun v hv => ?_).trans hτ
            have hvlt := G.ampForm_vars v hv
            rcases v with _ | _ | v'
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var, show v' < G.ampAux by omega]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_dual] at hτ ⊢
            refine (csp_eval_eq_of_eq_on_vars G.ampForm _ _ fun v hv => ?_).trans hτ
            have hvlt := G.ampForm_vars v hv
            rcases v with _ | _ | v'
            · simp [swap01Var]
            · simp [swap01Var]
            · simp [swap01Var, show v' < G.ampAux by omega]
        have hspec := G.pin_amp_spec (!b₁) (!b₀)
        dsimp only at hspec ⊢
        rw [hpin_eq, hamp_eq]
        exact hspec
    · -- Case 1: `¬0`-valid AND `¬1`-valid among nonempty relations! Zero amplifier needed!
      push Not at h0all h1all
      obtain ⟨E⟩ := exists_nandOrEdgeGadget hNotIM hNotAff
      by_cases hboth : ∃ rc : Rel, (langRel arity sem rc).Nonempty ∧
          ¬ IsZeroValid (langRel arity sem rc) ∧ ¬ IsOneValid (langRel arity sem rc)
      · obtain ⟨rc, ⟨a, ha⟩, h0c, h1c⟩ := hboth
        let cPin : Constraint Rel ℕ := ⟨rc, List.ofFn fun k => if a k then 1 else 0⟩
        have hcPin_00 : cPin.eval sem (fun _ => false) = false := by
          rw [Bool.eq_false_iff]; intro h; apply h0c
          have h1 : CSP.eval sem (fun _ => false) ([cPin] : CSP Rel ℕ) = true := by
            simp [CSP.eval, h]
          dsimp only [cPin] at h1; rw [eval_single_ofFn] at h1; exact h1
        have hcPin_11 : cPin.eval sem (fun _ => true) = false := by
          rw [Bool.eq_false_iff]; intro h; apply h1c
          have h1 : CSP.eval sem (fun _ => true) ([cPin] : CSP Rel ℕ) = true := by
            simp [CSP.eval, h]
          dsimp only [cPin] at h1; rw [eval_single_ofFn] at h1; exact h1
        have hcPin_01 : cPin.eval sem (fun v => if v = 0 then false else true) = true := by
          have h1 : CSP.eval sem (fun v => if v = 0 then false else true) ([cPin] : CSP Rel ℕ) =
              true := by
            dsimp only [cPin]; rw [eval_single_ofFn]; convert ha using 1
            funext k; cases a k <;> rfl
          simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true] at h1; exact h1
        by_cases hcomp : ∀ r : Rel, ∀ x : Fin (arity r) → Bool,
            x ∈ langRel arity sem r ↔ (fun k => !x k) ∈ langRel arity sem r
        · -- Complement-closed: `good = {(0, 1), (1, 0)}`, `cPin` kills `(0, 0)` and `(1, 1)`.
          have hcPin_10 : cPin.eval sem (fun v => if v = 0 then true else false) = true := by
            have h1 : CSP.eval sem (fun v => if v = 0 then true else false) ([cPin] : CSP Rel ℕ) =
                true := by
              dsimp only [cPin]; rw [eval_single_ofFn]; convert (hcomp rc a).mp ha using 1
              funext k; cases a k <;> rfl
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true] at h1; exact h1
          refine ⟨⟨E, [cPin], fun c hc => by
              simp only [List.mem_singleton] at hc; subst hc; simp [cPin],
            fun v hv => by
              simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil, cPin,
                List.mem_ofFn] at hv
              obtain ⟨k, rfl⟩ := hv; cases a k <;> simp,
            0, [], (fun _ hc => nomatch hc), (fun _ hv => nomatch hv), false, 1, le_rfl, (by simp),
            fun p => p.1 != p.2, rfl, fun p => if p.1 then !E.useOr else E.useOr,
            fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
          · cases b₀ <;> cases b₁ <;> simp at hgood
            · simpa using E.spec_01 x y
            · have hcard : (Finset.univ.filter fun τ : Fin E.aux → Bool =>
                  E.formula.eval sem (fun v => if v = 0 then true else if v = 1 then false
                    else if v = 2 then x else if v = 3 then y
                    else if h : v - 4 < E.aux then τ ⟨v - 4, h⟩ else false) = true).card =
                  (Finset.univ.filter fun τ : Fin E.aux → Bool =>
                    E.formula.eval sem (fun v => if v = 0 then false else if v = 1 then true
                      else if v = 2 then !x else if v = 3 then !y
                      else if h : v - 4 < E.aux then τ ⟨v - 4, h⟩ else false) = true).card := by
                refine Finset.card_bij (fun τ _ => fun i => !τ i) (fun τ hτ => ?_)
                  (fun τ₁ _ τ₂ _ h => funext fun i => by
                    have := congrFun h i
                    cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp [h1, h2] at this ⊢)
                  (fun τ hτ => ⟨fun i => !τ i, ?_, funext fun i => by simp⟩)
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                  rw [← csp_eval_comp_of_closed hcomp E.wf] at hτ
                  refine (csp_eval_eq_of_eq_on_vars E.formula _ _ fun v hv => ?_).trans hτ
                  have hvlt := E.vars_lt v hv
                  rcases v with _ | _ | _ | _ | v'
                  · simp
                  · simp
                  · simp
                  · simp
                  · simp [show v' < E.aux by omega]
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                  rw [← csp_eval_comp_of_closed hcomp E.wf]
                  refine (csp_eval_eq_of_eq_on_vars E.formula _ _ fun v hv => ?_).trans hτ
                  have hvlt := E.vars_lt v hv
                  rcases v with _ | _ | _ | _ | v'
                  · simp
                  · simp
                  · simp
                  · simp
                  · simp [show v' < E.aux by omega]
              rw [hcard, E.spec_01 (!x) (!y)]
              cases E.useOr <;> cases x <;> cases y <;> rfl
          · dsimp only
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true]
            cases b₀ <;> cases b₁
            · left; simp [hcPin_00]
            · rw [hcPin_01]; simp
            · rw [hcPin_10]; simp
            · left; simp [hcPin_11]
        · -- Some `rd` is not complement-closed: `cPin ∧ cAsym` forces `(0, 1)` uniquely!
          push Not at hcomp
          have hdir : ∃ (rd : Rel) (d : Fin (arity rd) → Bool),
              d ∈ langRel arity sem rd ∧ (fun k => !d k) ∉ langRel arity sem rd := by
            obtain ⟨rd, d, hd⟩ := hcomp
            rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨rd, d, h1, h2⟩
            · exact ⟨rd, fun k => !d k, h2, by simpa using h1⟩
          obtain ⟨rd, d, hd_in, hd_out⟩ := hdir
          let cAsym : Constraint Rel ℕ := ⟨rd, List.ofFn fun k => if d k then 1 else 0⟩
          have hcAsym_01 : cAsym.eval sem (fun v => if v = 0 then false else true) = true := by
            have h1 : CSP.eval sem (fun v => if v = 0 then false else true)
                ([cAsym] : CSP Rel ℕ) = true := by
              dsimp only [cAsym]; rw [eval_single_ofFn]; convert hd_in using 1
              funext k; cases d k <;> rfl
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true] at h1; exact h1
          have hcAsym_10 : cAsym.eval sem (fun v => if v = 0 then true else false) = false := by
            rw [Bool.eq_false_iff]; intro h; apply hd_out
            have h1 : CSP.eval sem (fun v => if v = 0 then true else false)
                ([cAsym] : CSP Rel ℕ) = true := by
              simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, h]
            dsimp only [cAsym] at h1; rw [eval_single_ofFn] at h1
            convert h1 using 1; funext k; cases d k <;> rfl
          refine ⟨⟨E, [cPin, cAsym], fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl <;> simp [cPin, cAsym],
            fun v hv => by
              simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_append, cPin, cAsym, List.mem_ofFn] at hv
              rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · cases a k <;> simp
              · cases d k <;> simp,
            0, [], (fun _ hc => nomatch hc), (fun _ hv => nomatch hv), false, 1, le_rfl, (by simp),
            fun p => !p.1 && p.2, rfl, fun _ => E.useOr,
            fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
          · cases b₀ <;> cases b₁ <;> simp at hgood; exact E.spec_01 x y
          · dsimp only
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true]
            cases b₀ <;> cases b₁
            · left; simp [hcPin_00]
            · rw [hcPin_01, hcAsym_01]; simp
            · left; rw [hcAsym_10]; simp
            · left; simp [hcPin_11]
      · -- No nonempty relation fails both: `ra` is `1`-valid/`¬0`-valid, `rb` is `0`-valid/`¬1`.
        push Not at hboth
        obtain ⟨ra, hra_ne, hra_n0⟩ := h0all
        obtain ⟨rb, hrb_ne, hrb_n1⟩ := h1all
        have hra_1 : IsOneValid (langRel arity sem ra) := hboth ra hra_ne hra_n0
        have hrb_0 : IsZeroValid (langRel arity sem rb) := by
          by_contra h; exact hrb_n1 (hboth rb hrb_ne h)
        let cA : Constraint Rel ℕ := ⟨ra, List.ofFn fun _ : Fin (arity ra) => 1⟩
        let cB : Constraint Rel ℕ := ⟨rb, List.ofFn fun _ : Fin (arity rb) => 0⟩
        have hcA_eval : ∀ b₀ b₁ : Bool,
            cA.eval sem (fun v => if v = 0 then b₀ else b₁) = b₁ := by
          intro b₀ b₁
          cases b₁
          · rw [Bool.eq_false_iff]; intro h; apply hra_n0
            have h1 : CSP.eval sem (fun v => if v = 0 then b₀ else false)
                ([cA] : CSP Rel ℕ) = true := by
              simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, h]
            dsimp only [cA] at h1; rw [eval_single_ofFn] at h1; exact h1
          · have h1 : CSP.eval sem (fun v => if v = 0 then b₀ else true)
                ([cA] : CSP Rel ℕ) = true := by
              dsimp only [cA]; rw [eval_single_ofFn]; exact hra_1
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true] at h1; exact h1
        have hcB_eval : ∀ b₀ b₁ : Bool,
            cB.eval sem (fun v => if v = 0 then b₀ else b₁) = !b₀ := by
          intro b₀ b₁
          cases b₀
          · have h1 : CSP.eval sem (fun v => if v = 0 then false else b₁)
                ([cB] : CSP Rel ℕ) = true := by
              dsimp only [cB]; rw [eval_single_ofFn]; exact hrb_0
            simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true] at h1; exact h1
          · rw [Bool.not_true, Bool.eq_false_iff]; intro h; apply hrb_n1
            have h1 : CSP.eval sem (fun v => if v = 0 then true else b₁)
                ([cB] : CSP Rel ℕ) = true := by
              simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, h]
            dsimp only [cB] at h1; rw [eval_single_ofFn] at h1; exact h1
        refine ⟨⟨E, [cA, cB], fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> simp [cA, cB],
          fun v hv => by
            simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, cA, cB, List.mem_ofFn] at hv
            rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega,
          0, [], (fun _ hc => nomatch hc), (fun _ hv => nomatch hv), false, 1, le_rfl, (by simp),
          fun p => !p.1 && p.2, rfl, fun _ => E.useOr,
          fun b₀ b₁ hgood x y => ?_, fun b₀ b₁ => ?_⟩⟩
        · cases b₀ <;> cases b₁ <;> simp at hgood; exact E.spec_01 x y
        · dsimp only
          simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, hcA_eval, hcB_eval]
          cases b₀ <;> cases b₁ <;> simp


end Papers.arxiv_1001_4987
