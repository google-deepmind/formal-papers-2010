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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Ring

/-!
# Simulating equality: uniform binary cycle gadgets and Lemma 7 (Section 4)

This module defines `BinaryEqGadget` — a uniform two-port `(Γ ∪ Γ_pin)` cycle template with port
degree `≤ 1`, internal degree `≤ 2`, equal positive multiplicity `m ≥ 1` on `(0, 0)` and `(1, 1)`,
and `0` extensions on `(1, 0)` — proves that every `BinaryEqGadget` uniformly `d`-simulates
equality for all `d ≥ 3`, and establishes **Lemma 7** (`lemma:proj-eq`, `dyer.tex:671-739`).

## Main definitions

* `Papers.arxiv_1001_4987.BinaryEqGadget`: uniform binary cycle gadget for `d`-simulating
  equality (`d ≥ 3`).

## Main results

* `Papers.arxiv_1001_4987.BinaryEqGadget.toDSimulatesEq`: every `BinaryEqGadget` yields
  `DSimulatesEq d` for all `d ≥ 3`.
* `Papers.arxiv_1001_4987.lemma_proj_eq_gadget`, `Papers.arxiv_1001_4987.lemma_proj_eq`:
  **Lemma 7**.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Logic.PL

/-! ### Uniform binary cycle gadgets for `d`-simulating equality (`d ≥ 3`) -/

/-- A fixed `(Γ ∪ Γ_pin)`-CSP template on `2 + auxVars` variables (ports `0, 1`, auxiliary
variables `2, ..., 2 + auxVars - 1`) whose `k`-fold cycle `d`-simulates `R_{=,k}` with exact
multiplicity `mult ^ k` for every `k ≥ 2` and `d ≥ 3`. -/
structure BinaryEqGadget {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) where
  /-- Number of auxiliary variables (`2, ..., 2 + auxVars - 1`). -/
  auxVars : ℕ
  /-- The gadget CSP formula. -/
  formula : CSP (WithPins Rel) ℕ
  /-- Exact multiplicity for `(0, 0)` and `(1, 1)` port settings. -/
  mult : ℕ
  /-- Multiplicity is at least `1`. -/
  mult_pos : 1 ≤ mult
  /-- All constraints have exact arity. -/
  wf : formula.WellFormed (withPinsArity arity)
  /-- All variables lie in `< 2 + auxVars`. -/
  vars_lt : ∀ v ∈ formula.vars, v < 2 + auxVars
  /-- Port `0` occurs at most once. -/
  port0_deg : formula.vars.count 0 ≤ 1
  /-- Port `1` occurs at most once. -/
  port1_deg : formula.vars.count 1 ≤ 1
  /-- Every auxiliary variable occurs at most twice (so `≤ d` for all `d ≥ 2`). -/
  aux_deg : ∀ v, 2 ≤ v → formula.vars.count v ≤ 2
  /-- Number of auxiliary extensions for `(port0 = false, port1 = false)` equals `mult`. -/
  card_00 :
    (Finset.univ.filter fun τ : Fin auxVars → Bool =>
      formula.eval (withPinsSem sem)
        (fun v => if v = 0 then false else if v = 1 then false
          else if h : v - 2 < auxVars then τ ⟨v - 2, h⟩ else false) = true).card = mult
  /-- Number of auxiliary extensions for `(port0 = true, port1 = true)` equals `mult`. -/
  card_11 :
    (Finset.univ.filter fun τ : Fin auxVars → Bool =>
      formula.eval (withPinsSem sem)
        (fun v => if v = 0 then true else if v = 1 then true
          else if h : v - 2 < auxVars then τ ⟨v - 2, h⟩ else false) = true).card = mult
  /-- No auxiliary extension satisfies `(port0 = true, port1 = false)`. -/
  no_10 :
    ∀ τ : Fin auxVars → Bool,
      formula.eval (withPinsSem sem)
        (fun v => if v = 0 then true else if v = 1 then false
          else if h : v - 2 < auxVars then τ ⟨v - 2, h⟩ else false) = false

namespace BinaryEqGadget

/-- Map a `BinaryEqGadget` across a language homomorphism preserving arities and semantics. -/
def mapLang {Rel₁ Rel₂ : Type} {ar₁ : Rel₁ → ℕ} {sem₁ : Rel₁ → List Bool → Bool}
    {ar₂ : Rel₂ → ℕ} {sem₂ : Rel₂ → List Bool → Bool}
    (f : Rel₁ → Rel₂) (har : ∀ r, ar₂ (f r) = ar₁ r)
    (hsem : ∀ r xs, sem₂ (f r) xs = sem₁ r xs)
    (G : BinaryEqGadget ar₁ sem₁) : BinaryEqGadget ar₂ sem₂ := by
  let liftPin : WithPins Rel₁ → WithPins Rel₂
    | .base r => .base (f r)
    | .pinZero => .pinZero
    | .pinOne => .pinOne
  let F' : CSP (WithPins Rel₂) ℕ := G.formula.map fun c => ⟨liftPin c.rel, c.scope⟩
  have hvars : F'.vars = G.formula.vars := by
    simp [F', CSP.vars, List.flatMap_map]
  have heval : ∀ σ : ℕ → Bool,
      F'.eval (withPinsSem sem₂) σ = G.formula.eval (withPinsSem sem₁) σ := by
    intro σ
    simp only [F', CSP.eval, List.all_map]
    congr 1; funext c
    cases hr : c.rel with
    | base r => simp [Function.comp_apply, Constraint.eval, liftPin, hr, hsem]
    | pinZero =>
      simp only [Function.comp_apply, Constraint.eval, liftPin, hr]
      cases c.scope.map σ with
      | nil => rfl
      | cons b bs => cases b <;> cases bs <;> rfl
    | pinOne =>
      simp only [Function.comp_apply, Constraint.eval, liftPin, hr]
      cases c.scope.map σ with
      | nil => rfl
      | cons b bs => cases b <;> cases bs <;> rfl
  refine ⟨G.auxVars, F', G.mult, G.mult_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0 := G.wf c₀ hc₀
    cases hr : c₀.rel with
    | base r => simpa [liftPin, har, hr] using h0
    | pinZero => simpa [liftPin, hr] using h0
    | pinOne => simpa [liftPin, hr] using h0
  · rw [hvars]; exact G.vars_lt
  · rw [hvars]; exact G.port0_deg
  · rw [hvars]; exact G.port1_deg
  · rw [hvars]; exact G.aux_deg
  · simpa only [heval] using G.card_00
  · simpa only [heval] using G.card_11
  · intro τ; rw [heval]; exact G.no_10 τ

/-- Build a `k`-cycle CSP instance from a `BinaryEqGadget` on `k + k * G.auxVars` variables,
where ports are `0, ..., k - 1` and copy `i` (`0 ≤ i < k`) connects port `i` to port `(i + 1) % k`
using fresh auxiliary variables `k + i * G.auxVars, ..., k + (i + 1) * G.auxVars - 1`. -/
def cycleFormula {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (G : BinaryEqGadget arity sem) (k : ℕ) : CSP (WithPins Rel) ℕ :=
  (List.range k).flatMap fun i =>
    G.formula.relabel fun v =>
      if v = 0 then i
      else if v = 1 then (i + 1) % k
      else k + i * G.auxVars + (v - 2)

private theorem count_relabel_le_of_inj {Rel : Type} {N : ℕ} (F : CSP Rel ℕ) (ρ : ℕ → ℕ)
    (hsub : ∀ v ∈ F.vars, v < N) (hinj : ∀ u < N, ∀ v < N, ρ u = ρ v → u = v) (w : ℕ) :
    (F.relabel ρ).vars.count w ≤
      if h : ∃ u < N, ρ u = w then F.vars.count (Classical.choose h) else 0 := by
  classical
  rw [CSP.vars_relabel]
  split_ifs with h
  · obtain ⟨hu₀, hwu⟩ := Classical.choose_spec h
    set u := Classical.choose h
    have hcnt : ∀ l : List ℕ, (∀ v ∈ l, v < N) → (l.map ρ).count (ρ u) = l.count u := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha : a < N := hl a (List.mem_cons_self ..)
        have htl : ∀ v ∈ tl, v < N := fun v hv => hl v (List.mem_cons_of_mem a hv)
        simp only [List.map_cons, List.count_cons, ih htl]
        by_cases h1 : a = u
        · subst h1; simp
        · have h2 : ρ a ≠ ρ u := fun heq => h1 (hinj a ha u hu₀ heq)
          simp [h1, h2]
    rw [← hwu]
    exact le_of_eq (hcnt F.vars hsub)
  · have hnot : w ∉ F.vars.map ρ := by
      rintro hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      exact h ⟨u, hsub u hu, rfl⟩
    rw [List.count_eq_zero.mpr hnot]

/-- Any `BinaryEqGadget` implies `DSimulatesEq d arity sem` for all `d ≥ 3`. -/
theorem toDSimulatesEq {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (G : BinaryEqGadget arity sem) {d : ℕ} (hd : 3 ≤ d) :
    DSimulatesEq d arity sem := by
  classical
  intro k hk
  let ℓ := k + k * G.auxVars
  let F := G.cycleFormula k
  let m := G.mult ^ k
  have hm_pos : 1 ≤ m := one_le_pow₀ G.mult_pos
  let ρ (i : ℕ) (v : ℕ) : ℕ :=
    if v = 0 then i
    else if v = 1 then (i + 1) % k
    else k + i * G.auxVars + (v - 2)
  have hρ_inj : ∀ i < k, ∀ u < 2 + G.auxVars, ∀ v < 2 + G.auxVars,
      ρ i u = ρ i v → u = v := by
    intro i hi u hu v hv heq
    have hne_mod : i ≠ (i + 1) % k := by
      by_cases hlast : i + 1 < k
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have : i + 1 = k := by omega
        rw [this, Nat.mod_self]; omega
    have hmod_lt : (i + 1) % k < k := Nat.mod_lt _ (by omega)
    dsimp only [ρ] at heq
    split_ifs at heq <;> omega
  have hρ_lt : ∀ i < k, ∀ v < 2 + G.auxVars, ρ i v < ℓ := by
    intro i hi v hv
    dsimp only [ρ, ℓ]
    split_ifs with h1 h2
    · omega
    · have : (i + 1) % k < k := Nat.mod_lt _ (by omega); omega
    · have h1' : i * G.auxVars + G.auxVars ≤ k * G.auxVars := by
        calc i * G.auxVars + G.auxVars = (i + 1) * G.auxVars := by ring
          _ ≤ k * G.auxVars := Nat.mul_le_mul_right _ (by omega)
      omega
  have hflat_assoc : ∀ (l : List ℕ) (f : ℕ → List (Constraint (WithPins Rel) ℕ)),
      (l.flatMap f).flatMap Constraint.scope =
        l.flatMap fun i => (f i).flatMap Constraint.scope := by
    intro l f
    induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_append, ih]
  have hF_vars_eq : F.vars = (List.range k).flatMap fun i => (G.formula.relabel (ρ i)).vars :=
    hflat_assoc (List.range k) (fun i => G.formula.relabel (ρ i))
  have hlist_sum_range : ∀ (n : ℕ) (f : ℕ → ℕ),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have hcount_flat : ∀ (l : List ℕ) (g : ℕ → List ℕ) (w : ℕ),
      (l.flatMap g).count w = (l.map fun i => (g i).count w).sum := by
    intro l g w
    induction l with
    | nil => simp
    | cons a tl ih => simp [List.count_append, ih]
  have hcount_copy : ∀ i < k, ∀ w : ℕ,
      ((G.formula.relabel (ρ i)).vars).count w ≤
        (if w = i then 1 else 0) + (if w = (i + 1) % k then 1 else 0) +
        (if k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars then 2 else 0) := by
    intro i hi w
    have hle := count_relabel_le_of_inj G.formula (ρ i) G.vars_lt (hρ_inj i hi) w
    split_ifs at hle with hex
    · obtain ⟨hu_lt, hu_eq⟩ := Classical.choose_spec hex
      set u := Classical.choose hex
      rcases u with _ | _ | u'
      · have hwi : w = i := by simpa [ρ] using hu_eq.symm
        have hp0 := G.port0_deg
        rw [hwi] at hle ⊢; simp only [↓reduceIte]; omega
      · have hwm : w = (i + 1) % k := by simpa [ρ] using hu_eq.symm
        have hp1 := G.port1_deg
        have h01 : (0 + 1 : ℕ) = 1 := rfl
        rw [h01] at hle
        rw [hwm] at hle ⊢; simp only [↓reduceIte]; omega
      · have hwv : w = k + i * G.auxVars + u' := by simpa [ρ] using hu_eq.symm
        have hu'_lt : u' < G.auxVars := by omega
        have hlo : k + i * G.auxVars ≤ w := by omega
        have hhi : w < k + (i + 1) * G.auxVars := by
          have : (i + 1) * G.auxVars = i * G.auxVars + G.auxVars := by ring
          omega
        have haux := G.aux_deg (u' + 2) (by omega)
        have hcnt_eq : G.formula.vars.count (u' + 1 + 1) = G.formula.vars.count (u' + 2) := rfl
        simp only [hlo, hhi, and_self, ↓reduceIte]
        omega
    · omega
  have hdeg_port : ∀ w < k, F.vars.count w ≤ 2 := by
    intro w hw
    rw [hF_vars_eq, hcount_flat]
    let predW : ℕ := if w = 0 then k - 1 else w - 1
    have hpred_lt : predW < k := by dsimp only [predW]; split_ifs <;> omega
    have hpred_mod : (predW + 1) % k = w := by
      dsimp only [predW]
      split_ifs with h0
      · subst h0; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hw]
    have hle_sum :
        ((List.range k).map fun i => ((G.formula.relabel (ρ i)).vars).count w).sum ≤
        ((List.range k).map fun i => (if w = i then 1 else 0) +
          (if w = (i + 1) % k then 1 else 0)).sum := by
      refine List.sum_le_sum fun i hi => ?_
      have hik := List.mem_range.mp hi
      have hc := hcount_copy i hik w
      have hnot : ¬ (k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars) := by omega
      simp only [hnot, ↓reduceIte, add_zero] at hc
      exact hc
    have hsum1 : ((List.range k).map fun i => if w = i then 1 else 0).sum = 1 := by
      rw [hlist_sum_range, Finset.sum_eq_single w]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hw) h
    have hsum2 : ((List.range k).map fun i => if w = (i + 1) % k then 1 else 0).sum = 1 := by
      rw [hlist_sum_range, Finset.sum_eq_single predW]
      · simp [hpred_mod]
      · intro i hi hne
        have hik := Finset.mem_range.mp hi
        have hne_mod : w ≠ (i + 1) % k := by
          intro heq
          apply hne
          by_cases hlast : i + 1 < k
          · rw [Nat.mod_eq_of_lt hlast] at heq
            dsimp only [predW]; split_ifs <;> omega
          · have hi1 : i + 1 = k := by omega
            rw [hi1, Nat.mod_self] at heq
            dsimp only [predW]; split_ifs; omega
        simp [hne_mod]
      · intro h; exact absurd (Finset.mem_range.mpr hpred_lt) h
    have hsplit_sum :
        ((List.range k).map fun i => (if w = i then 1 else 0) +
          (if w = (i + 1) % k then 1 else 0)).sum =
        ((List.range k).map fun i => if w = i then 1 else 0).sum +
        ((List.range k).map fun i => if w = (i + 1) % k then 1 else 0).sum := by
      simp only [hlist_sum_range, Finset.sum_add_distrib]
    omega
  have hdeg_aux : ∀ w, k ≤ w → F.vars.count w ≤ 2 := by
    intro w hw
    rw [hF_vars_eq, hcount_flat]
    by_cases ha0 : G.auxVars = 0
    · have hzero : ∀ i ∈ List.range k, ((G.formula.relabel (ρ i)).vars).count w = 0 := by
        intro i hi
        have hc := hcount_copy i (List.mem_range.mp hi) w
        have h1 : w ≠ i := by have := List.mem_range.mp hi; omega
        have h2 : w ≠ (i + 1) % k := by
          have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega
        have h3 : ¬ (k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars) := by simp [ha0]
        simp only [h1, h2, h3, ↓reduceIte, add_zero] at hc
        omega
      have : ((List.range k).map fun i =>
          ((G.formula.relabel (ρ i)).vars).count w).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        rintro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hzero i hi
      omega
    · have hle_sum :
          ((List.range k).map fun i => ((G.formula.relabel (ρ i)).vars).count w).sum ≤
          ((List.range k).map fun i =>
            if k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars then 2 else 0).sum := by
        refine List.sum_le_sum fun i hi => ?_
        have hik := List.mem_range.mp hi
        have hc := hcount_copy i hik w
        have h1 : w ≠ i := by omega
        have h2 : w ≠ (i + 1) % k := by
          have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega
        simp only [h1, h2, ↓reduceIte, zero_add] at hc
        exact hc
      set i₀ := (w - k) / G.auxVars
      have hsum_le : ((List.range k).map fun i =>
          if k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars then 2 else 0).sum ≤ 2 := by
        rw [hlist_sum_range]
        by_cases hi₀ : i₀ < k
        · rw [Finset.sum_eq_single i₀]
          · split_ifs <;> omega
          · intro i _ hne
            have hnot : ¬ (k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars) := by
              rintro ⟨hlo, hhi⟩
              apply hne
              have hpos : 0 < G.auxVars := Nat.pos_of_ne_zero ha0
              have hge := (Nat.le_div_iff_mul_le hpos).mpr (by omega : i * G.auxVars ≤ w - k)
              have hlt := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega : w - k < (i + 1) * G.auxVars)
              omega
            simp [hnot]
          · intro h; exact absurd (Finset.mem_range.mpr hi₀) h
        · have hzero : ∀ i ∈ Finset.range k,
              (if k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars then 2 else 0) = 0 := by
            intro i hi
            have hik := Finset.mem_range.mp hi
            have hnot : ¬ (k + i * G.auxVars ≤ w ∧ w < k + (i + 1) * G.auxVars) := by
              rintro ⟨hlo, hhi⟩
              apply hi₀
              have hpos : 0 < G.auxVars := Nat.pos_of_ne_zero ha0
              have hlt : (w - k) / G.auxVars < i + 1 :=
                (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
              omega
            simp [hnot]
          rw [Finset.sum_eq_zero hzero]; omega
      omega
  have haux_lt : ∀ i < k, ∀ t < G.auxVars, k + i * G.auxVars + t < ℓ := by
    intro i hi t ht
    have h1 : i * G.auxVars + G.auxVars ≤ k * G.auxVars := by
      calc i * G.auxVars + G.auxVars = (i + 1) * G.auxVars := by ring
        _ ≤ k * G.auxVars := Nat.mul_le_mul_right _ (by omega)
    dsimp only [ℓ]; omega
  -- Evaluation characterization of `F`.
  have hF_eval : ∀ σ : Fin ℓ → Bool,
      F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ↔
      ∀ i (hi : i < k),
        G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then σ ⟨i, by omega⟩
            else if v = 1 then
              σ ⟨(i + 1) % k, by have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega⟩
            else if h : v - 2 < G.auxVars then
              σ ⟨k + i * G.auxVars + (v - 2), haux_lt i hi (v - 2) h⟩
            else false) = true := by
    intro σ
    simp only [F, cycleFormula, CSP.eval, List.all_flatMap]
    rw [List.all_eq_true]
    simp only [List.mem_range]
    refine forall₂_congr fun i hi => ?_
    change (G.formula.relabel (ρ i)).eval (withPinsSem sem) _ = true ↔ _
    rw [CSP.eval_relabel]
    refine Eq.congr_left (CSP.eval_congr fun v hv => ?_)
    have hv_lt := G.vars_lt v hv
    have hρv := hρ_lt i hi v hv_lt
    simp only [Function.comp_apply, hρv, ↓reduceDIte]
    rcases v with _ | _ | v'
    · simp [ρ]
    · simp [ρ]
    · have hv' : v' < G.auxVars := by omega
      simp [ρ, hv']
  -- Constant-port characterization: `no_10` forces all ports equal around the `k`-cycle.
  have hports_eq : ∀ σ : Fin ℓ → Bool,
      F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true →
      (∀ i : Fin ℓ, i.val < k → σ i = false) ∨ (∀ i : Fin ℓ, i.val < k → σ i = true) := by
    intro σ hsat
    have hall := (hF_eval σ).mp hsat
    have himp : ∀ i (hi : i < k),
        σ ⟨i, by omega⟩ = true →
        σ ⟨(i + 1) % k, by have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega⟩ = true := by
      intro i hi hti
      by_contra hnf
      have hfi : σ ⟨(i + 1) % k,
          by have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega⟩ = false :=
        Bool.eq_false_iff.mpr hnf
      let τ : Fin G.auxVars → Bool := fun j =>
        σ ⟨k + i * G.auxVars + j.val, haux_lt i hi j.val j.2⟩
      have hno := G.no_10 τ
      have hyes := hall i hi
      have heq_f : G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then true else if v = 1 then false
            else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true := by
        refine (CSP.eval_congr fun v _ => ?_).trans hyes
        rcases v with _ | _ | v'
        · simp [hti]
        · simp [hfi]
        · simp [τ]
      rw [hno] at heq_f
      exact Bool.false_ne_true heq_f
    by_cases hex : ∃ i : Fin k, σ ⟨i.val, by omega⟩ = true
    · right
      obtain ⟨i₀, hi₀⟩ := hex
      have hwalk : ∀ t : ℕ, σ ⟨(i₀.val + t) % k, by
          have := Nat.mod_lt (i₀.val + t) (by omega : 0 < k); omega⟩ = true := by
        intro t
        induction t with
        | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hi₀
        | succ t ih =>
          have hstep := himp ((i₀.val + t) % k) (Nat.mod_lt _ (by omega)) ih
          have hmod : ((i₀.val + t) % k + 1) % k = (i₀.val + (t + 1)) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          simpa only [hmod] using hstep
      intro j hj
      let t := (j.val + k - i₀.val) % k
      have hmod : (i₀.val + t) % k = j.val := by
        dsimp only [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i₀.val + (j.val + k - i₀.val) = j.val + k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hw := hwalk t
      simpa only [hmod] using hw
    · left
      push Not at hex
      intro j hj
      exact Bool.eq_false_iff.mpr (hex ⟨j.val, hj⟩)
  have haux_pos_of_ge : ∀ x : Fin ℓ, ¬ (x.val < k) → 0 < G.auxVars := by
    intro x hx
    by_contra h0; push Not at h0
    have h0' : G.auxVars = 0 := Nat.eq_zero_of_le_zero h0
    have hxlt : x.val < k + k * G.auxVars := x.2
    have hmul : k * G.auxVars = 0 := by rw [h0', mul_zero]
    omega
  -- Exact count `G.mult ^ k` for constant port value `c : Bool`.
  have hcard_const : ∀ c : Bool,
      (Finset.univ.filter fun σ : Fin ℓ → Bool =>
        F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
        ∀ i : Fin ℓ, i.val < k → σ i = c).card =
      (Finset.univ.filter fun τ : Fin G.auxVars → Bool =>
        G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then c else if v = 1 then c
            else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true).card ^ k := by
    intro c
    let eAux : (Fin k → Fin G.auxVars → Bool) ↪ (Fin ℓ → Bool) :=
      ⟨fun ts x =>
        if h : x.val < k then c
        else
          have hpos : 0 < G.auxVars := haux_pos_of_ge x h
          have hi : (x.val - k) / G.auxVars < k := by
            refine (Nat.div_lt_iff_lt_mul hpos).mpr ?_
            have := x.2; dsimp only [ℓ] at this; omega
          ts ⟨(x.val - k) / G.auxVars, hi⟩ ⟨(x.val - k) % G.auxVars, Nat.mod_lt _ hpos⟩,
       fun ts₁ ts₂ heq => by
        funext i j
        have hpos : 0 < G.auxVars := Nat.pos_of_ne_zero fun h0 => by
          have := j.2; omega
        have hxlt : k + i.val * G.auxVars + j.val < ℓ := haux_lt i.val i.2 j.val j.2
        have hval := congrFun heq ⟨k + i.val * G.auxVars + j.val, hxlt⟩
        have hnot : ¬ (k + i.val * G.auxVars + j.val < k) := by omega
        have hsub : k + i.val * G.auxVars + j.val - k = i.val * G.auxVars + j.val := by omega
        have hdiv : (i.val * G.auxVars + j.val) / G.auxVars = i.val := by
          rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (i.val * G.auxVars + j.val) % G.auxVars = j.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        simp only [hnot, ↓reduceDIte, hsub, hdiv, hmod] at hval
        exact hval⟩
    set GoodOne : Finset (Fin G.auxVars → Bool) := Finset.univ.filter fun τ =>
      G.formula.eval (withPinsSem sem)
        (fun v => if v = 0 then c else if v = 1 then c
          else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true
    have hpi : (Fintype.piFinset fun _ : Fin k => GoodOne).card = GoodOne.card ^ k :=
      Fintype.card_piFinset_const _ _
    rw [← hpi]
    symm
    refine Finset.card_bij (fun ts _ => eAux ts) (fun ts hts => ?_)
      (fun _ _ _ _ h => eAux.injective h) (fun σ hσ => ?_)
    · simp only [Fintype.mem_piFinset, GoodOne, Finset.mem_filter, Finset.mem_univ, true_and] at hts
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hF_eval (eAux ts)).mpr fun i hi => ?_, fun j hj => by simp [eAux, hj]⟩
      refine (CSP.eval_congr fun v _ => ?_).trans (hts ⟨i, hi⟩)
      rcases v with _ | _ | v'
      · simp [eAux, hi]
      · have hmod := Nat.mod_lt (i + 1) (by omega : 0 < k)
        simp [eAux, hmod]
      · by_cases hv' : v' < G.auxVars
        · have hpos : 0 < G.auxVars := by omega
          have hnot : ¬ (k + i * G.auxVars + v' < k) := by omega
          have hsub : k + i * G.auxVars + v' - k = i * G.auxVars + v' := by omega
          have hdiv : (i * G.auxVars + v') / G.auxVars = i := by
            rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hv', add_zero]
          have hmod : (i * G.auxVars + v') % G.auxVars = v' := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
          simp [eAux, hv', hnot, hsub, hdiv, hmod]
        · simp [hv']
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨hsat, hc⟩ := hσ
      let ts : Fin k → Fin G.auxVars → Bool := fun i j =>
        σ ⟨k + i.val * G.auxVars + j.val, haux_lt i.val i.2 j.val j.2⟩
      refine ⟨ts, ?_, ?_⟩
      · simp only [Fintype.mem_piFinset, GoodOne, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have hall := (hF_eval σ).mp hsat i.val i.2
        refine (CSP.eval_congr fun v _ => ?_).trans hall
        rcases v with _ | _ | v'
        · simp [hc ⟨i.val, by omega⟩ i.2]
        · have hmod := Nat.mod_lt (i.val + 1) (by omega : 0 < k)
          simp [hc ⟨(i.val + 1) % k, by omega⟩ hmod]
        · by_cases hv' : v' < G.auxVars <;> simp [ts, hv']
      · funext x
        by_cases hx : x.val < k
        · simp [eAux, hx, hc x hx]
        · have hpos : 0 < G.auxVars := haux_pos_of_ge x hx
          simp only [eAux, Function.Embedding.coeFn_mk, hx, ↓reduceDIte, ts]
          congr 1; apply Fin.ext; dsimp only
          have hdm := Nat.div_add_mod (x.val - k) G.auxVars
          rw [mul_comm] at hdm
          omega
  refine ⟨ℓ, by omega, F, m, hm_pos, ?_, ?_, ?_, ?_, hports_eq, ?_, ?_⟩
  · intro c hc
    simp only [F, cycleFormula, List.mem_flatMap, List.mem_range] at hc
    obtain ⟨i, _, hc'⟩ := hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    simpa [Constraint.relabel] using G.wf c₀ hc₀
  · intro v hv
    rw [hF_vars_eq, List.mem_flatMap] at hv
    obtain ⟨i, hi, hvi⟩ := hv
    rw [CSP.vars_relabel, List.mem_map] at hvi
    obtain ⟨u, hu, rfl⟩ := hvi
    exact hρ_lt i (List.mem_range.mp hi) u (G.vars_lt u hu)
  · intro v
    by_cases hv : v < k
    · exact (hdeg_port v hv).trans (by omega)
    · exact (hdeg_aux v (by omega)).trans (by omega)
  · intro i hi
    exact (hdeg_port i hi).trans (by omega)
  · rw [hcard_const false, G.card_00]
  · rw [hcard_const true, G.card_11]

end BinaryEqGadget

/-! ### Helper: single-relation gadget from pinned columns and two free ports -/

private theorem flatMap_singleton_eq_map {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

/-- Injectivity helper for column-to-variable maps placing two ports at `p₀ ≠ p₁ < base` and all
other columns at `base + j.val`. -/
theorem inj_two_ports {r : ℕ} {i₀ i₁ : Fin r} {p₀ p₁ base : ℕ}
    (hp : p₀ ≠ p₁) (hb0 : p₀ < base) (hb1 : p₁ < base) :
    Function.Injective
      (fun j : Fin r => if j = i₀ then p₀ else if j = i₁ then p₁ else base + j.val) := by
  intro a b hab
  dsimp only at hab
  by_cases ha0 : a = i₀
  · simp only [ha0, ↓reduceIte] at hab
    by_cases hb0' : b = i₀
    · exact ha0.trans hb0'.symm
    · simp only [hb0', ↓reduceIte] at hab
      by_cases hb1' : b = i₁
      · simp only [hb1', ↓reduceIte] at hab; exact absurd hab hp
      · simp only [hb1', ↓reduceIte] at hab; omega
  · simp only [ha0, ↓reduceIte] at hab
    by_cases ha1 : a = i₁
    · simp only [ha1, ↓reduceIte] at hab
      by_cases hb0' : b = i₀
      · simp only [hb0', ↓reduceIte] at hab; exact absurd hab.symm hp
      · simp only [hb0', ↓reduceIte] at hab
        by_cases hb1' : b = i₁
        · exact ha1.trans hb1'.symm
        · simp only [hb1', ↓reduceIte] at hab; omega
    · simp only [ha1, ↓reduceIte] at hab
      by_cases hb0' : b = i₀
      · simp only [hb0', ↓reduceIte] at hab; omega
      · simp only [hb0', ↓reduceIte] at hab
        by_cases hb1' : b = i₁
        · simp only [hb1', ↓reduceIte] at hab; omega
        · simp only [hb1', ↓reduceIte] at hab; exact Fin.ext (by omega)

/-- Build a single-constraint `BinaryEqGadget` for `singleSem R` from two distinct free ports
`i₀ ≠ i₁` and a pinned set `(P, val)` disjoint from `{i₀, i₁}` having equal multiplicity `m ≥ 1`
on `(0, 0)` and `(1, 1)` and `0` extensions on `(1, 0)`. -/
private noncomputable def singleConstraintGadget {r : ℕ} (R : BoolRel r)
    (i₀ i₁ : Fin r) (hne : i₀ ≠ i₁) (P : Finset (Fin r)) (val : Fin r → Bool)
    (hP0 : i₀ ∉ P) (hP1 : i₁ ∉ P) (m : ℕ) (hm : 1 ≤ m)
    (h00 : (R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).card = m)
    (h11 : (R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).card = m)
    (h10 : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → b i₀ = true → b i₁ = true) :
    BinaryEqGadget (fun _ : Unit => r) (singleSem R) := by
  classical
  let colVar (j : Fin r) : ℕ := if j = i₀ then 0 else if j = i₁ then 1 else 2 + j.val
  let mainC : Constraint (WithPins Unit) ℕ := ⟨.base (), List.ofFn colVar⟩
  let pinCs : CSP (WithPins Unit) ℕ :=
    P.toList.map fun j => ⟨if val j then .pinOne else .pinZero, [2 + j.val]⟩
  let F : CSP (WithPins Unit) ℕ := mainC :: pinCs
  have hcol_inj : Function.Injective colVar := inj_two_ports (by omega) (by omega) (by omega)
  have hF_vars : F.vars = List.ofFn colVar ++ P.toList.map fun j => 2 + j.val := by
    simp [F, CSP.vars, mainC, pinCs, List.flatMap_map, flatMap_singleton_eq_map]
  have hcount_ofFn_le1 : ∀ w : ℕ, (List.ofFn colVar).count w ≤ 1 := fun w => by
    exact List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol_inj) w
  have hcount_pins_le1 : ∀ w : ℕ, (P.toList.map fun j => 2 + j.val).count w ≤ 1 := fun w => by
    have hnd : (P.toList.map fun j => 2 + j.val).Nodup :=
      (Finset.nodup_toList P).map fun a b h => Fin.ext (by omega)
    exact List.nodup_iff_count_le_one.mp hnd w
  have hpin0 : ∀ b : Bool, withPinsSem (singleSem R) .pinZero [b] = !b := by
    intro b; cases b <;> rfl
  have hpin1 : ∀ b : Bool, withPinsSem (singleSem R) .pinOne [b] = b := by intro b; cases b <;> rfl
  have heval_iff : ∀ (c₀ c₁ : Bool) (τ : Fin r → Bool),
      F.eval (withPinsSem (singleSem R))
        (fun v => if v = 0 then c₀ else if v = 1 then c₁
          else if h : v - 2 < r then τ ⟨v - 2, h⟩ else false) = true ↔
      (fun j : Fin r => if j = i₀ then c₀ else if j = i₁ then c₁ else τ j) ∈ R ∧
      ∀ j ∈ P, τ j = val j := by
    intro c₀ c₁ τ
    let σ : ℕ → Bool := fun v => if v = 0 then c₀ else if v = 1 then c₁
      else if h : v - 2 < r then τ ⟨v - 2, h⟩ else false
    have hσ_j : ∀ j : Fin r, σ (2 + j.val) = τ j := fun j => by
      have hne0 : 2 + j.val ≠ 0 := by omega
      have hne1 : 2 + j.val ≠ 1 := by omega
      have hlt : 2 + j.val - 2 < r := by omega
      simp only [σ, hne0, hne1, hlt, ↓reduceIte, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    simp only [F, CSP.eval, List.all_cons, Bool.and_eq_true, List.all_eq_true, pinCs,
      List.mem_map, Finset.mem_toList]
    refine and_congr ?_ ?_
    · simp only [mainC, Constraint.eval, withPinsSem_base, List.map_ofFn, singleSem_ofFn,
        decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R) ?_)
      funext j
      simp only [Function.comp_apply]
      change σ (colVar j) = _
      by_cases h1 : j = i₀
      · simp [colVar, σ, h1]
      · by_cases h2 : j = i₁
        · rw [h2]; simp [colVar, σ, hne.symm]
        · simp [colVar, h1, h2, hσ_j j]
    · constructor
      · intro h j hj
        have hj' := h ⟨if val j then .pinOne else .pinZero, [2 + j.val]⟩ ⟨j, hj, rfl⟩
        change (Constraint.eval (withPinsSem (singleSem R)) σ
          ⟨if val j then .pinOne else .pinZero, [2 + j.val]⟩) = true at hj'
        cases hv : val j
        · simp only [Constraint.eval, List.map_cons, List.map_nil, hv, Bool.false_eq_true,
            ↓reduceIte, hσ_j j, hpin0, Bool.not_eq_true'] at hj' ⊢
          exact hj'
        · simp only [Constraint.eval, List.map_cons, List.map_nil, hv, ↓reduceIte, hσ_j j,
            hpin1] at hj' ⊢
          exact hj'
      · rintro h _ ⟨j, hj, rfl⟩
        have htj := h j hj
        change (Constraint.eval (withPinsSem (singleSem R)) σ
          ⟨if val j then .pinOne else .pinZero, [2 + j.val]⟩) = true
        cases hv : val j <;> simp [Constraint.eval, hv, hσ_j j, hpin0, hpin1, htj]
  have hcard_eq : ∀ c : Bool,
      (Finset.univ.filter fun τ : Fin r → Bool =>
        F.eval (withPinsSem (singleSem R))
          (fun v => if v = 0 then c else if v = 1 then c
            else if h : v - 2 < r then τ ⟨v - 2, h⟩ else false) = true).card =
      4 * (R.filter fun b => b i₀ = c ∧ b i₁ = c ∧ ∀ j ∈ P, b j = val j).card := by
    intro c
    let S_R : Finset (Fin r → Bool) :=
      R.filter fun b => b i₀ = c ∧ b i₁ = c ∧ ∀ j ∈ P, b j = val j
    have hbij :
        (Finset.univ.filter fun τ : Fin r → Bool =>
          F.eval (withPinsSem (singleSem R))
            (fun v => if v = 0 then c else if v = 1 then c
              else if h : v - 2 < r then τ ⟨v - 2, h⟩ else false) = true).card =
        ((Finset.univ : Finset (Bool × Bool)) ×ˢ S_R).card := by
      refine Finset.card_bij
        (fun τ _ => ((τ i₀, τ i₁), fun j => if j = i₀ then c else if j = i₁ then c else τ j))
        (fun τ hτ => ?_) (fun τ₁ _ τ₂ _ heq => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff] at hτ
        simp only [Finset.mem_product, Finset.mem_univ, true_and, S_R, Finset.mem_filter]
        refine ⟨hτ.1, by simp, by simp [hne.symm], fun j hj => ?_⟩
        have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
        have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
        simp [hj0, hj1, hτ.2 j hj]
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        obtain ⟨h10', h11'⟩ := Prod.mk.inj h1
        funext j
        by_cases hj0 : j = i₀
        · subst hj0; exact h10'
        · by_cases hj1 : j = i₁
          · subst hj1; exact h11'
          · have hj := congrFun h2 j
            simpa [hj0, hj1] using hj
      · obtain ⟨⟨x₀, x₁⟩, b⟩ := p
        simp only [Finset.mem_product, Finset.mem_univ, true_and, S_R, Finset.mem_filter] at hp
        obtain ⟨hbR, hb0, hb1, hbP⟩ := hp
        let τ : Fin r → Bool := fun j => if j = i₀ then x₀ else if j = i₁ then x₁ else b j
        have hτ_eq : (fun j => if j = i₀ then c else if j = i₁ then c else τ j) = b := by
          funext j
          by_cases hj0 : j = i₀
          · subst hj0; simp [hb0]
          · by_cases hj1 : j = i₁
            · subst hj1; simp [hb1]
            · simp [τ, hj0, hj1]
        refine ⟨τ, ?_, Prod.ext (Prod.ext (by simp [τ]) (by simp [τ, hne.symm])) hτ_eq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff, hτ_eq]
        refine ⟨hbR, fun j hj => ?_⟩
        have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
        have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
        simp [τ, hj0, hj1, hbP j hj]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  refine ⟨r, F, 4 * m, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hcp
    · simp [mainC]
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcp
      cases val j <;> simp
  · intro v hv
    rw [hF_vars, List.mem_append] at hv
    rcases hv with h1 | h2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h1
      dsimp only [colVar]; split_ifs <;> omega
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2; omega
  · rw [hF_vars, List.count_append]
    have h0 : (P.toList.map fun j => 2 + j.val).count 0 = 0 :=
      List.count_eq_zero.mpr (by simp)
    rw [h0, add_zero]; exact hcount_ofFn_le1 0
  · rw [hF_vars, List.count_append]
    have h1 : (P.toList.map fun j => 2 + j.val).count 1 = 0 :=
      List.count_eq_zero.mpr (by
        simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
    rw [h1, add_zero]; exact hcount_ofFn_le1 1
  · intro v _
    rw [hF_vars, List.count_append]
    exact Nat.add_le_add (hcount_ofFn_le1 v) (hcount_pins_le1 v)
  · rw [hcard_eq false, h00]
  · rw [hcard_eq true, h11]
  · intro τ
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨hbR, hP⟩ := (heval_iff true false τ).mp htrue
    have hres := h10 _ hbR (fun j hj => by
      have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
      have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
      simp [hj0, hj1, hP j hj]) (by simp)
    simp [hne.symm] at hres

/-! ### Lemma 7 (`lemma:proj-eq`): `R_=`, `R_≠`, or `R_→ ≤_ppp R` → `3`-simulates equality -/

/-- Balancing lemma (`dyer.tex:707-719`): by induction on `S₀₀.card + S₁₁.card`, pinning extra
columns equalizes the `(0, 0)` and `(1, 1)` extension counts while keeping both positive. -/
private theorem exists_balanced_imp_pin {r : ℕ} (R : BoolRel r)
    (i₀ i₁ : Fin r) (_hne : i₀ ≠ i₁)
    (P : Finset (Fin r)) (val : Fin r → Bool) (hP0 : i₀ ∉ P) (hP1 : i₁ ∉ P)
    (h00_ne : (R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).Nonempty)
    (h11_ne : (R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).Nonempty)
    (h10 : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → b i₀ = true → b i₁ = true) :
    ∃ (P' : Finset (Fin r)) (val' : Fin r → Bool) (m : ℕ),
      i₀ ∉ P' ∧ i₁ ∉ P' ∧ 1 ≤ m ∧
      (R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P', b j = val' j).card = m ∧
      (R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P', b j = val' j).card = m ∧
      (∀ b ∈ R, (∀ j ∈ P', b j = val' j) → b i₀ = true → b i₁ = true) := by
  classical
  have hbool_or : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
  suffices hmain : ∀ (n : ℕ) (P : Finset (Fin r)) (val : Fin r → Bool),
      i₀ ∉ P → i₁ ∉ P →
      (R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).Nonempty →
      (R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).Nonempty →
      (∀ b ∈ R, (∀ j ∈ P, b j = val j) → b i₀ = true → b i₁ = true) →
      (R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).card +
        (R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).card ≤ n →
      ∃ (P' : Finset (Fin r)) (val' : Fin r → Bool) (m : ℕ),
        i₀ ∉ P' ∧ i₁ ∉ P' ∧ 1 ≤ m ∧
        (R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P', b j = val' j).card = m ∧
        (R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P', b j = val' j).card = m ∧
        (∀ b ∈ R, (∀ j ∈ P', b j = val' j) → b i₀ = true → b i₁ = true) by
    exact hmain _ P val hP0 hP1 h00_ne h11_ne h10 le_rfl
  intro n
  induction n with
  | zero =>
    intro P val _ _ h00 _ _ hsum
    have := Finset.card_pos.mpr h00
    omega
  | succ n ih =>
    intro P val hP0 hP1 h00 h11 h10 hsum
    set S00 := R.filter fun b => b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j
    set S11 := R.filter fun b => b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j
    by_cases heq : S00.card = S11.card
    · exact ⟨P, val, S00.card, hP0, hP1, Finset.card_pos.mpr h00, rfl, heq.symm, h10⟩
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcard11 : 1 < S11.card := by have := Finset.card_pos.mpr h00; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard11
        obtain ⟨c, hc⟩ := h00
        have hex_j : ∃ j : Fin r, a j ≠ b j := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨j, hj⟩ := hex_j
        have hja := (Finset.mem_filter.mp ha).2
        have hjb := (Finset.mem_filter.mp hb).2
        have hji0 : j ≠ i₀ := fun h => hj (by rw [h, hja.1, hjb.1])
        have hji1 : j ≠ i₁ := fun h => hj (by rw [h, hja.2.1, hjb.2.1])
        have hjP : j ∉ P := fun h => hj (by rw [hja.2.2 j h, hjb.2.2 j h])
        let P' := insert j P
        let val' := Function.update val j (c j)
        have hP' : ∀ x : Fin r → Bool,
            (∀ k ∈ P', x k = val' k) ↔ (∀ k ∈ P, x k = val k) ∧ x j = c j := by
          intro x
          simp only [P', val', Finset.mem_insert, forall_eq_or_imp, Function.update_self]
          refine ⟨fun ⟨h1, h2⟩ => ⟨fun k hk => ?_, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, fun k hk => ?_⟩⟩
          · have hkj : k ≠ j := fun h => hjP (h ▸ hk)
            simpa [Function.update_of_ne hkj] using h2 k hk
          · have hkj : k ≠ j := fun h => hjP (h ▸ hk)
            simpa [Function.update_of_ne hkj] using h2 k hk
        set S00' := R.filter fun x => x i₀ = false ∧ x i₁ = false ∧ ∀ k ∈ P', x k = val' k
        set S11' := R.filter fun x => x i₀ = true ∧ x i₁ = true ∧ ∀ k ∈ P', x k = val' k
        have h00'_sub : S00' ⊆ S00 := fun x hx => by
          obtain ⟨hxR, hx0, hx1, hxP⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxR, hx0, hx1, ((hP' x).mp hxP).1⟩
        have h11'_sub : S11' ⊆ S11 := fun x hx => by
          obtain ⟨hxR, hx0, hx1, hxP⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxR, hx0, hx1, ((hP' x).mp hxP).1⟩
        have h00'_ne : S00'.Nonempty := by
          obtain ⟨hcR, hc0, hc1, hcP⟩ := Finset.mem_filter.mp hc
          exact ⟨c, Finset.mem_filter.mpr ⟨hcR, hc0, hc1, (hP' c).mpr ⟨hcP, rfl⟩⟩⟩
        have h11'_ne : S11'.Nonempty := by
          by_cases hac : a j = c j
          · exact ⟨a, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha).1, hja.1, hja.2.1, (hP' a).mpr ⟨hja.2.2, hac⟩⟩⟩
          · have hbc : b j = c j := hbool_or (a j) (b j) (c j) hj hac
            exact ⟨b, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hb).1, hjb.1, hjb.2.1, (hP' b).mpr ⟨hjb.2.2, hbc⟩⟩⟩
        have h11'_lt : S11'.card < S11.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset h11'_sub |>.mpr ?_)
          by_cases hac : a j = c j
          · refine ⟨b, hb, fun hb' => ?_⟩
            have hbj := ((hP' b).mp (Finset.mem_filter.mp hb').2.2.2).2
            exact hj (hac.trans hbj.symm)
          · refine ⟨a, ha, fun ha' => ?_⟩
            exact hac ((hP' a).mp (Finset.mem_filter.mp ha').2.2.2).2
        have hle00 := Finset.card_le_card h00'_sub
        exact ih P' val' (by simp [P', hji0.symm, hP0]) (by simp [P', hji1.symm, hP1])
          h00'_ne h11'_ne (fun x hxR hxP => h10 x hxR ((hP' x).mp hxP).1)
          (by change S00'.card + S11'.card ≤ n; omega)
      · have hcard00 : 1 < S00.card := by have := Finset.card_pos.mpr h11; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard00
        obtain ⟨c, hc⟩ := h11
        have hex_j : ∃ j : Fin r, a j ≠ b j := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨j, hj⟩ := hex_j
        have hja := (Finset.mem_filter.mp ha).2
        have hjb := (Finset.mem_filter.mp hb).2
        have hji0 : j ≠ i₀ := fun h => hj (by rw [h, hja.1, hjb.1])
        have hji1 : j ≠ i₁ := fun h => hj (by rw [h, hja.2.1, hjb.2.1])
        have hjP : j ∉ P := fun h => hj (by rw [hja.2.2 j h, hjb.2.2 j h])
        let P' := insert j P
        let val' := Function.update val j (c j)
        have hP' : ∀ x : Fin r → Bool,
            (∀ k ∈ P', x k = val' k) ↔ (∀ k ∈ P, x k = val k) ∧ x j = c j := by
          intro x
          simp only [P', val', Finset.mem_insert, forall_eq_or_imp, Function.update_self]
          refine ⟨fun ⟨h1, h2⟩ => ⟨fun k hk => ?_, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, fun k hk => ?_⟩⟩
          · have hkj : k ≠ j := fun h => hjP (h ▸ hk)
            simpa [Function.update_of_ne hkj] using h2 k hk
          · have hkj : k ≠ j := fun h => hjP (h ▸ hk)
            simpa [Function.update_of_ne hkj] using h2 k hk
        set S00' := R.filter fun x => x i₀ = false ∧ x i₁ = false ∧ ∀ k ∈ P', x k = val' k
        set S11' := R.filter fun x => x i₀ = true ∧ x i₁ = true ∧ ∀ k ∈ P', x k = val' k
        have h00'_sub : S00' ⊆ S00 := fun x hx => by
          obtain ⟨hxR, hx0, hx1, hxP⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxR, hx0, hx1, ((hP' x).mp hxP).1⟩
        have h11'_sub : S11' ⊆ S11 := fun x hx => by
          obtain ⟨hxR, hx0, hx1, hxP⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxR, hx0, hx1, ((hP' x).mp hxP).1⟩
        have h11'_ne : S11'.Nonempty := by
          obtain ⟨hcR, hc0, hc1, hcP⟩ := Finset.mem_filter.mp hc
          exact ⟨c, Finset.mem_filter.mpr ⟨hcR, hc0, hc1, (hP' c).mpr ⟨hcP, rfl⟩⟩⟩
        have h00'_ne : S00'.Nonempty := by
          by_cases hac : a j = c j
          · exact ⟨a, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha).1, hja.1, hja.2.1, (hP' a).mpr ⟨hja.2.2, hac⟩⟩⟩
          · have hbc : b j = c j := hbool_or (a j) (b j) (c j) hj hac
            exact ⟨b, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hb).1, hjb.1, hjb.2.1, (hP' b).mpr ⟨hjb.2.2, hbc⟩⟩⟩
        have h00'_lt : S00'.card < S00.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset h00'_sub |>.mpr ?_)
          by_cases hac : a j = c j
          · refine ⟨b, hb, fun hb' => ?_⟩
            have hbj := ((hP' b).mp (Finset.mem_filter.mp hb').2.2.2).2
            exact hj (hac.trans hbj.symm)
          · refine ⟨a, ha, fun ha' => ?_⟩
            exact hac ((hP' a).mp (Finset.mem_filter.mp ha').2.2.2).2
        have hle11 := Finset.card_le_card h11'_sub
        exact ih P' val' (by simp [P', hji0.symm, hP0]) (by simp [P', hji1.symm, hP1])
          h00'_ne h11'_ne (fun x hxR hxP => h10 x hxR ((hP' x).mp hxP).1)
          (by change S00'.card + S11'.card ≤ n; omega)

/-- Extract clean disjoint pins `(P, val)` from an `IsPPPNormalForm` on a non-constant 2-ary target
relation `T` (so `f 0, f 1 ∉ P` automatically because `T` has tuples with both `0` and `1` in
both coordinates). -/
theorem extract_clean_pins_2 {r : ℕ} {T : BoolRel 2} {R : BoolRel r}
    (h : PPPReducible T R)
    (hvar0 : (∃ a ∈ T, a 0 = false) ∧ (∃ a ∈ T, a 0 = true))
    (hvar1 : (∃ a ∈ T, a 1 = false) ∧ (∃ a ∈ T, a 1 = true)) :
    ∃ (i₀ i₁ : Fin r) (P : Finset (Fin r)) (val : Fin r → Bool),
      i₀ ≠ i₁ ∧ i₀ ∉ P ∧ i₁ ∉ P ∧
      ∀ a : Fin 2 → Bool,
        a ∈ T ↔ ∃ b ∈ R, b i₀ = a 0 ∧ b i₁ = a 1 ∧ ∀ j ∈ P, b j = val j := by
  classical
  obtain ⟨f, Q, hspec⟩ := ppPReducible_iff_normalForm.mp h
  have hne : f 0 ≠ f 1 := fun heq => Fin.zero_ne_one (f.injective heq)
  let P : Finset (Fin r) := Q.image Prod.fst
  obtain ⟨a₀, ha₀, _⟩ := hvar0.1
  obtain ⟨b₀, _, _, hb₀Q⟩ := (hspec a₀).mp ha₀
  let val : Fin r → Bool := b₀
  have hQ_eq : ∀ b : Fin r → Bool, (∀ jc ∈ Q, b jc.1 = jc.2) ↔ ∀ j ∈ P, b j = val j := by
    intro b
    constructor
    · intro hQ j hj
      obtain ⟨⟨j', c⟩, hmem, rfl⟩ := Finset.mem_image.mp hj
      exact (hQ (j', c) hmem).trans (hb₀Q (j', c) hmem).symm
    · intro hP jc hjc
      have h1 := hP jc.1 (Finset.mem_image.mpr ⟨jc, hjc, rfl⟩)
      exact h1.trans (hb₀Q jc hjc)
  have hP0 : f 0 ∉ P := fun hm => by
    obtain ⟨aF, haF, haF0⟩ := hvar0.1
    obtain ⟨aT, haT, haT0⟩ := hvar0.2
    obtain ⟨bF, _, hbF, hbFQ⟩ := (hspec aF).mp haF
    obtain ⟨bT, _, hbT, hbTQ⟩ := (hspec aT).mp haT
    have h1 := (hQ_eq bF).mp hbFQ (f 0) hm
    have h2 := (hQ_eq bT).mp hbTQ (f 0) hm
    rw [hbF 0, haF0] at h1
    rw [hbT 0, haT0] at h2
    exact Bool.false_ne_true (h1.trans h2.symm)
  have hP1 : f 1 ∉ P := fun hm => by
    obtain ⟨aF, haF, haF1⟩ := hvar1.1
    obtain ⟨aT, haT, haT1⟩ := hvar1.2
    obtain ⟨bF, _, hbF, hbFQ⟩ := (hspec aF).mp haF
    obtain ⟨bT, _, hbT, hbTQ⟩ := (hspec aT).mp haT
    have h1 := (hQ_eq bF).mp hbFQ (f 1) hm
    have h2 := (hQ_eq bT).mp hbTQ (f 1) hm
    rw [hbF 1, haF1] at h1
    rw [hbT 1, haT1] at h2
    exact Bool.false_ne_true (h1.trans h2.symm)
  refine ⟨f 0, f 1, P, val, hne, hP0, hP1, fun a => ?_⟩
  rw [hspec a]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [hQ_eq b]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1 0, h1 1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨fun i => ?_, h2⟩⟩
  fin_cases i
  · exact h0
  · exact h1

/-- Chain two `R`-relations (implementing `R_≠(0, y) ∧ R_≠(y, 1)` where `y = !x` is forced)
into a `BinaryEqGadget` with equal multiplicity `16 * α * β` on `(0, 0)` and `(1, 1)`. -/
private noncomputable def chainTwoNeqGadget {r : ℕ} (R : BoolRel r)
    (i₀ i₁ : Fin r) (hne : i₀ ≠ i₁) (P : Finset (Fin r)) (val : Fin r → Bool)
    (hP0 : i₀ ∉ P) (hP1 : i₁ ∉ P)
    (h01_ne : (R.filter fun b => b i₀ = false ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).Nonempty)
    (h10_ne : (R.filter fun b => b i₀ = true ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).Nonempty)
    (h00_empty : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → ¬ (b i₀ = false ∧ b i₁ = false))
    (h11_empty : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → ¬ (b i₀ = true ∧ b i₁ = true)) :
    BinaryEqGadget (fun _ : Unit => r) (singleSem R) := by
  classical
  let col1 (j : Fin r) : ℕ := if j = i₀ then 0 else if j = i₁ then 2 else 3 + j.val
  let col2 (j : Fin r) : ℕ := if j = i₀ then 2 else if j = i₁ then 1 else 3 + r + j.val
  let c1 : Constraint (WithPins Unit) ℕ := ⟨.base (), List.ofFn col1⟩
  let c2 : Constraint (WithPins Unit) ℕ := ⟨.base (), List.ofFn col2⟩
  let pins1 : CSP (WithPins Unit) ℕ :=
    P.toList.map fun j => ⟨if val j then .pinOne else .pinZero, [3 + j.val]⟩
  let pins2 : CSP (WithPins Unit) ℕ :=
    P.toList.map fun j => ⟨if val j then .pinOne else .pinZero, [3 + r + j.val]⟩
  let F : CSP (WithPins Unit) ℕ := c1 :: c2 :: (pins1 ++ pins2)
  set α := (R.filter fun b => b i₀ = false ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).card
  set β := (R.filter fun b => b i₀ = true ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).card
  have hα : 1 ≤ α := Finset.card_pos.mpr h01_ne
  have hβ : 1 ≤ β := Finset.card_pos.mpr h10_ne
  have hcol1_inj : Function.Injective col1 := inj_two_ports (by omega) (by omega) (by omega)
  have hcol2_inj : Function.Injective col2 := inj_two_ports (by omega) (by omega) (by omega)
  have hpin0 : ∀ b : Bool, withPinsSem (singleSem R) .pinZero [b] = !b := by
    intro b; cases b <;> rfl
  have hpin1 : ∀ b : Bool, withPinsSem (singleSem R) .pinOne [b] = b := by intro b; cases b <;> rfl
  have hF_vars : F.vars =
      List.ofFn col1 ++ List.ofFn col2 ++
      (P.toList.map fun j => 3 + j.val) ++ (P.toList.map fun j => 3 + r + j.val) := by
    simp [F, CSP.vars, c1, c2, pins1, pins2, List.flatMap_append, List.flatMap_map,
      flatMap_singleton_eq_map, List.append_assoc]
  have heval_iff : ∀ (x₀ x₁ : Bool) (τ : Fin (1 + 2 * r) → Bool),
      F.eval (withPinsSem (singleSem R))
        (fun v => if v = 0 then x₀ else if v = 1 then x₁
          else if h : v - 2 < 1 + 2 * r then τ ⟨v - 2, h⟩ else false) = true ↔
      let y := τ ⟨0, by omega⟩
      let b1 : Fin r → Bool := fun j =>
        if j = i₀ then x₀ else if j = i₁ then y else τ ⟨1 + j.val, by omega⟩
      let b2 : Fin r → Bool := fun j =>
        if j = i₀ then y else if j = i₁ then x₁ else τ ⟨1 + r + j.val, by omega⟩
      b1 ∈ R ∧ b2 ∈ R ∧
      (∀ j ∈ P, τ ⟨1 + j.val, by omega⟩ = val j) ∧
      (∀ j ∈ P, τ ⟨1 + r + j.val, by omega⟩ = val j) := by
    intro x₀ x₁ τ
    let σ : ℕ → Bool := fun v => if v = 0 then x₀ else if v = 1 then x₁
      else if h : v - 2 < 1 + 2 * r then τ ⟨v - 2, h⟩ else false
    have hσ2 : σ 2 = τ ⟨0, by omega⟩ := by simp [σ]
    have hσ_1 : ∀ j : Fin r, σ (3 + j.val) = τ ⟨1 + j.val, by omega⟩ := fun j => by
      have hne0 : 3 + j.val ≠ 0 := by omega
      have hne1 : 3 + j.val ≠ 1 := by omega
      have hlt : 3 + j.val - 2 < 1 + 2 * r := by omega
      simp only [σ, hne0, hne1, hlt, ↓reduceIte, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hσ_2 : ∀ j : Fin r, σ (3 + r + j.val) = τ ⟨1 + r + j.val, by omega⟩ := fun j => by
      have hne0 : 3 + r + j.val ≠ 0 := by omega
      have hne1 : 3 + r + j.val ≠ 1 := by omega
      have hlt : 3 + r + j.val - 2 < 1 + 2 * r := by omega
      simp only [σ, hne0, hne1, hlt, ↓reduceIte, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hc1 : c1.eval (withPinsSem (singleSem R)) σ = true ↔
        (fun j : Fin r => if j = i₀ then x₀ else if j = i₁ then τ ⟨0, by omega⟩
          else τ ⟨1 + j.val, by omega⟩) ∈ R := by
      simp only [c1, Constraint.eval, withPinsSem_base, List.map_ofFn, singleSem_ofFn,
        decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R) ?_)
      funext j
      simp only [Function.comp_apply]
      by_cases h1 : j = i₀
      · simp [col1, σ, h1]
      · by_cases h2 : j = i₁
        · rw [h2]; simp [col1, hne.symm, hσ2]
        · simp [col1, h1, h2, hσ_1 j]
    have hc2 : c2.eval (withPinsSem (singleSem R)) σ = true ↔
        (fun j : Fin r => if j = i₀ then τ ⟨0, by omega⟩ else if j = i₁ then x₁
          else τ ⟨1 + r + j.val, by omega⟩) ∈ R := by
      simp only [c2, Constraint.eval, withPinsSem_base, List.map_ofFn, singleSem_ofFn,
        decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R) ?_)
      funext j
      simp only [Function.comp_apply]
      by_cases h1 : j = i₀
      · simp [col2, h1, hσ2]
      · by_cases h2 : j = i₁
        · rw [h2]; simp [col2, σ, hne.symm]
        · simp [col2, h1, h2, hσ_2 j]
    have hp1 : pins1.all (Constraint.eval (withPinsSem (singleSem R)) σ) = true ↔
        ∀ j ∈ P, τ ⟨1 + j.val, by omega⟩ = val j := by
      simp only [pins1, List.all_map, List.all_eq_true, Finset.mem_toList]
      refine forall₂_congr fun j _ => ?_
      cases hv : val j <;> simp [Constraint.eval, hv, hσ_1 j, hpin0, hpin1]
    have hp2 : pins2.all (Constraint.eval (withPinsSem (singleSem R)) σ) = true ↔
        ∀ j ∈ P, τ ⟨1 + r + j.val, by omega⟩ = val j := by
      simp only [pins2, List.all_map, List.all_eq_true, Finset.mem_toList]
      refine forall₂_congr fun j _ => ?_
      cases hv : val j <;> simp [Constraint.eval, hv, hσ_2 j, hpin0, hpin1]
    change (F.all (Constraint.eval (withPinsSem (singleSem R)) σ) = true) ↔ _
    simp only [F, List.all_cons, List.all_append, Bool.and_eq_true]
    rw [hc1, hc2, hp1, hp2]
  have hbool_ne_not : ∀ a b : Bool, a ≠ !b → a = b := by decide
  have hcard_cc : ∀ c : Bool,
      (Finset.univ.filter fun τ : Fin (1 + 2 * r) → Bool =>
        F.eval (withPinsSem (singleSem R))
          (fun v => if v = 0 then c else if v = 1 then c
            else if h : v - 2 < 1 + 2 * r then τ ⟨v - 2, h⟩ else false) = true).card =
      16 * ((R.filter fun b => b i₀ = c ∧ b i₁ = !c ∧ ∀ j ∈ P, b j = val j).card *
            (R.filter fun b => b i₀ = !c ∧ b i₁ = c ∧ ∀ j ∈ P, b j = val j).card) := by
    intro c
    set S1 := R.filter fun b => b i₀ = c ∧ b i₁ = !c ∧ ∀ j ∈ P, b j = val j
    set S2 := R.filter fun b => b i₀ = !c ∧ b i₁ = c ∧ ∀ j ∈ P, b j = val j
    let T_dum : Finset ((Bool × Bool) × (Bool × Bool)) := Finset.univ
    have hy_of : ∀ τ : Fin (1 + 2 * r) → Bool,
        (fun j : Fin r => if j = i₀ then c else if j = i₁ then τ ⟨0, by omega⟩
          else τ ⟨1 + j.val, by omega⟩) ∈ R →
        (∀ j ∈ P, τ ⟨1 + j.val, by omega⟩ = val j) → τ ⟨0, by omega⟩ = !c := by
      intro τ hb1 hp1
      by_contra hne_y
      have hyc : τ ⟨0, by omega⟩ = c := hbool_ne_not _ _ hne_y
      have hb1P : ∀ j ∈ P,
          (if j = i₀ then c else if j = i₁ then τ ⟨0, by omega⟩
            else τ ⟨1 + j.val, by omega⟩) = val j := fun j hj => by
        have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
        have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
        simp [hj0, hj1, hp1 j hj]
      cases c
      · exact h00_empty _ hb1 hb1P ⟨by simp, by simp only [hne.symm, ↓reduceIte]; exact hyc⟩
      · exact h11_empty _ hb1 hb1P ⟨by simp, by simp only [hne.symm, ↓reduceIte]; exact hyc⟩
    have hbij :
        (Finset.univ.filter fun τ : Fin (1 + 2 * r) → Bool =>
          F.eval (withPinsSem (singleSem R))
            (fun v => if v = 0 then c else if v = 1 then c
              else if h : v - 2 < 1 + 2 * r then τ ⟨v - 2, h⟩ else false) = true).card =
        (T_dum ×ˢ (S1 ×ˢ S2)).card := by
      refine Finset.card_bij
        (fun τ _ =>
          (((τ ⟨1 + i₀.val, by omega⟩, τ ⟨1 + i₁.val, by omega⟩),
            (τ ⟨1 + r + i₀.val, by omega⟩, τ ⟨1 + r + i₁.val, by omega⟩)),
           ((fun j => if j = i₀ then c else if j = i₁ then !c else τ ⟨1 + j.val, by omega⟩),
            (fun j => if j = i₀ then !c else if j = i₁ then c else τ ⟨1 + r + j.val, by omega⟩))))
        (fun τ hτ => ?_) (fun τ₁ hτ₁ τ₂ hτ₂ heq => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff] at hτ
        obtain ⟨hb1, hb2, hp1, hp2⟩ := hτ
        have hy : τ ⟨0, by omega⟩ = !c := hy_of τ hb1 hp1
        simp only [Finset.mem_product, T_dum, Finset.mem_univ, true_and, S1, S2, Finset.mem_filter]
        refine ⟨⟨?_, by simp, by simp [hne.symm], fun j hj => ?_⟩,
                ⟨?_, by simp, by simp [hne.symm], fun j hj => ?_⟩⟩
        · simpa only [hy] using hb1
        · have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
          have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
          simp [hj0, hj1, hp1 j hj]
        · simpa only [hy] using hb2
        · have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
          have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
          simp [hj0, hj1, hp2 j hj]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff] at hτ₁ hτ₂
        have hy1 := hy_of τ₁ hτ₁.1 hτ₁.2.2.1
        have hy2 := hy_of τ₂ hτ₂.1 hτ₂.2.2.1
        obtain ⟨hdum, hfun⟩ := Prod.mk.inj heq
        obtain ⟨hd1, hd2⟩ := Prod.mk.inj hdum
        obtain ⟨hd10, hd11⟩ := Prod.mk.inj hd1
        obtain ⟨hd20, hd21⟩ := Prod.mk.inj hd2
        obtain ⟨hf1, hf2⟩ := Prod.mk.inj hfun
        funext ⟨k, hk⟩
        by_cases hk0 : k = 0
        · subst hk0; exact hy1.trans hy2.symm
        · by_cases hk1 : k < 1 + r
          · have hkeq : (⟨k, hk⟩ : Fin (1 + 2 * r)) = ⟨1 + (k - 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hkeq]
            by_cases hj0 : (⟨k - 1, by omega⟩ : Fin r) = i₀
            · have he : (⟨1 + (k - 1), by omega⟩ : Fin (1 + 2 * r)) = ⟨1 + i₀.val, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hj0; dsimp only at this ⊢; omega)
              rw [he]; exact hd10
            · by_cases hj1 : (⟨k - 1, by omega⟩ : Fin r) = i₁
              · have he : (⟨1 + (k - 1), by omega⟩ : Fin (1 + 2 * r)) = ⟨1 + i₁.val, by omega⟩ :=
                  Fin.ext (by have := congrArg Fin.val hj1; dsimp only at this ⊢; omega)
                rw [he]; exact hd11
              · have := congrFun hf1 ⟨k - 1, by omega⟩; simpa [hj0, hj1] using this
          · have hkeq : (⟨k, hk⟩ : Fin (1 + 2 * r)) = ⟨1 + r + (k - 1 - r), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hkeq]
            by_cases hj0 : (⟨k - 1 - r, by omega⟩ : Fin r) = i₀
            · have he : (⟨1 + r + (k - 1 - r), by omega⟩ : Fin (1 + 2 * r)) =
                  ⟨1 + r + i₀.val, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hj0; dsimp only at this ⊢; omega)
              rw [he]; exact hd20
            · by_cases hj1 : (⟨k - 1 - r, by omega⟩ : Fin r) = i₁
              · have he : (⟨1 + r + (k - 1 - r), by omega⟩ : Fin (1 + 2 * r)) =
                    ⟨1 + r + i₁.val, by omega⟩ :=
                  Fin.ext (by have := congrArg Fin.val hj1; dsimp only at this ⊢; omega)
                rw [he]; exact hd21
              · have := congrFun hf2 ⟨k - 1 - r, by omega⟩; simpa [hj0, hj1] using this
      · obtain ⟨⟨⟨d10, d11⟩, ⟨d20, d21⟩⟩, ⟨b1, b2⟩⟩ := p
        simp only [Finset.mem_product, T_dum, Finset.mem_univ, true_and, S1, S2,
          Finset.mem_filter] at hp
        obtain ⟨⟨hb1R, hb10, hb11, hb1P⟩, ⟨hb2R, hb20, hb21, hb2P⟩⟩ := hp
        let τ : Fin (1 + 2 * r) → Bool := fun x =>
          if x.val = 0 then !c
          else if h1 : x.val < 1 + r then
            let j : Fin r := ⟨x.val - 1, by omega⟩
            if j = i₀ then d10 else if j = i₁ then d11 else b1 j
          else
            let j : Fin r := ⟨x.val - 1 - r, by omega⟩
            if j = i₀ then d20 else if j = i₁ then d21 else b2 j
        have hτ1 : ∀ j : Fin r, τ ⟨1 + j.val, by omega⟩ =
            if j = i₀ then d10 else if j = i₁ then d11 else b1 j := fun j => by
          have hlt : 1 + j.val < 1 + r := by omega
          simp [τ, hlt]
        have hτ2 : ∀ j : Fin r, τ ⟨1 + r + j.val, by omega⟩ =
            if j = i₀ then d20 else if j = i₁ then d21 else b2 j := fun j => by
          have hnot : ¬ (1 + r + j.val < 1 + r) := by omega
          have hsub : 1 + r + j.val - 1 - r = j.val := by omega
          simp [τ, hnot, hsub]
        have hb1_eq : (fun j : Fin r =>
            if j = i₀ then c else if j = i₁ then !c else τ ⟨1 + j.val, by omega⟩) = b1 := by
          funext j; rw [hτ1]
          by_cases hj0 : j = i₀
          · subst hj0; simp [hb10]
          · by_cases hj1 : j = i₁
            · subst hj1; simp [hj0, hb11]
            · simp [hj0, hj1]
        have hb2_eq : (fun j : Fin r =>
            if j = i₀ then !c else if j = i₁ then c else τ ⟨1 + r + j.val, by omega⟩) = b2 := by
          funext j; rw [hτ2]
          by_cases hj0 : j = i₀
          · subst hj0; simp [hb20]
          · by_cases hj1 : j = i₁
            · subst hj1; simp [hj0, hb21]
            · simp [hj0, hj1]
        refine ⟨τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff]
          have hτ0 : τ ⟨0, by omega⟩ = !c := by simp [τ]
          rw [hτ0, hb1_eq, hb2_eq]
          refine ⟨hb1R, hb2R, fun j hj => ?_, fun j hj => ?_⟩
          · rw [hτ1]
            have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
            have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
            simp [hj0, hj1, hb1P j hj]
          · rw [hτ2]
            have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
            have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
            simp [hj0, hj1, hb2P j hj]
        · refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (Prod.ext hb1_eq hb2_eq)
          · simp [hτ1]
          · simp [hτ1, hne.symm]
          · simp [hτ2]
          · simp [hτ2, hne.symm]
    rw [hbij, Finset.card_product, Finset.card_product]
    have hT : T_dum.card = 16 := by
      simp [T_dum, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    rw [hT]
  refine ⟨1 + 2 * r, F, 16 * (α * β), by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp [c1]
    · rcases List.mem_cons.mp hc' with rfl | hcp
      · simp [c2]
      · rcases List.mem_append.mp hcp with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; cases val j <;> simp
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2; cases val j <;> simp
  · intro v hv
    rw [hF_vars] at hv
    simp only [List.mem_append, List.mem_ofFn, List.mem_map, Finset.mem_toList] at hv
    rcases hv with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · dsimp only [col1]; split_ifs <;> omega
    · dsimp only [col2]; split_ifs <;> omega
    · omega
    · omega
  · rw [hF_vars]
    simp only [List.count_append]
    have h1 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol1_inj) 0
    have h2 : (List.ofFn col2).count 0 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
      dsimp only [col2] at hj; split_ifs at hj; omega)
    have h3 : (P.toList.map fun j => 3 + j.val).count 0 = 0 := List.count_eq_zero.mpr (by simp)
    have h4 : (P.toList.map fun j => 3 + r + j.val).count 0 = 0 := List.count_eq_zero.mpr (by simp)
    omega
  · rw [hF_vars]
    simp only [List.count_append]
    have h1 : (List.ofFn col1).count 1 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
      dsimp only [col1] at hj; split_ifs at hj <;> omega)
    have h2 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol2_inj) 1
    have h3 : (P.toList.map fun j => 3 + j.val).count 1 = 0 :=
      List.count_eq_zero.mpr (by
        simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
    have h4 : (P.toList.map fun j => 3 + r + j.val).count 1 = 0 :=
      List.count_eq_zero.mpr (by
        simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
    omega
  · intro v hv
    rw [hF_vars]
    simp only [List.count_append]
    have h1 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol1_inj) v
    have h2 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol2_inj) v
    have h3 : (P.toList.map fun j => 3 + j.val).count v ≤ 1 :=
      List.nodup_iff_count_le_one.mp
        ((Finset.nodup_toList P).map (f := fun j : Fin r => 3 + j.val)
          fun a b h => Fin.ext (by dsimp only at h; omega)) v
    have h4 : (P.toList.map fun j => 3 + r + j.val).count v ≤ 1 :=
      List.nodup_iff_count_le_one.mp
        ((Finset.nodup_toList P).map (f := fun j : Fin r => 3 + r + j.val)
          fun a b h => Fin.ext (by dsimp only at h; omega)) v
    by_cases hv2 : v = 2
    · subst hv2
      have hp1 : (P.toList.map fun j => 3 + j.val).count 2 = 0 :=
        List.count_eq_zero.mpr (by
          simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
      have hp2 : (P.toList.map fun j => 3 + r + j.val).count 2 = 0 :=
        List.count_eq_zero.mpr (by
          simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
      omega
    · by_cases hvr : v < 3 + r
      · have hc2 : (List.ofFn col2).count v = 0 := List.count_eq_zero.mpr (by
          intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
          dsimp only [col2] at hj; split_ifs at hj <;> omega)
        have hp2 : (P.toList.map fun j => 3 + r + j.val).count v = 0 :=
          List.count_eq_zero.mpr (by
            simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
        omega
      · have hc1 : (List.ofFn col1).count v = 0 := List.count_eq_zero.mpr (by
          intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
          dsimp only [col1] at hj; split_ifs at hj <;> omega)
        have hp1 : (P.toList.map fun j => 3 + j.val).count v = 0 :=
          List.count_eq_zero.mpr (by
            simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro j _; omega)
        omega
  · simpa [α, β] using hcard_cc false
  · simpa [α, β, mul_comm] using hcard_cc true
  · intro τ
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨hb1, hb2, hp1, hp2⟩ := (heval_iff true false τ).mp htrue
    have hb1P : ∀ j ∈ P,
        (if j = i₀ then true else if j = i₁ then τ ⟨0, by omega⟩
          else τ ⟨1 + j.val, by omega⟩) = val j := fun j hj => by
      have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
      have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
      simp [hj0, hj1, hp1 j hj]
    have hb2P : ∀ j ∈ P,
        (if j = i₀ then τ ⟨0, by omega⟩ else if j = i₁ then false
          else τ ⟨1 + r + j.val, by omega⟩) = val j := fun j hj => by
      have hj0 : j ≠ i₀ := fun h => hP0 (h ▸ hj)
      have hj1 : j ≠ i₁ := fun h => hP1 (h ▸ hj)
      simp [hj0, hj1, hp2 j hj]
    cases hy : τ ⟨0, by omega⟩
    · exact h00_empty _ hb2 hb2P ⟨by simp only [↓reduceIte]; exact hy, by simp [hne.symm]⟩
    · exact h11_empty _ hb1 hb1P ⟨by simp, by simp only [hne.symm, ↓reduceIte]; exact hy⟩

/-- Constructive `BinaryEqGadget` version of **Lemma 7** (`lemma:proj-eq`). -/
theorem lemma_proj_eq_gadget {r : ℕ} {R : BoolRel r}
    (h : PPPReducible rEq R ∨ PPPReducible rNeq R ∨ PPPReducible rImp R) :
    Nonempty (BinaryEqGadget (fun _ : Unit => r) (singleSem R)) := by
  classical
  rcases h with hEq | hNeq | hImp
  · have hvar0 : (∃ a ∈ rEq, a 0 = false) ∧ (∃ a ∈ rEq, a 0 = true) :=
      ⟨⟨fun _ => false, by simp [mem_rEq], rfl⟩, ⟨fun _ => true, by simp [mem_rEq], rfl⟩⟩
    have hvar1 : (∃ a ∈ rEq, a 1 = false) ∧ (∃ a ∈ rEq, a 1 = true) :=
      ⟨⟨fun _ => false, by simp [mem_rEq], rfl⟩, ⟨fun _ => true, by simp [mem_rEq], rfl⟩⟩
    obtain ⟨i₀, i₁, P, val, hne, hP0, hP1, hspec⟩ := extract_clean_pins_2 hEq hvar0 hvar1
    have h00_ne : (R.filter fun b =>
        b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).Nonempty := by
      obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec (fun _ => false)).mp (by simp [mem_rEq])
      exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩
    have h11_ne : (R.filter fun b =>
        b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).Nonempty := by
      obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec (fun _ => true)).mp (by simp [mem_rEq])
      exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩
    have h10 : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → b i₀ = true → b i₁ = true := by
      intro b hbR hbP h0
      by_contra h1
      have h1f := Bool.eq_false_iff.mpr h1
      have hmem : (fun k : Fin 2 => if k = 0 then true else false) ∈ rEq :=
        (hspec _).mpr ⟨b, hbR, h0, h1f, hbP⟩
      simp [mem_rEq] at hmem
    obtain ⟨P', val', m, hP'0, hP'1, hm, h00, h11, h10'⟩ :=
      exists_balanced_imp_pin R i₀ i₁ hne P val hP0 hP1 h00_ne h11_ne h10
    exact ⟨singleConstraintGadget R i₀ i₁ hne P' val' hP'0 hP'1 m hm h00 h11 h10'⟩
  · have hvar0 : (∃ a ∈ rNeq, a 0 = false) ∧ (∃ a ∈ rNeq, a 0 = true) :=
      ⟨⟨fun k => decide (k = 1), by simp [mem_rNeq], rfl⟩,
       ⟨fun k => decide (k = 0), by simp [mem_rNeq], rfl⟩⟩
    have hvar1 : (∃ a ∈ rNeq, a 1 = false) ∧ (∃ a ∈ rNeq, a 1 = true) :=
      ⟨⟨fun k => decide (k = 0), by simp [mem_rNeq], rfl⟩,
       ⟨fun k => decide (k = 1), by simp [mem_rNeq], rfl⟩⟩
    obtain ⟨i₀, i₁, P, val, hne, hP0, hP1, hspec⟩ := extract_clean_pins_2 hNeq hvar0 hvar1
    have h01_ne : (R.filter fun b =>
        b i₀ = false ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).Nonempty := by
      obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec (fun k => decide (k = 1))).mp (by simp [mem_rNeq])
      exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩
    have h10_ne : (R.filter fun b =>
        b i₀ = true ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).Nonempty := by
      obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec (fun k => decide (k = 0))).mp (by simp [mem_rNeq])
      exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩
    have h00_e : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → ¬ (b i₀ = false ∧ b i₁ = false) := by
      rintro b hbR hbP ⟨h0, h1⟩
      have hmem : (fun _ : Fin 2 => false) ∈ rNeq := (hspec _).mpr ⟨b, hbR, h0, h1, hbP⟩
      simp [mem_rNeq] at hmem
    have h11_e : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → ¬ (b i₀ = true ∧ b i₁ = true) := by
      rintro b hbR hbP ⟨h0, h1⟩
      have hmem : (fun _ : Fin 2 => true) ∈ rNeq := (hspec _).mpr ⟨b, hbR, h0, h1, hbP⟩
      simp [mem_rNeq] at hmem
    exact ⟨chainTwoNeqGadget R i₀ i₁ hne P val hP0 hP1 h01_ne h10_ne h00_e h11_e⟩
  · have hvar0 : (∃ a ∈ rImp, a 0 = false) ∧ (∃ a ∈ rImp, a 0 = true) :=
      ⟨⟨fun _ => false, by simp [mem_rImp], rfl⟩, ⟨fun _ => true, by simp [mem_rImp], rfl⟩⟩
    have hvar1 : (∃ a ∈ rImp, a 1 = false) ∧ (∃ a ∈ rImp, a 1 = true) :=
      ⟨⟨fun _ => false, by simp [mem_rImp], rfl⟩, ⟨fun _ => true, by simp [mem_rImp], rfl⟩⟩
    obtain ⟨i₀, i₁, P, val, hne, hP0, hP1, hspec⟩ := extract_clean_pins_2 hImp hvar0 hvar1
    have h00_ne : (R.filter fun b =>
        b i₀ = false ∧ b i₁ = false ∧ ∀ j ∈ P, b j = val j).Nonempty := by
      obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec (fun _ => false)).mp (by simp [mem_rImp])
      exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩
    have h11_ne : (R.filter fun b =>
        b i₀ = true ∧ b i₁ = true ∧ ∀ j ∈ P, b j = val j).Nonempty := by
      obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec (fun _ => true)).mp (by simp [mem_rImp])
      exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩
    have h10 : ∀ b ∈ R, (∀ j ∈ P, b j = val j) → b i₀ = true → b i₁ = true := by
      intro b hbR hbP h0
      by_contra h1
      have h1f := Bool.eq_false_iff.mpr h1
      have hmem : (fun k : Fin 2 => if k = 0 then true else false) ∈ rImp :=
        (hspec _).mpr ⟨b, hbR, h0, h1f, hbP⟩
      simp [mem_rImp] at hmem
    obtain ⟨P', val', m, hP'0, hP'1, hm, h00, h11, h10'⟩ :=
      exists_balanced_imp_pin R i₀ i₁ hne P val hP0 hP1 h00_ne h11_ne h10
    exact ⟨singleConstraintGadget R i₀ i₁ hne P' val' hP'0 hP'1 m hm h00 h11 h10'⟩

/-- **Lemma 7** (`lemma:proj-eq`, `dyer.tex:671-739`): `R` `3`-simulates equality whenever
`R_= ≤_ppp R`, `R_≠ ≤_ppp R`, or `R_→ ≤_ppp R`. -/
theorem lemma_proj_eq {r : ℕ} {R : BoolRel r}
    (h : PPPReducible rEq R ∨ PPPReducible rNeq R ∨ PPPReducible rImp R) :
    RelDSimulatesEq 3 R :=
  (lemma_proj_eq_gadget h).some.toDSimulatesEq le_rfl

end Papers.arxiv_1001_4987
