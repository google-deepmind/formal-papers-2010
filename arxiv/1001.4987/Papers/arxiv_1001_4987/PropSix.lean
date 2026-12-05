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

public import Papers.arxiv_1001_4987.APReduction
public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.PropSixGadgets
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Ring

/-!
# Simulating equality eliminates degree bounds: Proposition 6 (Section 4)

This module proves **Proposition 6** (`prop:bound-unbound`, `dyer.tex:663-667`): whenever a finite
Boolean constraint language `Γ` `d`-simulates equality (`DSimulatesEq d arity sem`),
`#CSP(Γ) ≤_AP #CSP_d(Γ ∪ Γ_pin)`.

## Main results

* `Papers.arxiv_1001_4987.prop_bound_unbound`: **Proposition 6**.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Cyclic occurrence links `nextOcc` and variable-splitting reduction -/

/-- Next occurrence index of `vars[p]` in cyclic order along `0, ..., vars.length - 1`. -/
private def nextOcc (vars : List ℕ) (p : ℕ) : ℕ :=
  let v := vars.getD p 0
  match (List.range vars.length).find? fun q => decide (p < q ∧ vars.getD q 0 = v) with
  | some q => q
  | none => ((List.range vars.length).find? fun q => decide (vars.getD q 0 = v)).getD p

private theorem nextOcc_lt {vars : List ℕ} {p : ℕ} (hp : p < vars.length) :
    nextOcc vars p < vars.length := by
  unfold nextOcc; dsimp only
  cases hf1 : (List.range vars.length).find? fun q =>
      decide (p < q ∧ vars.getD q 0 = vars.getD p 0) with
  | some q =>
    exact List.mem_range.mp (List.mem_of_find?_eq_some hf1)
  | none =>
    cases hf2 : (List.range vars.length).find? fun q => decide (vars.getD q 0 = vars.getD p 0) with
    | some q => exact List.mem_range.mp (List.mem_of_find?_eq_some hf2)
    | none => exact hp

private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem getD_nextOcc {vars : List ℕ} {p : ℕ} (_hp : p < vars.length) :
    vars.getD (nextOcc vars p) 0 = vars.getD p 0 := by
  unfold nextOcc; dsimp only
  cases hf1 : (List.range vars.length).find? fun q =>
      decide (p < q ∧ vars.getD q 0 = vars.getD p 0) with
  | some q =>
    exact (of_decide_eq_true (List.find?_some (p := fun q =>
      decide (p < q ∧ vars.getD q 0 = vars.getD p 0)) hf1)).2
  | none =>
    cases hf2 : (List.range vars.length).find? fun q => decide (vars.getD q 0 = vars.getD p 0) with
    | some q =>
      exact of_decide_eq_true (List.find?_some (p := fun q =>
        decide (vars.getD q 0 = vars.getD p 0)) hf2)
    | none => rfl

private theorem nextOcc_injOn {vars : List ℕ} {p₁ p₂ : ℕ} (hp₁ : p₁ < vars.length)
    (hp₂ : p₂ < vars.length) (heq : nextOcc vars p₁ = nextOcc vars p₂) : p₁ = p₂ := by
  have hv : vars.getD p₁ 0 = vars.getD p₂ 0 := by
    rw [← getD_nextOcc hp₁, heq, getD_nextOcc hp₂]
  set v := vars.getD p₁ 0
  have hv₂ : vars.getD p₂ 0 = v := hv.symm
  have hchar : ∀ {p : ℕ}, p < vars.length → vars.getD p 0 = v →
      (p < nextOcc vars p ∧ ∀ r, p < r → r < nextOcc vars p → vars.getD r 0 ≠ v) ∨
      ((∀ r < vars.length, p < r → vars.getD r 0 ≠ v) ∧
       ∀ r < nextOcc vars p, vars.getD r 0 ≠ v) := by
    intro p hp hvp
    unfold nextOcc; dsimp only
    rw [hvp]
    cases hf1 : (List.range vars.length).find? fun q => decide (p < q ∧ vars.getD q 0 = v) with
    | some q =>
      left
      have hq_spec := of_decide_eq_true (List.find?_some (p := fun q =>
        decide (p < q ∧ vars.getD q 0 = v)) hf1)
      have hq_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf1)
      refine ⟨hq_spec.1, fun r hpr hrq hvr => ?_⟩
      have hbef := List.find?_eq_some_iff_append.mp hf1
      obtain ⟨_, l₁, l₂, hl_eq, hnot⟩ := hbef
      have hlen_l₁ : l₁.length = q := by
        have h1 : (l₁ ++ q :: l₂)[l₁.length]? = some q := by simp
        rw [← hl_eq] at h1
        have h2 : (List.range vars.length)[l₁.length]? = some l₁.length := by
          have : l₁.length < (List.range vars.length).length := by
            rw [hl_eq]; simp
          rw [List.getElem?_eq_getElem this, List.getElem_range]
        rw [h2] at h1; exact Option.some.inj h1
      have hr_mem : r ∈ l₁ := by
        have hlt_l₁ : r < l₁.length := hlen_l₁.symm ▸ hrq
        have hget : (List.range vars.length)[r]? = some r := by
          rw [List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
        rw [hl_eq, List.getElem?_append_left hlt_l₁] at hget
        exact List.mem_of_getElem? hget
      have hbad := hnot r hr_mem
      have htr : decide (p < r ∧ vars.getD r 0 = v) = true := decide_eq_true ⟨hpr, hvr⟩
      rw [htr] at hbad; cases hbad
    | none =>
      right
      have hnone : ∀ r < vars.length, p < r → vars.getD r 0 ≠ v := fun r hr hpr hvr =>
        absurd (decide_eq_true ⟨hpr, hvr⟩)
          (List.find?_eq_none.mp hf1 r (List.mem_range.mpr hr))
      cases hf2 : (List.range vars.length).find? fun q => decide (vars.getD q 0 = v) with
      | none =>
        exact absurd (decide_eq_true hvp)
          (List.find?_eq_none.mp hf2 p (List.mem_range.mpr hp))
      | some q =>
        refine ⟨hnone, fun r hrq hvr => ?_⟩
        obtain ⟨_, l₁, l₂, hl_eq, hnot⟩ := List.find?_eq_some_iff_append.mp hf2
        have hq_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf2)
        have hlen_l₁ : l₁.length = q := by
          have h1 : (l₁ ++ q :: l₂)[l₁.length]? = some q := by simp
          rw [← hl_eq] at h1
          have h2 : (List.range vars.length)[l₁.length]? = some l₁.length := by
            have : l₁.length < (List.range vars.length).length := by rw [hl_eq]; simp
            rw [List.getElem?_eq_getElem this, List.getElem_range]
          rw [h2] at h1; exact Option.some.inj h1
        have hr_mem : r ∈ l₁ := by
          have hlt_l₁ : r < l₁.length := hlen_l₁.symm ▸ hrq
          have hget : (List.range vars.length)[r]? = some r := by
            rw [List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
          rw [hl_eq, List.getElem?_append_left hlt_l₁] at hget
          exact List.mem_of_getElem? hget
        have hbad := hnot r hr_mem
        have htr : decide (vars.getD r 0 = v) = true := decide_eq_true hvr
        rw [htr] at hbad; cases hbad
  rcases hchar hp₁ rfl with ⟨h1lt, h1gap⟩ | ⟨h1max, h1min⟩
  · rcases hchar hp₂ hv₂ with ⟨h2lt, h2gap⟩ | ⟨_, h2min⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1gap p₂ hlt (heq ▸ h2lt) hv₂
      · exact h2gap p₁ hgt (heq.symm ▸ h1lt) rfl
    · exact absurd rfl (h2min p₁ (heq ▸ h1lt))
  · rcases hchar hp₂ hv₂ with ⟨h2lt, _⟩ | ⟨h2max, _⟩
    · exact absurd hv₂ (h1min p₂ (heq.symm ▸ h2lt))
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1max p₂ hp₂ hlt hv₂
      · exact h2max p₁ hp₁ hgt rfl

private theorem const_on_fiber_of_nextOcc_imp {vars : List ℕ} {f : ℕ → Bool}
    (himp : ∀ p < vars.length, f p = true → f (nextOcc vars p) = true) :
    ∀ p₁ < vars.length, ∀ p₂ < vars.length, vars.getD p₁ 0 = vars.getD p₂ 0 → f p₁ = f p₂ := by
  have hwalk_le : ∀ d p₁ p₂, p₁ < vars.length → p₂ < vars.length → p₁ ≤ p₂ → p₂ - p₁ ≤ d →
      vars.getD p₁ 0 = vars.getD p₂ 0 → f p₁ = true → f p₂ = true := by
    intro d
    induction d with
    | zero =>
      intro p₁ p₂ _ _ hle hd _ hf1
      have : p₁ = p₂ := by omega
      exact this ▸ hf1
    | succ d ih =>
      intro p₁ p₂ hp₁ hp₂ hle hd hv hf1
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hf1
      · have hq_gt : p₁ < nextOcc vars p₁ ∧ nextOcc vars p₁ ≤ p₂ := by
          unfold nextOcc; dsimp only
          cases hf : (List.range vars.length).find? fun q =>
              decide (p₁ < q ∧ vars.getD q 0 = vars.getD p₁ 0) with
          | none =>
            exact absurd (decide_eq_true ⟨hlt, hv.symm⟩)
              (List.find?_eq_none.mp hf p₂ (List.mem_range.mpr hp₂))
          | some q =>
            have hqs := of_decide_eq_true (List.find?_some (p := fun q =>
              decide (p₁ < q ∧ vars.getD q 0 = vars.getD p₁ 0)) hf)
            refine ⟨hqs.1, ?_⟩
            by_contra hgt; push Not at hgt
            obtain ⟨_, l₁, l₂, hl_eq, hnot⟩ := List.find?_eq_some_iff_append.mp hf
            have hlen_l₁ : l₁.length = q := by
              have h1 : (l₁ ++ q :: l₂)[l₁.length]? = some q := by simp
              rw [← hl_eq] at h1
              have h2 : (List.range vars.length)[l₁.length]? = some l₁.length := by
                have : l₁.length < (List.range vars.length).length := by rw [hl_eq]; simp
                rw [List.getElem?_eq_getElem this, List.getElem_range]
              rw [h2] at h1; exact Option.some.inj h1
            have hp₂_mem : p₂ ∈ l₁ := by
              have hget : (List.range vars.length)[p₂]? = some p₂ := by
                rw [List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
              rw [hl_eq, List.getElem?_append_left (by omega)] at hget
              exact List.mem_of_getElem? hget
            have hbad := hnot p₂ hp₂_mem
            have htr : decide (p₁ < p₂ ∧ vars.getD p₂ 0 = vars.getD p₁ 0) = true :=
              decide_eq_true ⟨hlt, hv.symm⟩
            rw [htr] at hbad; cases hbad
        exact ih (nextOcc vars p₁) p₂ (nextOcc_lt hp₁) hp₂ hq_gt.2 (by omega)
          ((getD_nextOcc hp₁).trans hv) (himp p₁ hp₁ hf1)
  have himp_any : ∀ p₁ < vars.length, ∀ p₂ < vars.length,
      vars.getD p₁ 0 = vars.getD p₂ 0 → f p₁ = true → f p₂ = true := by
    intro p₁ hp₁ p₂ hp₂ hv hf1
    by_cases hle : p₁ ≤ p₂
    · exact hwalk_le (p₂ - p₁) p₁ p₂ hp₁ hp₂ hle le_rfl hv hf1
    · -- Walk from `p₁` to `pMax`, wrap via `nextOcc` to `pMin`, then walk to `p₂`.
      let S : Finset ℕ := (Finset.range vars.length).filter fun q => vars.getD q 0 = vars.getD p₁ 0
      have hS_ne : S.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp₁, rfl⟩⟩
      let pMax := S.max' hS_ne
      have hpMax_mem := S.max'_mem hS_ne
      have hpMax_lt : pMax < vars.length := Finset.mem_range.mp (Finset.mem_filter.mp hpMax_mem).1
      have hpMax_v : vars.getD pMax 0 = vars.getD p₁ 0 := (Finset.mem_filter.mp hpMax_mem).2
      have hp1_le : p₁ ≤ pMax :=
        S.le_max' p₁ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp₁, rfl⟩)
      have hfMax : f pMax = true :=
        hwalk_le (pMax - p₁) p₁ pMax hp₁ hpMax_lt hp1_le le_rfl hpMax_v.symm hf1
      have hfMin : f (nextOcc vars pMax) = true := himp pMax hpMax_lt hfMax
      have hmin_le : nextOcc vars pMax ≤ p₂ := by
        unfold nextOcc; dsimp only
        have hnone : ((List.range vars.length).find? fun q =>
            decide (pMax < q ∧ vars.getD q 0 = vars.getD pMax 0)) = none := by
          rw [List.find?_eq_none]
          intro q hq hdec
          have hq' := of_decide_eq_true hdec
          have hqS : q ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (List.mem_range.mp hq), hq'.2.trans hpMax_v⟩
          have := S.le_max' q hqS
          omega
        rw [hnone]
        cases hf2 : (List.range vars.length).find? fun q =>
            decide (vars.getD q 0 = vars.getD pMax 0) with
        | none =>
          exact absurd (decide_eq_true rfl)
            (List.find?_eq_none.mp hf2 pMax (List.mem_range.mpr hpMax_lt))
        | some q =>
          simp only [Option.getD_some]
          by_contra hgt; push Not at hgt
          obtain ⟨_, l₁, l₂, hl_eq, hnot⟩ := List.find?_eq_some_iff_append.mp hf2
          have hlen_l₁ : l₁.length = q := by
            have h1 : (l₁ ++ q :: l₂)[l₁.length]? = some q := by simp
            rw [← hl_eq] at h1
            have h2 : (List.range vars.length)[l₁.length]? = some l₁.length := by
              have : l₁.length < (List.range vars.length).length := by rw [hl_eq]; simp
              rw [List.getElem?_eq_getElem this, List.getElem_range]
            rw [h2] at h1; exact Option.some.inj h1
          have hp₂_mem : p₂ ∈ l₁ := by
            have hget : (List.range vars.length)[p₂]? = some p₂ := by
              rw [List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
            rw [hl_eq, List.getElem?_append_left (by omega)] at hget
            exact List.mem_of_getElem? hget
          have hbad := hnot p₂ hp₂_mem
          have htr : decide (vars.getD p₂ 0 = vars.getD pMax 0) = true :=
            decide_eq_true (hv.symm.trans hpMax_v.symm)
          rw [htr] at hbad; cases hbad
      exact hwalk_le (p₂ - nextOcc vars pMax) (nextOcc vars pMax) p₂
        (nextOcc_lt hpMax_lt) hp₂ hmin_le le_rfl
        ((getD_nextOcc hpMax_lt).trans (hpMax_v.trans hv)) hfMin
  intro p₁ hp₁ p₂ hp₂ hv
  cases h1 : f p₁
  · cases h2 : f p₂
    · rfl
    · exact Bool.noConfusion ((himp_any p₂ hp₂ p₁ hp₁ hv.symm h2).symm.trans h1)
  · exact (himp_any p₁ hp₁ p₂ hp₂ hv h1).symm

private theorem computableInPolyTime_nextOcc :
    ComputableInPolyTime (fun p : List ℕ × ℕ => nextOcc p.1 p.2)
      (encPair (encList encNat) encUnary) encUnary := by
  let encP := encPair (encList encNat) encUnary
  have hvars : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) encP (encList encNat) :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hv : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0) encP encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp (hvars.prod hp)
  have hrng : ComputableInPolyTime (fun p : List ℕ × ℕ => List.range p.1.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encNat).comp hvars)
  have hgetQ : ComputableInPolyTime
      (fun r : (List ℕ × ℕ) × ℕ => r.1.1.getD r.2 0) (encPair encP encUnary) encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((hvars.comp (ComputableInPolyTime.fst encP encUnary)).prod
        (ComputableInPolyTime.snd encP encUnary))
  have hv' : ComputableInPolyTime
      (fun r : (List ℕ × ℕ) × ℕ => r.1.1.getD r.1.2 0) (encPair encP encUnary) encNat :=
    hv.comp (ComputableInPolyTime.fst encP encUnary)
  have heqQ : ComputableInPolyTime
      (fun r : (List ℕ × ℕ) × ℕ => decide (r.1.1.getD r.2 0 = r.1.1.getD r.1.2 0))
      (encPair encP encUnary) encBool :=
    hgetQ.decide_eq' hv'
  have hltQ : ComputableInPolyTime
      (fun r : (List ℕ × ℕ) × ℕ => decide (r.1.2 < r.2))
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (hp.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary)
  have htest1 : ComputableInPolyTime
      (fun r : (List ℕ × ℕ) × ℕ => decide (r.1.2 < r.2 ∧ r.1.1.getD r.2 0 = r.1.1.getD r.1.2 0))
      (encPair encP encUnary) encBool :=
    (hltQ.bool_and' heqQ).of_enc_eq fun r => by
      by_cases h1 : r.1.2 < r.2 <;> simp [h1]
  have hfind1 := ComputableInPolyTime.findWithInput
    (test := fun (p : List ℕ × ℕ) (q : ℕ) => decide (p.2 < q ∧ p.1.getD q 0 = p.1.getD p.2 0))
    hrng htest1
  have hfind2 := ComputableInPolyTime.findWithInput
    (test := fun (p : List ℕ × ℕ) (q : ℕ) => decide (p.1.getD q 0 = p.1.getD p.2 0))
    hrng heqQ
  have hfb := (ComputableInPolyTime.optionGetD encUnary).comp (hfind2.prod hp)
  have hres := (ComputableInPolyTime.optionGetD encUnary).comp (hfind1.prod hfb)
  refine hres.of_enc_eq fun p => ?_
  congr 1
  unfold nextOcc; dsimp only
  simp only [Function.comp_apply]
  cases (List.range p.1.length).find? fun q => decide (p.2 < q ∧ p.1.getD q 0 = p.1.getD p.2 0) with
  | some q => rfl
  | none => rfl

/-- Helper lemma: splitting `F.vars` at constraint index `idx`. -/
private theorem getElem_vars_take_add {Rel : Type} (F : CSP Rel ℕ) {idx j : ℕ}
    (hidx : idx < F.length) (hj : j < F[idx].scope.length) :
    let off := (CSP.vars (F.take idx)).length
    off + j < F.vars.length ∧ F.vars[off + j]'(by
      have hsplit : F = F.take idx ++ F[idx] :: F.drop (idx + 1) := by
        rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
      have hvars : F.vars = CSP.vars (F.take idx) ++ F[idx].scope ++
          CSP.vars (F.drop (idx + 1)) := by
        conv_lhs => rw [hsplit]
        simp only [CSP.vars, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [hvars, List.length_append, List.length_append]; omega) = F[idx].scope[j] := by
  have hsplit : F = F.take idx ++ F[idx] :: F.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hvars : F.vars = CSP.vars (F.take idx) ++ F[idx].scope ++
      CSP.vars (F.drop (idx + 1)) := by
    conv_lhs => rw [hsplit]
    simp only [CSP.vars, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hlt : (CSP.vars (F.take idx)).length + j < F.vars.length := by
    rw [hvars, List.length_append, List.length_append]; omega
  refine ⟨hlt, ?_⟩
  have h1 : F.vars[(CSP.vars (F.take idx)).length + j]'hlt =
      (CSP.vars (F.take idx) ++ F[idx].scope ++ CSP.vars (F.drop (idx +
        1)))[(CSP.vars (F.take idx)).length + j]'(by rw [← hvars]; exact hlt) := by
    congr 1
  rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private theorem flatMap_range_take_vars {Rel : Type} (F : CSP Rel ℕ) :
    (F.zipIdx.flatMap fun ci =>
      (List.range ci.1.scope.length).map fun j => (CSP.vars (F.take ci.2)).length + j) =
    List.range F.vars.length := by
  suffices hgen : ∀ (pref suf : CSP Rel ℕ),
      (suf.zipIdx pref.length |>.flatMap fun ci =>
        (List.range ci.1.scope.length).map fun j =>
          (CSP.vars ((pref ++ suf).take ci.2)).length + j) =
      (List.range suf.vars.length).map fun j => pref.vars.length + j by
    simpa [CSP.vars] using hgen [] F
  intro pref suf
  induction suf generalizing pref with
  | nil => simp [CSP.vars]
  | cons c rest ih =>
    rw [List.zipIdx_cons, List.flatMap_cons]
    have htake : (pref ++ c :: rest).take pref.length = pref := by
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    rw [htake]
    have hrest := ih (pref ++ [c])
    have hassoc : pref ++ c :: rest = (pref ++ [c]) ++ rest := by simp
    have hlen_p : (pref ++ [c]).length = pref.length + 1 := by simp
    have hvars_p : (CSP.vars (pref ++ [c])).length = pref.vars.length + c.scope.length := by
      simp [CSP.vars, List.flatMap_append]
    rw [← hassoc, hlen_p, hvars_p] at hrest
    rw [hrest]
    have hvars_c : (CSP.vars (c :: rest)).length = c.scope.length + (CSP.vars rest).length := by
      simp [CSP.vars]
    rw [hvars_c, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => by simp [Nat.add_assoc]

/-- **Proposition 6** (`prop:bound-unbound`, `dyer.tex:663-667`): if a finite Boolean constraint
language `Γ` `d`-simulates equality, then `#CSP(Γ) ≤_AP #CSP_d(Γ ∪ Γ_pin)`. -/
theorem prop_bound_unbound {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    {d : ℕ} (hsim : DSimulatesEq d arity sem) :
    APReducible (encDeclaredCSP encRel) (encDeclaredCSP (encWithPins encRel))
      (numCSP arity sem) (numCSPd d (withPinsArity arity) (withPinsSem sem)) := by
  classical
  obtain ⟨hd2, ⟨G⟩⟩ := exists_ternaryCycleGadget_of_dSimulatesEq hsim
  let stride : ℕ := 2 + G.auxVars
  have hstride_pos : 2 ≤ stride := by omega
  let occ (N p : ℕ) : ℕ := N + p * stride
  let link (N p : ℕ) : ℕ := N + p * stride + 1
  let auxV (N p t : ℕ) : ℕ := N + p * stride + 2 + t
  let ρ (N : ℕ) (vars : List ℕ) (p u : ℕ) : ℕ :=
    if u = 0 then link N p
    else if u = 1 then link N (nextOcc vars p)
    else if u = 2 then occ N p
    else auxV N p (u - 3)
  let rewriteCs (I : DeclaredCSP Rel) : CSP (WithPins Rel) ℕ :=
    I.formula.zipIdx.map fun ci =>
      let off := (CSP.vars (I.formula.take ci.2)).length
      ⟨.base ci.1.rel, (List.range ci.1.scope.length).map fun j => occ I.numVars (off + j)⟩
  let pinUsedCs (I : DeclaredCSP Rel) : CSP (WithPins Rel) ℕ :=
    ((List.range I.numVars).filter fun v => I.formula.vars.any fun u => decide (u = v)).map
      fun v => ⟨.pinZero, [v]⟩
  let gadgetCs (I : DeclaredCSP Rel) : CSP (WithPins Rel) ℕ :=
    (List.range I.formula.vars.length).flatMap fun p =>
      G.formula.map fun c => ⟨c.rel, c.scope.map (ρ I.numVars I.formula.vars p)⟩
  let invalidInst : DeclaredCSP (WithPins Rel) := ⟨0, [⟨.pinZero, []⟩]⟩
  let red (I : DeclaredCSP Rel) : DeclaredCSP (WithPins Rel) :=
    if decide (ValidCSP arity I) then
      ⟨I.numVars + I.formula.vars.length * stride, rewriteCs I ++ pinUsedCs I ++ gadgetCs I⟩
    else invalidInst
  let mult (I : DeclaredCSP Rel) : ℕ :=
    if decide (ValidCSP arity I) then G.mult ^ I.formula.vars.length else 1
  -- Polynomial-time computability of `red` and `mult`.
  have hvalid := computableInPolyTime_validCSP encRel arity
  have hN : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.numVars)
      (encDeclaredCSP encRel) encUnary :=
    encDeclaredCSP_numVars_polyTime encRel
      (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel))
  have hF : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula)
      (encDeclaredCSP encRel) (encCSP encRel encNat) :=
    encDeclaredCSP_formula_polyTime encRel
      (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel))
  have hvars : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula.vars)
      (encDeclaredCSP encRel) (encList encNat) :=
    (computableInPolyTime_cspVars encRel).comp hF
  have hL : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula.vars.length)
      (encDeclaredCSP encRel) encUnary :=
    (ComputableInPolyTime.length encNat).comp hvars
  have hmult_poly : ComputableInPolyTime mult (encDeclaredCSP encRel) encNat :=
    hvalid.ite' (ComputableInPolyTime.binary_pow' (.const G.mult) hL) (.const 1)
  have hbase_poly : ComputableInPolyTime (fun r : Rel => WithPins.base r)
      encRel (encWithPins encRel) :=
    ComputableInPolyTime.of_finite (fun r : Rel => WithPins.base r)
  have hred_poly : ComputableInPolyTime red
      (encDeclaredCSP encRel) (encDeclaredCSP (encWithPins encRel)) := by
    let encI := encDeclaredCSP encRel
    have hN' : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.numVars +
      I.formula.vars.length * stride)
        encI encUnary :=
      ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.unary_mul' hL (.const stride))
    have hrew_poly : ComputableInPolyTime rewriteCs encI (encCSP (encWithPins encRel) encNat) := by
      have hzip : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula.zipIdx)
          encI (encList (encPair (encConstraint encRel encNat) encUnary)) :=
        (ComputableInPolyTime.zipIdx (encConstraint encRel encNat)).comp hF
      refine ComputableInPolyTime.mapWithInput hzip ?_
      let encIC := encPair encI (encPair (encConstraint encRel encNat) encUnary)
      have hI' : ComputableInPolyTime (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => q.1)
          encIC encI := ComputableInPolyTime.fst _ _
      have hci : ComputableInPolyTime (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => q.2)
          encIC (encPair (encConstraint encRel encNat) encUnary) := ComputableInPolyTime.snd _ _
      have hc : ComputableInPolyTime (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => q.2.1)
          encIC (encConstraint encRel encNat) :=
        (ComputableInPolyTime.fst _ _).comp hci
      have hidx : ComputableInPolyTime (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => q.2.2)
          encIC encUnary :=
        (ComputableInPolyTime.snd _ _).comp hci
      have hrel : ComputableInPolyTime
          (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => WithPins.base q.2.1.rel)
          encIC (encWithPins encRel) :=
        hbase_poly.comp (encConstraint_rel_polyTime hc)
      have htake : ComputableInPolyTime
          (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => q.1.formula.take q.2.2)
          encIC (encCSP encRel encNat) :=
        ComputableInPolyTime.listTakeWithInput (hF.comp hI') hidx
      have hoff : ComputableInPolyTime
          (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ =>
            (CSP.vars (q.1.formula.take q.2.2)).length)
          encIC encUnary :=
        (ComputableInPolyTime.length encNat).comp ((computableInPolyTime_cspVars encRel).comp htake)
      have hslen : ComputableInPolyTime
          (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ => q.2.1.scope.length)
          encIC encUnary :=
        (ComputableInPolyTime.length encNat).comp (encConstraint_scope_polyTime hc)
      have hscope : ComputableInPolyTime
          (fun q : DeclaredCSP Rel × Constraint Rel ℕ × ℕ =>
            (List.range q.2.1.scope.length).map fun j =>
              occ q.1.numVars ((CSP.vars (q.1.formula.take q.2.2)).length + j))
          encIC (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hslen) ?_
        have hN_b := ComputableInPolyTime.unary_to_binary.comp
          ((hN.comp hI').comp (ComputableInPolyTime.fst encIC encUnary))
        have hoff_b := ComputableInPolyTime.unary_to_binary.comp
          (hoff.comp (ComputableInPolyTime.fst encIC encUnary))
        have hj_b := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encIC encUnary)
        exact ComputableInPolyTime.binary_add' hN_b
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_add' hoff_b hj_b) (.const stride))
      exact encConstraint_mk_polyTime hrel hscope
    have hpin_poly : ComputableInPolyTime pinUsedCs encI (encCSP (encWithPins encRel) encNat) := by
      have hfilt : ComputableInPolyTime
          (fun I : DeclaredCSP Rel =>
            (List.range I.numVars).filter fun v => I.formula.vars.any fun u => decide (u = v))
          encI (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hN) ?_
        refine ComputableInPolyTime.anyWithInput
          (hvars.comp (ComputableInPolyTime.fst encI encUnary)) ?_
        exact (ComputableInPolyTime.snd _ _).decide_eq'
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encI encUnary).comp (ComputableInPolyTime.fst _ _)))
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      have hv_b := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encI encUnary)
      exact encConstraint_mk_polyTime (.const WithPins.pinZero)
        (ComputableInPolyTime.cons' hv_b (.const []))
    have hgad_poly : ComputableInPolyTime gadgetCs encI (encCSP (encWithPins encRel) encNat) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
      let encIP := encPair encI encUnary
      have hN_b : ComputableInPolyTime (fun q : DeclaredCSP Rel × ℕ => q.1.numVars) encIP encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hN.comp (ComputableInPolyTime.fst encI encUnary))
      have hp_b : ComputableInPolyTime (fun q : DeclaredCSP Rel × ℕ => q.2) encIP encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encI encUnary)
      have hnext_b : ComputableInPolyTime
          (fun q : DeclaredCSP Rel × ℕ => nextOcc q.1.formula.vars q.2) encIP encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (computableInPolyTime_nextOcc.comp
            ((hvars.comp (ComputableInPolyTime.fst encI encUnary)).prod
              (ComputableInPolyTime.snd encI encUnary)))
      refine ComputableInPolyTime.mapConst G.formula fun c _ => ?_
      refine encConstraint_mk_polyTime (.const c.rel) ?_
      refine ComputableInPolyTime.mapConst c.scope fun u _ => ?_
      dsimp only [ρ, occ, link, auxV]
      split_ifs
      · exact ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' hN_b
            (ComputableInPolyTime.binary_mul' hp_b (.const stride)))
          (.const 1)
      · exact ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' hN_b
            (ComputableInPolyTime.binary_mul' hnext_b (.const stride)))
          (.const 1)
      · exact ComputableInPolyTime.binary_add' hN_b
          (ComputableInPolyTime.binary_mul' hp_b (.const stride))
      · exact ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_add' hN_b
              (ComputableInPolyTime.binary_mul' hp_b (.const stride)))
            (.const 2))
          (.const (u - 3))
    have hallCs : ComputableInPolyTime
        (fun I : DeclaredCSP Rel => rewriteCs I ++ pinUsedCs I ++ gadgetCs I)
        encI (encCSP (encWithPins encRel) encNat) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hrew_poly hpin_poly) hgad_poly
    exact hvalid.ite' (encDeclaredCSP_mk_polyTime (encWithPins encRel) hN' hallCs)
      (.const invalidInst)
  -- Apply `APReducible.of_exact_mul`!
  refine APReducible.of_exact_mul red mult hred_poly hmult_poly
    (fun I => by
      dsimp only [mult]; split_ifs
      · exact one_le_pow₀ G.mult_pos
      · exact le_rfl)
    (fun I => ?_) (hasPolyBitLength_numCSP encRel arity sem)
  -- Exact multiplicity identity `numCSPd d (red I) = mult I * numCSP I`.
  by_cases hval : ValidCSP arity I
  · simp only [red, mult, hval, decide_true, ↓reduceIte]
    set N := I.numVars
    set vars := I.formula.vars
    set L := vars.length
    set M := N + L * stride
    set F' : CSP (WithPins Rel) ℕ := rewriteCs I ++ pinUsedCs I ++ gadgetCs I
    -- Helper: variable list decomposition of `F'`.
    have hrew_vars : (rewriteCs I).vars = (List.range L).map fun p => occ N p := by
      have h1 : (rewriteCs I).vars =
          (I.formula.zipIdx.flatMap fun ci =>
            (List.range ci.1.scope.length).map fun j =>
              occ N ((CSP.vars (I.formula.take ci.2)).length + j)) := by
        simp only [rewriteCs, CSP.vars, List.flatMap_map]; rfl
      rw [h1]
      have h2 : (I.formula.zipIdx.flatMap fun ci =>
            (List.range ci.1.scope.length).map fun j =>
              occ N ((CSP.vars (I.formula.take ci.2)).length + j)) =
          ((I.formula.zipIdx.flatMap fun ci =>
            (List.range ci.1.scope.length).map fun j =>
              (CSP.vars (I.formula.take ci.2)).length + j).map (occ N)) := by
        rw [List.map_flatMap]
        refine List.flatMap_congr fun ci _ => ?_
        rw [List.map_map]; rfl
      rw [h2, flatMap_range_take_vars]
    have hpin_vars : (pinUsedCs I).vars =
        (List.range N).filter fun v => vars.any fun u => decide (u = v) := by
      have hfl : ∀ l : List ℕ, CSP.vars (l.map fun v => (⟨WithPins.pinZero, [v]⟩ :
          Constraint (WithPins Rel) ℕ)) = l := fun l => by
        induction l with
        | nil => simp [CSP.vars]
        | cons a tl ih =>
          simp only [List.map_cons, CSP.vars, List.flatMap_cons, List.singleton_append]
          exact congrArg (a :: ·) ih
      exact hfl _
    have hgad_vars : (gadgetCs I).vars =
        (List.range L).flatMap fun p => G.formula.vars.map (ρ N vars p) := by
      have hfl : ∀ (l : List ℕ) (f : ℕ → CSP (WithPins Rel) ℕ),
          CSP.vars (l.flatMap f) = l.flatMap fun p => (f p).vars := fun l f => by
        induction l with
        | nil => simp [CSP.vars]
        | cons a tl ih =>
          simp only [List.flatMap_cons, CSP.vars, List.flatMap_append]
          exact congrArg ((f a).vars ++ ·) ih
      rw [show gadgetCs I = (List.range L).flatMap fun p => G.formula.relabel (ρ N vars p) from rfl,
        hfl]
      refine List.flatMap_congr fun p _ => CSP.vars_relabel _ _
    have hF'_vars : F'.vars =
        (rewriteCs I).vars ++ (pinUsedCs I).vars ++ (gadgetCs I).vars := by
      simp [F', CSP.vars, List.flatMap_append, List.append_assoc]
    -- Well-formedness and variable-range check for `⟨M, F'⟩`.
    have hρ_lt : ∀ p < L, ∀ u < 3 + G.auxVars, ρ N vars p u < M := by
      intro p hp u hu
      have hpn : nextOcc vars p < L := nextOcc_lt hp
      dsimp only [ρ, occ, link, auxV, M, stride]
      split_ifs
      · have : (p + 1) * (2 + G.auxVars) ≤ L * (2 + G.auxVars) :=
          Nat.mul_le_mul_right _ (by omega)
        have : (p + 1) * (2 + G.auxVars) = p * (2 + G.auxVars) + (2 + G.auxVars) := by ring
        omega
      · have : (nextOcc vars p + 1) * (2 + G.auxVars) ≤ L * (2 + G.auxVars) :=
          Nat.mul_le_mul_right _ (by omega)
        have : (nextOcc vars p + 1) * (2 + G.auxVars) =
            nextOcc vars p * (2 + G.auxVars) + (2 + G.auxVars) := by ring
        omega
      · have : (p + 1) * (2 + G.auxVars) ≤ L * (2 + G.auxVars) :=
          Nat.mul_le_mul_right _ (by omega)
        have : (p + 1) * (2 + G.auxVars) = p * (2 + G.auxVars) + (2 + G.auxVars) := by ring
        omega
      · have : (p + 1) * (2 + G.auxVars) ≤ L * (2 + G.auxVars) :=
          Nat.mul_le_mul_right _ (by omega)
        have : (p + 1) * (2 + G.auxVars) = p * (2 + G.auxVars) + (2 + G.auxVars) := by ring
        omega
    have hwf' : F'.WellFormed (withPinsArity arity) := by
      intro c hc
      simp only [F', List.mem_append] at hc
      rcases hc with (h1 | h2) | h3
      · obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp h1
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hci
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hkeq
        have hmem : ci.1 ∈ I.formula := (congrArg Prod.fst hkeq) ▸ List.getElem_mem hk
        simpa using hval.1 ci.1 hmem
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
        simp
      · simp only [gadgetCs, List.mem_flatMap, List.mem_map] at h3
        obtain ⟨p, _, c₀, hc₀, rfl⟩ := h3
        simpa using G.wf c₀ hc₀
    have hvars_lt' : ∀ v ∈ F'.vars, v < M := by
      intro v hv
      rw [hF'_vars, hrew_vars, hpin_vars, hgad_vars] at hv
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
        List.mem_flatMap] at hv
      rcases hv with (⟨p, hp, rfl⟩ | ⟨hvN, _⟩) | ⟨p, hp, u, hu, rfl⟩
      · have : (p + 1) * stride ≤ L * stride := Nat.mul_le_mul_right _ (by omega)
        have : (p + 1) * stride = p * stride + stride := by ring
        dsimp only [occ, M]; omega
      · dsimp only [M]; omega
      · exact hρ_lt p hp u (G.vars_lt u hu)
    -- Degree bound `HasMaxDegree d F'`.
    have hlist_sum_range : ∀ (n : ℕ) (f : ℕ → ℕ),
        ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    have hcount_flat : ∀ (l : List ℕ) (g : ℕ → List ℕ) (w : ℕ),
        (l.flatMap g).count w = (l.map fun i => (g i).count w).sum := by
      intro l g w; induction l with
      | nil => simp
      | cons a tl ih => simp [List.count_append, ih]
    have hcount_map_le : ∀ (f : ℕ → ℕ) (l : List ℕ) (w : ℕ),
        (∀ v ∈ l, v < 3 + G.auxVars) →
        (l.map f).count w = ((Finset.range (3 + G.auxVars)).filter fun u => f u = w).sum
          (fun u => l.count u) := by
      intro f l w hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha : a < 3 + G.auxVars := hl a (List.mem_cons_self ..)
        have htl : ∀ v ∈ tl, v < 3 + G.auxVars := fun v hv => hl v (List.mem_cons_of_mem a hv)
        rw [List.map_cons, List.count_cons, ih htl]
        simp_rw [List.count_cons]
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hfa : f a = w
        · have hmem : a ∈ (Finset.range (3 + G.auxVars)).filter (fun u => f u = w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hfa⟩
          rw [Finset.sum_eq_single a]
          · simp [hfa]
          · intro u _ hne; simp [hne.symm]
          · intro hm; exact absurd hmem hm
        · have hne : w ≠ f a := Ne.symm hfa
          simp only [beq_iff_eq, hfa, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun u hu => ?_
          have hfu := (Finset.mem_filter.mp hu).2
          have hua : a ≠ u := fun h => hfa (h ▸ hfu)
          simp [hua]
    have hdeg_copy : ∀ p < L, ∀ w : ℕ,
        (G.formula.vars.map (ρ N vars p)).count w ≤
          (if w = link N p then 1 else 0) +
          (if w = link N (nextOcc vars p) then 1 else 0) +
          (if w = occ N p then d - 1 else 0) +
          (if N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride then d else 0) := by
      intro p hp w
      rw [hcount_map_le (ρ N vars p) G.formula.vars w G.vars_lt]
      have hterm : ∀ u ∈ Finset.range (3 + G.auxVars),
          (if ρ N vars p u = w then G.formula.vars.count u else 0) ≤
            (if u = 0 ∧ w = link N p then 1 else 0) +
            (if u = 1 ∧ w = link N (nextOcc vars p) then 1 else 0) +
            (if u = 2 ∧ w = occ N p then d - 1 else 0) +
            (if 3 ≤ u ∧ w = auxV N p (u - 3) then d else 0) := by
        intro u hu
        have hult := Finset.mem_range.mp hu
        rcases u with _ | _ | _ | u'
        · have := G.port0_deg
          simp only [ρ, ↓reduceIte, true_and, false_and,
            show (0 : ℕ) ≠ 2 by omega, show ¬ (3 ≤ 0) by omega, add_zero]
          by_cases h : link N p = w <;> simp [h]; omega
        · have := G.port1_deg
          simp only [ρ, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, false_and, true_and,
            show (1 : ℕ) ≠ 2 by omega, show ¬ (3 ≤ 1) by omega, zero_add, add_zero]
          by_cases h : link N (nextOcc vars p) = w <;> simp [h]; omega
        · have := G.port2_deg
          simp only [ρ, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
            false_and, true_and, show ¬ (3 ≤ 2) by omega, zero_add, add_zero]
          by_cases h : occ N p = w <;> simp [h]; omega
        · have haux := G.aux_deg (u' + 3) (by omega)
          have hsub : u' + 3 - 3 = u' := by omega
          simp only [ρ, show u' + 3 ≠ 0 by omega, show u' + 3 ≠ 1 by omega,
            show u' + 3 ≠ 2 by omega, show 3 ≤ u' + 3 by omega, hsub, ↓reduceIte,
            false_and, true_and, zero_add]
          by_cases h : auxV N p u' = w
          · simp only [h, ↓reduceIte]; exact haux
          · have h' : w ≠ auxV N p u' := Ne.symm h
            simp only [h, h', ↓reduceIte, le_refl]
      rw [Finset.sum_filter]
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_add_distrib]
      have h0 : (∑ u ∈ Finset.range (3 + G.auxVars), if u = 0 ∧ w = link N p then 1 else 0) ≤
          if w = link N p then 1 else 0 := by
        rw [Finset.sum_eq_single 0]
        · split_ifs <;> omega
        · intro u _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have h1 : (∑ u ∈ Finset.range (3 + G.auxVars),
            if u = 1 ∧ w = link N (nextOcc vars p) then 1 else 0) ≤
          if w = link N (nextOcc vars p) then 1 else 0 := by
        rw [Finset.sum_eq_single 1]
        · split_ifs <;> omega
        · intro u _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have h2 : (∑ u ∈ Finset.range (3 + G.auxVars), if u = 2 ∧ w = occ N p then d - 1 else 0) ≤
          if w = occ N p then d - 1 else 0 := by
        rw [Finset.sum_eq_single 2]
        · split_ifs <;> omega
        · intro u _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have h3 : (∑ u ∈ Finset.range (3 + G.auxVars),
            if 3 ≤ u ∧ w = auxV N p (u - 3) then d else 0) ≤
          if N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride then d else 0 := by
        by_cases hwin : N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride
        · simp only [hwin.1, hwin.2, and_self, ↓reduceIte]
          let u₀ := w - (N + p * stride + 2) + 3
          have hu₀_lt : u₀ < 3 + G.auxVars := by
            have : (p + 1) * stride = p * stride + 2 + G.auxVars := by dsimp only [stride]; ring
            omega
          rw [Finset.sum_eq_single u₀]
          · have hcond : 3 ≤ u₀ ∧ w = auxV N p (u₀ - 3) :=
              ⟨by omega, by dsimp only [auxV, u₀]; omega⟩
            simp [hcond]
          · intro u _ hne
            have hnot : ¬ (3 ≤ u ∧ w = auxV N p (u - 3)) := by
              rintro ⟨h3u, hwu⟩; apply hne; dsimp only [auxV, u₀] at *; omega
            simp [hnot]
          · intro h; exact absurd (Finset.mem_range.mpr hu₀_lt) h
        · simp only [hwin, ↓reduceIte]
          have hzero : ∀ u ∈ Finset.range (3 + G.auxVars),
              (if 3 ≤ u ∧ w = auxV N p (u - 3) then d else 0) = 0 := by
            intro u hu
            have hult := Finset.mem_range.mp hu
            have hnot : ¬ (3 ≤ u ∧ w = auxV N p (u - 3)) := by
              rintro ⟨h3u, hwu⟩; apply hwin
              have : (p + 1) * stride = p * stride + 2 + G.auxVars := by dsimp only [stride]; ring
              dsimp only [auxV] at hwu; omega
            simp [hnot]
          rw [Finset.sum_eq_zero hzero]
      omega
    have hmaxdeg' : HasMaxDegree d F' := by
      intro w
      rw [hF'_vars, List.count_append, List.count_append, hrew_vars, hpin_vars, hgad_vars,
        hcount_flat]
      have hrew_le : ((List.range L).map fun p => occ N p).count w ≤
          if N ≤ w ∧ (w - N) % stride = 0 ∧ (w - N) / stride < L then 1 else 0 := by
        split_ifs with h
        · exact List.nodup_iff_count_le_one.mp
            ((List.nodup_range).map (f := fun p => occ N p) fun a b hab => by
              dsimp only [occ] at hab; have : a * stride = b * stride := by omega
              exact Nat.eq_of_mul_eq_mul_right (by omega) this) w
        · rw [List.count_eq_zero.mpr fun hm => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
            have hpL := List.mem_range.mp hp
            apply h
            refine ⟨by dsimp only [occ]; omega, ?_, ?_⟩
            · dsimp only [occ]
              rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
            · dsimp only [occ]
              rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega)]; exact hpL]
      have hpin_le : ((List.range N).filter fun v => vars.any fun u => decide (u = v)).count w ≤
          if w < N then 1 else 0 := by
        split_ifs with h
        · exact List.nodup_iff_count_le_one.mp (List.nodup_range.filter _) w
        · rw [List.count_eq_zero.mpr fun hm => by
            have := List.mem_range.mp (List.mem_filter.mp hm).1; omega]
      by_cases hwN : w < N
      · have hrew0 : ((List.range L).map fun p => occ N p).count w = 0 := by
          have : ¬ (N ≤ w ∧ (w - N) % stride = 0 ∧ (w - N) / stride < L) := by omega
          simp [this] at hrew_le; omega
        have hgad0 : ((List.range L).map fun p => (G.formula.vars.map (ρ N vars p)).count w).sum =
          0 := by
          rw [List.sum_eq_zero_iff]
          rintro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          have h := hdeg_copy p (List.mem_range.mp hp) w
          have h1 : w ≠ link N p := by dsimp only [link]; omega
          have h2 : w ≠ link N (nextOcc vars p) := by dsimp only [link]; omega
          have h3 : w ≠ occ N p := by dsimp only [occ]; omega
          have h4 : ¬ (N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride) := by omega
          simp [h1, h2, h3, h4] at h; omega
        simp [hwN] at hpin_le; omega
      · push Not at hwN
        rw [hlist_sum_range]
        have hpin0 : ((List.range N).filter fun v =>
            vars.any fun u => decide (u = v)).count w = 0 := by
          have : ¬ w < N := by omega
          simp [this] at hpin_le; omega
        set p₀ := (w - N) / stride
        set r₀ := (w - N) % stride
        have hdm : p₀ * stride + r₀ = w - N := by
          have := Nat.div_add_mod (w - N) stride; rw [mul_comm] at this; exact this
        have hr₀_lt : r₀ < stride := Nat.mod_lt _ (by omega)
        have hgad_sum :
            ((List.range L).map fun p => (G.formula.vars.map (ρ N vars p)).count w).sum ≤
            ((List.range L).map fun p =>
              (if w = link N p then 1 else 0) +
              (if w = link N (nextOcc vars p) then 1 else 0) +
              (if w = occ N p then d - 1 else 0) +
              (if N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride then d else 0)).sum :=
          List.sum_le_sum fun p hp => hdeg_copy p (List.mem_range.mp hp) w
        rw [hlist_sum_range, hlist_sum_range] at hgad_sum
        simp only [Finset.sum_add_distrib] at hgad_sum
        -- Analyze by residue `r₀ = 0` (`occ`), `r₀ = 1` (`link`), or `r₀ ≥ 2` (`auxV`).
        have huniq_p : ∀ p : ℕ,
            (w = occ N p → p = p₀ ∧ r₀ = 0) ∧
            (w = link N p → p = p₀ ∧ r₀ = 1) ∧
            (N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride → p = p₀ ∧ 2 ≤ r₀) := by
          intro p
          refine ⟨fun h => ?_, fun h => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
          · have hsub : w - N = p * stride := by dsimp only [occ] at h; omega
            refine ⟨by dsimp only [p₀]; rw [hsub, Nat.mul_div_cancel _ (by omega)],
              by dsimp only [r₀]; rw [hsub, Nat.mul_mod_left]⟩
          · have hsub : w - N = p * stride + 1 := by dsimp only [link] at h; omega
            refine ⟨by
                dsimp only [p₀]; rw [hsub, mul_comm, Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt (by omega), add_zero],
              by
                dsimp only [r₀]; rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
          · have h1 : p * stride + 2 ≤ w - N := by omega
            have h2 : w - N < (p + 1) * stride := by omega
            have hp_eq : p₀ = p := by
              have hge : p ≤ p₀ :=
                (Nat.le_div_iff_mul_le (by omega : 0 < stride)).mpr (by omega)
              have hlt : p₀ < p + 1 :=
                (Nat.div_lt_iff_lt_mul (by omega : 0 < stride)).mpr h2
              omega
            refine ⟨hp_eq.symm, ?_⟩
            rw [hp_eq] at hdm; omega
        have hs_link1 : (∑ p ∈ Finset.range L, if w = link N p then 1 else 0) ≤
            if r₀ = 1 then 1 else 0 := by
          by_cases hr1 : r₀ = 1
          · simp only [hr1, ↓reduceIte]
            by_cases hp0L : p₀ < L
            · rw [Finset.sum_eq_single p₀]
              · split_ifs <;> omega
              · intro p _ hne
                have : w ≠ link N p := fun h => hne ((huniq_p p).2.1 h).1
                simp [this]
              · intro hm; exact absurd (Finset.mem_range.mpr hp0L) hm
            · rw [Finset.sum_eq_zero]
              · omega
              · intro p hp
                have : w ≠ link N p := fun h =>
                  hp0L (((huniq_p p).2.1 h).1 ▸ Finset.mem_range.mp hp)
                simp [this]
          · simp only [hr1, ↓reduceIte]
            rw [Finset.sum_eq_zero]
            intro p _; have : w ≠ link N p := fun h => hr1 ((huniq_p p).2.1 h).2; simp [this]
        have hs_link2 : (∑ p ∈ Finset.range L, if w = link N (nextOcc vars p) then 1 else 0) ≤
            if r₀ = 1 then 1 else 0 := by
          by_cases hr1 : r₀ = 1
          · simp only [hr1, ↓reduceIte]
            by_cases hex : ∃ p ∈ Finset.range L, w = link N (nextOcc vars p)
            · obtain ⟨p₁, hp₁, hwp₁⟩ := hex
              rw [Finset.sum_eq_single p₁]
              · simp [hwp₁]
              · intro p hp hne
                have : w ≠ link N (nextOcc vars p) := fun h => by
                  apply hne
                  have h1 := ((huniq_p (nextOcc vars p₁)).2.1 hwp₁).1
                  have h2 := ((huniq_p (nextOcc vars p)).2.1 h).1
                  exact nextOcc_injOn (Finset.mem_range.mp hp) (Finset.mem_range.mp hp₁)
                    (h2.trans h1.symm)
                simp [this]
              · intro hm; exact absurd hp₁ hm
            · push Not at hex
              rw [Finset.sum_eq_zero fun p hp => by simp [hex p hp]]
              omega
          · simp only [hr1, ↓reduceIte]
            rw [Finset.sum_eq_zero]
            intro p _
            have : w ≠ link N (nextOcc vars p) := fun h => hr1 ((huniq_p _).2.1 h).2
            simp [this]
        have hs_occ : (∑ p ∈ Finset.range L, if w = occ N p then d - 1 else 0) ≤
            if r₀ = 0 then d - 1 else 0 := by
          by_cases hr0 : r₀ = 0
          · simp only [hr0, ↓reduceIte]
            by_cases hp0L : p₀ < L
            · rw [Finset.sum_eq_single p₀]
              · split_ifs <;> omega
              · intro p _ hne
                have : w ≠ occ N p := fun h => hne ((huniq_p p).1 h).1
                simp [this]
              · intro hm; exact absurd (Finset.mem_range.mpr hp0L) hm
            · rw [Finset.sum_eq_zero]
              · omega
              · intro p hp
                have : w ≠ occ N p := fun h => hp0L (((huniq_p p).1 h).1 ▸ Finset.mem_range.mp hp)
                simp [this]
          · simp only [hr0, ↓reduceIte]
            rw [Finset.sum_eq_zero]
            intro p _; have : w ≠ occ N p := fun h => hr0 ((huniq_p p).1 h).2; simp [this]
        have hs_aux : (∑ p ∈ Finset.range L,
              if N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride then d else 0) ≤
            if 2 ≤ r₀ then d else 0 := by
          by_cases hr2 : 2 ≤ r₀
          · simp only [hr2, ↓reduceIte]
            by_cases hp0L : p₀ < L
            · rw [Finset.sum_eq_single p₀]
              · split_ifs <;> omega
              · intro p _ hne
                have : ¬ (N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride) :=
                  fun h => hne ((huniq_p p).2.2 h).1
                simp [this]
              · intro hm; exact absurd (Finset.mem_range.mpr hp0L) hm
            · rw [Finset.sum_eq_zero]
              · omega
              · intro p hp
                have : ¬ (N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride) :=
                  fun h => hp0L (((huniq_p p).2.2 h).1 ▸ Finset.mem_range.mp hp)
                simp [this]
          · simp only [hr2, ↓reduceIte]
            rw [Finset.sum_eq_zero]
            intro p _
            have : ¬ (N + p * stride + 2 ≤ w ∧ w < N + (p + 1) * stride) :=
              fun h => hr2 ((huniq_p p).2.2 h).2
            simp [this]
        change ((List.range L).map fun p => occ N p).count w ≤
          if N ≤ w ∧ r₀ = 0 ∧ p₀ < L then 1 else 0 at hrew_le
        by_cases hr0 : r₀ = 0
        · have hne1 : ¬ (0 = 1) := by omega
          have hlt2 : ¬ (2 ≤ 0) := by omega
          simp only [hr0, hne1, hlt2, ↓reduceIte] at hs_link1 hs_link2 hs_occ hs_aux
          split_ifs at hrew_le <;> omega
        · by_cases hr1 : r₀ = 1
          · have hrew0 : ((List.range L).map fun p => occ N p).count w = 0 := by
              have : ¬ (N ≤ w ∧ r₀ = 0 ∧ p₀ < L) := by omega
              simp only [this, ↓reduceIte] at hrew_le; omega
            have hne0 : ¬ (1 = 0) := by omega
            have hlt2 : ¬ (2 ≤ 1) := by omega
            simp only [hr1, hne0, hlt2, ↓reduceIte] at hs_link1 hs_link2 hs_occ hs_aux
            omega
          · have hrew0 : ((List.range L).map fun p => occ N p).count w = 0 := by
              have : ¬ (N ≤ w ∧ r₀ = 0 ∧ p₀ < L) := by omega
              simp only [this, ↓reduceIte] at hrew_le; omega
            have hr2 : 2 ≤ r₀ := by omega
            simp only [hr0, hr1, hr2, ↓reduceIte] at hs_link1 hs_link2 hs_occ hs_aux
            omega
    have hvalid' : ValidCSPd (withPinsArity arity) d ⟨M, F'⟩ := ⟨⟨hwf', hvars_lt'⟩, hmaxdeg'⟩
    rw [numCSPd_of_valid hvalid', numCSP_of_valid hval]
    -- Exact bijection between satisfying assignments of `F'` on `Fin M` and
    -- `(Fin L → Fin G.auxVars → Bool) × (satisfying assignments of I on Fin N)`.
    let GoodAux (c : Bool) : Finset (Fin G.auxVars → Bool) := Finset.univ.filter fun τ =>
      G.formula.eval (withPinsSem sem)
        (fun v => if v < 3 then c else if h : v - 3 < G.auxVars then τ ⟨v - 3, h⟩ else false) = true
    have hGoodAux_card : ∀ c : Bool, (GoodAux c).card = G.mult := fun c => by
      cases c
      · exact G.card_000
      · exact G.card_111
    -- Convert `modelCountOn` on `Finset.range K` to `Fin K → Bool`.
    have hmc_fin : ∀ {Rel' : Type} (sem' : Rel' → List Bool → Bool) (F : CSP Rel' ℕ) (K : ℕ),
        F.modelCountOn sem' (Finset.range K) =
          (Finset.univ.filter fun σ : Fin K → Bool =>
            F.eval sem' (fun v => if hv : v < K then σ ⟨v, hv⟩ else false) = true).card := by
      intro Rel' sem' F K
      let eK : Fin K ≃ Finset.range K :=
        ⟨fun i => ⟨i.val, Finset.mem_range.mpr i.2⟩, fun x => ⟨x.1, Finset.mem_range.mp x.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [CSP.modelCountOn]
      refine Finset.card_equiv (eK.arrowCongr (Equiv.refl Bool)).symm fun σ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Eq.congr_left (CSP.eval_congr fun v _ => ?_)
      by_cases hv : v < K <;> simp [hv, eK]
    rw [hmc_fin, hmc_fin]
    set SolI : Finset (Fin N → Bool) := Finset.univ.filter fun σ : Fin N → Bool =>
      I.formula.eval sem (fun v => if hv : v < N then σ ⟨v, hv⟩ else false) = true
    set SolF' : Finset (Fin M → Bool) := Finset.univ.filter fun σ : Fin M → Bool =>
      F'.eval (withPinsSem sem) (fun v => if hv : v < M then σ ⟨v, hv⟩ else false) = true
    -- Evaluate `F'` on `σ : Fin M → Bool`.
    have hF'_eval : ∀ σ : Fin M → Bool,
        σ ∈ SolF' ↔
        (rewriteCs I).eval (withPinsSem sem) (fun v => if hv : v < M then σ ⟨v, hv⟩ else false) =
          true ∧
        (∀ v (hv : v < N), v ∈ vars → σ ⟨v, by dsimp only [M]; omega⟩ = false) ∧
        (∀ p (hp : p < L),
          G.formula.eval (withPinsSem sem)
            (fun u => if h0 : u = 0 then σ ⟨link N p, hρ_lt p hp 0 (by omega)⟩
              else if h1 : u = 1 then σ ⟨link N (nextOcc vars p), hρ_lt p hp 1 (by omega)⟩
              else if h2 : u = 2 then σ ⟨occ N p, hρ_lt p hp 2 (by omega)⟩
              else if h : u - 3 < G.auxVars then
                σ ⟨auxV N p (u - 3), by simpa [ρ, h0, h1, h2] using hρ_lt p hp u (by omega)⟩
              else false) = true) := by
      intro σ
      let extσ : ℕ → Bool := fun v => if hv : v < M then σ ⟨v, hv⟩ else false
      have hpin0 : ∀ b : Bool, withPinsSem sem .pinZero [b] = !b := by intro b; cases b <;> rfl
      simp only [SolF', Finset.mem_filter, Finset.mem_univ, true_and, F', CSP.eval,
        List.all_append, Bool.and_eq_true]
      rw [and_assoc]
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · simp only [pinUsedCs, List.all_map, List.all_eq_true, List.mem_filter, List.mem_range,
          List.any_eq_true, decide_eq_true_eq, Function.comp_apply, Constraint.eval, List.map_cons,
          List.map_nil, hpin0, Bool.not_eq_true']
        constructor
        · intro h v hv hmem
          have h1 := h v ⟨hv, v, hmem, rfl⟩
          simpa [show v < M by dsimp only [M]; omega] using h1
        · rintro h v ⟨hv, u, hu, rfl⟩
          simpa [show u < M by dsimp only [M]; omega] using h u hv hu
      · simp only [gadgetCs, List.all_flatMap, List.all_eq_true, List.mem_range]
        refine forall₂_congr fun p hp => ?_
        simp only [← List.all_eq_true]
        change (G.formula.relabel (ρ N vars p)).eval (withPinsSem sem) extσ = true ↔
          G.formula.eval (withPinsSem sem) _ = true
        rw [CSP.eval_relabel]
        refine Eq.congr_left (CSP.eval_congr fun u hu => ?_)
        have hult := G.vars_lt u hu
        have hltM := hρ_lt p hp u hult
        simp only [Function.comp_apply, extσ, hltM, ↓reduceDIte]
        rcases u with _ | _ | _ | u'
        · simp [ρ]
        · simp [ρ]
        · simp [ρ]
        · have hu' : u' < G.auxVars := by omega
          simp [ρ, hu']
    -- For every `σ ∈ SolF'`, all `occ N p` and `link N p` for occurrences of the same `v` agree.
    have hfiber_eq : ∀ σ ∈ SolF',
        ∀ p₁ (hp₁ : p₁ < L), ∀ p₂ (hp₂ : p₂ < L),
          vars.getD p₁ 0 = vars.getD p₂ 0 →
          σ ⟨occ N p₁, hρ_lt p₁ hp₁ 2 (by omega)⟩ = σ ⟨occ N p₂, hρ_lt p₂ hp₂ 2 (by omega)⟩ ∧
          σ ⟨link N p₁, hρ_lt p₁ hp₁ 0 (by omega)⟩ = σ ⟨occ N p₁, hρ_lt p₁ hp₁ 2 (by omega)⟩ := by
      intro σ hσ
      have hgad := ((hF'_eval σ).mp hσ).2.2
      have hord : ∀ p (hp : p < L),
          (σ ⟨link N p, hρ_lt p hp 0 (by omega)⟩ = true →
            σ ⟨occ N p, hρ_lt p hp 2 (by omega)⟩ = true) ∧
          (σ ⟨occ N p, hρ_lt p hp 2 (by omega)⟩ = true →
            σ ⟨link N (nextOcc vars p), hρ_lt p hp 1 (by omega)⟩ = true) := by
        intro p hp
        let loc : Fin (3 + G.auxVars) → Bool := fun u =>
          σ ⟨ρ N vars p u.val, hρ_lt p hp u.val u.2⟩
        have hloc_sat : G.formula.eval (withPinsSem sem)
            (fun u => if hu : u < 3 + G.auxVars then loc ⟨u, hu⟩ else false) = true := by
          refine (CSP.eval_congr fun u hu => ?_).trans (hgad p hp)
          have hult := G.vars_lt u hu
          simp only [hult, ↓reduceDIte, loc]
          rcases u with _ | _ | _ | u'
          · simp [ρ]
          · simp [ρ]
          · simp [ρ]
          · simp [ρ, show u' < G.auxVars by omega]
        have ho := G.horder loc hloc_sat
        simpa [loc, ρ] using ho
      let fLink : ℕ → Bool := fun p =>
        if hp : p < L then σ ⟨link N p, hρ_lt p hp 0 (by omega)⟩ else false
      have hfLink_imp : ∀ p < L, fLink p = true → fLink (nextOcc vars p) = true := by
        intro p hp hfp
        have hpn : nextOcc vars p < L := nextOcc_lt hp
        simp only [fLink, hp, hpn, ↓reduceDIte] at hfp ⊢
        exact (hord p hp).2 ((hord p hp).1 hfp)
      have hconst := const_on_fiber_of_nextOcc_imp hfLink_imp
      have hlo_eq : ∀ p (hp : p < L),
          σ ⟨link N p, hρ_lt p hp 0 (by omega)⟩ = σ ⟨occ N p, hρ_lt p hp 2 (by omega)⟩ := by
        intro p hp
        have hpn : nextOcc vars p < L := nextOcc_lt hp
        have hnext_eq : σ ⟨link N (nextOcc vars p), hρ_lt p hp 1 (by omega)⟩ =
            σ ⟨link N p, hρ_lt p hp 0 (by omega)⟩ := by
          have hc := hconst (nextOcc vars p) hpn p hp (getD_nextOcc hp)
          simp only [fLink, hpn, hp, ↓reduceDIte] at hc
          exact hc
        cases hlp : σ ⟨link N p, hρ_lt p hp 0 (by omega)⟩
        · cases hop : σ ⟨occ N p, hρ_lt p hp 2 (by omega)⟩
          · rfl
          · have h1 := (hord p hp).2 hop
            rw [hnext_eq, hlp] at h1
            exact absurd h1 Bool.false_ne_true
        · exact ((hord p hp).1 hlp).symm
      intro p₁ hp₁ p₂ hp₂ hv
      have h12 : σ ⟨link N p₁, hρ_lt p₁ hp₁ 0 (by omega)⟩ =
          σ ⟨link N p₂, hρ_lt p₂ hp₂ 0 (by omega)⟩ := by
        have hc := hconst p₁ hp₁ p₂ hp₂ hv
        simpa [fLink, hp₁, hp₂] using hc
      exact ⟨(hlo_eq p₁ hp₁).symm.trans (h12.trans (hlo_eq p₂ hp₂)), hlo_eq p₁ hp₁⟩
    -- Count `SolF'` via `Finset.card_eq_sum_card_fiberwise` over the projection `proj : SolF' →
    -- SolI`!
    let proj (σ : Fin M → Bool) : Fin N → Bool := fun v =>
      if hv : v.val ∈ vars then
        let p := vars.idxOf v.val
        σ ⟨occ N p, hρ_lt p (List.idxOf_lt_length_iff.mpr hv) 2 (by omega)⟩
      else σ ⟨v.val, by dsimp only [M]; omega⟩
    have hproj_mem : ∀ σ ∈ SolF', proj σ ∈ SolI := by
      intro σ hσ
      obtain ⟨hrew, _, _⟩ := (hF'_eval σ).mp hσ
      simp only [SolI, Finset.mem_filter, Finset.mem_univ, true_and, CSP.eval, List.all_eq_true]
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
      have hci_mem : (I.formula[idx], idx) ∈ I.formula.zipIdx := by
        have hlt : idx < I.formula.zipIdx.length := by simpa using hidx
        have hget : I.formula.zipIdx[idx]'hlt = (I.formula[idx], idx) := by simp
        exact hget ▸ List.getElem_mem hlt
      have hc_rew := List.all_eq_true.mp hrew _ (List.mem_map.mpr ⟨(I.formula[idx], idx), hci_mem,
        rfl⟩)
      simp only [Constraint.eval, withPinsSem_base] at hc_rew ⊢
      refine (congrArg (sem I.formula[idx].rel) ?_).trans hc_rew
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hj_lt : j < I.formula[idx].scope.length := by simpa using hj1
      obtain ⟨hp_lt, hp_get⟩ := getElem_vars_take_add I.formula hidx hj_lt
      set p := (CSP.vars (I.formula.take idx)).length + j
      set v := I.formula[idx].scope[j]
      have hv_mem : v ∈ vars := hp_get ▸ List.getElem_mem hp_lt
      have hv_lt : v < N := hval.2 v hv_mem
      have hidx_lt : vars.idxOf v < L := List.idxOf_lt_length_iff.mpr hv_mem
      have hv_getD : vars.getD (vars.idxOf v) 0 = vars.getD p 0 := by
        rw [getD_eq_getElem' _ _ hidx_lt, getD_eq_getElem' _ _ hp_lt, List.getElem_idxOf,
          hp_get]
      have hocc_eq := (hfiber_eq σ hσ (vars.idxOf v) hidx_lt p hp_lt hv_getD).1
      have hltp : occ I.numVars ((CSP.vars (I.formula.take idx)).length + j) < M :=
        hρ_lt p hp_lt 2 (by omega)
      simp only [List.getElem_map, List.getElem_range, proj, hltp, ↓reduceDIte]
      dsimp only [v] at hv_lt hv_mem
      simp only [hv_lt, hv_mem, ↓reduceDIte]
      exact hocc_eq
    have hfiber_card : ∀ a ∈ SolI,
        (SolF'.filter fun σ => proj σ = a).card = G.mult ^ L := by
      intro a ha
      -- Bijection with `Fintype.piFinset fun p : Fin L => GoodAux (a ⟨vars[p], _⟩)`.
      let valAt (p : Fin L) : Bool :=
        a ⟨vars[p.val], hval.2 _ (List.getElem_mem p.2)⟩
      have hpi : (Fintype.piFinset fun p : Fin L => GoodAux (valAt p)).card = G.mult ^ L := by
        rw [Fintype.card_piFinset]
        simp [hGoodAux_card]
      rw [← hpi]
      symm
      let build (ts : Fin L → Fin G.auxVars → Bool) : Fin M → Bool := fun x =>
        if hN' : x.val < N then
          if x.val ∈ vars then false else a ⟨x.val, hN'⟩
        else
          let p := (x.val - N) / stride
          let r := (x.val - N) % stride
          have hpL : p < L := (Nat.div_lt_iff_lt_mul (by omega : 0 < stride)).mpr (by
            have := x.2; dsimp only [M] at this; omega)
          have hrlt : r < stride := Nat.mod_lt (x.val - N) (by omega : 0 < stride)
          if hr0 : r = 0 then valAt ⟨p, hpL⟩
          else if hr1 : r = 1 then valAt ⟨p, hpL⟩
          else ts ⟨p, hpL⟩ ⟨r - 2, by dsimp only [stride] at hrlt; omega⟩
      have hbuild_occ : ∀ ts (p : Fin L),
          build ts ⟨occ N p.val, hρ_lt p.val p.2 2 (by omega)⟩ = valAt p := fun ts p => by
        have hnot : ¬ (occ N p.val < N) := by dsimp only [occ]; omega
        have hdiv : (occ N p.val - N) / stride = p.val := by
          dsimp only [occ]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega)]
        have hmod : (occ N p.val - N) % stride = 0 := by
          dsimp only [occ]; rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
        simp [build, hnot, hdiv, hmod]
      have hbuild_link : ∀ ts (p : Fin L),
          build ts ⟨link N p.val, hρ_lt p.val p.2 0 (by omega)⟩ = valAt p := fun ts p => by
        have hnot : ¬ (link N p.val < N) := by dsimp only [link]; omega
        have hsub : link N p.val - N = p.val * stride + 1 := by dsimp only [link]; omega
        have hdiv : (link N p.val - N) / stride = p.val := by
          rw [hsub, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (link N p.val - N) % stride = 1 := by
          rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp [build, hnot, hdiv, hmod]
      have hbuild_aux : ∀ ts (p : Fin L) (t : Fin G.auxVars),
          build ts ⟨auxV N p.val t.val, hρ_lt p.val p.2 (t.val + 3) (by omega)⟩ = ts p t := by
        intro ts p t
        have hnot : ¬ (auxV N p.val t.val < N) := by dsimp only [auxV]; omega
        have hsub : auxV N p.val t.val - N = p.val * stride + (2 + t.val) := by
          dsimp only [auxV]; omega
        have hlt_s : 2 + t.val < stride := by dsimp only [stride]; omega
        have hdiv : (auxV N p.val t.val - N) / stride = p.val := by
          rw [hsub, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_s, add_zero]
        have hmod : (auxV N p.val t.val - N) % stride = 2 + t.val := by
          rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_s]
        have hne0 : 2 + t.val ≠ 0 := by omega
        have hne1 : 2 + t.val ≠ 1 := by omega
        simp only [build, hnot, ↓reduceDIte, hdiv, hmod, hne0, hne1]
        congr 1; apply Fin.ext; dsimp only; omega
      refine Finset.card_bij (fun ts _ => build ts) (fun ts hts => ?_)
        (fun ts₁ _ ts₂ _ heq => ?_) (fun σ hσ => ?_)
      · simp only [Fintype.mem_piFinset, GoodAux, Finset.mem_filter, Finset.mem_univ,
        true_and] at hts
        simp only [Finset.mem_filter]
        have hbuild_sat : build ts ∈ SolF' := by
          rw [hF'_eval]
          refine ⟨?_, ?_, ?_⟩
          · -- `rewriteCs I` matches `I.formula` on `a`.
            have ha_sat := (Finset.mem_filter.mp ha).2
            simp only [CSP.eval, List.all_eq_true] at ha_sat ⊢
            intro c hc
            obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hc
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hci
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at hkeq
            have hci2 : ci.2 = k := (congrArg Prod.snd hkeq).symm
            have hidx : ci.2 < I.formula.length := hci2.symm ▸ hk
            have hci1 : I.formula[ci.2] = ci.1 := by
              have h1 : I.formula[k] = ci.1 := congrArg Prod.fst hkeq
              simpa [hci2] using h1
            have ha_c := ha_sat ci.1 (hci1 ▸ List.getElem_mem hidx)
            simp only [Constraint.eval, withPinsSem_base] at ha_c ⊢
            refine (congrArg (sem ci.1.rel) ?_).trans ha_c
            refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            have hj_lt : j < I.formula[ci.2].scope.length := by simpa [hci1] using hj2
            obtain ⟨hp_lt, hp_get⟩ := getElem_vars_take_add I.formula hidx hj_lt
            set p : Fin L := ⟨(CSP.vars (I.formula.take ci.2)).length + j, hp_lt⟩
            have hj_ci : j < ci.1.scope.length := by simpa using hj2
            have hv_lt : ci.1.scope[j]'hj_ci < N := hval.2 _ (List.mem_flatMap.mpr
              ⟨ci.1, hci1 ▸ List.getElem_mem hidx, List.getElem_mem hj_ci⟩)
            have hltp : occ I.numVars ((CSP.vars (I.formula.take ci.2)).length + j) < M :=
              hρ_lt p.val p.2 2 (by omega)
            simp only [List.getElem_map, List.getElem_range, hltp, ↓reduceDIte, hv_lt]
            change build ts ⟨occ N p.val, hρ_lt p.val p.2 2 (by omega)⟩ = _
            rw [hbuild_occ ts p]
            dsimp only [valAt]
            congr 1; apply Fin.ext; dsimp only [p]; rw [hp_get]; simp [hci1]
          · intro v hv hmem
            simp [build, hv, hmem]
          · intro p hp
            refine (CSP.eval_congr fun u hu => ?_).trans (hts ⟨p, hp⟩)
            have hult := G.vars_lt u hu
            rcases u with _ | _ | _ | u'
            · simp [hbuild_link ts ⟨p, hp⟩]
            · have hpn := nextOcc_lt hp
              have hval_eq : valAt ⟨nextOcc vars p, hpn⟩ = valAt ⟨p, hp⟩ := by
                dsimp only [valAt]
                congr 1; apply Fin.ext; dsimp only
                have hg := getD_nextOcc hp
                rw [getD_eq_getElem' _ _ hpn, getD_eq_getElem' _ _ hp] at hg
                exact hg
              simp [hbuild_link ts ⟨nextOcc vars p, hpn⟩, hval_eq]
            · simp [hbuild_occ ts ⟨p, hp⟩]
            · have hu' : u' < G.auxVars := by omega
              have haux := hbuild_aux ts ⟨p, hp⟩ ⟨u', hu'⟩
              simp only [show ¬ (u' + 3 = 0) by omega, show ¬ (u' + 3 = 1) by omega,
                show ¬ (u' + 3 = 2) by omega, show ¬ (u' + 3 < 3) by omega,
                show u' + 3 - 3 < G.auxVars by omega, ↓reduceIte, ↓reduceDIte]
              simpa [show u' + 3 - 3 = u' by omega] using haux
        refine ⟨hbuild_sat, ?_⟩
        funext v
        by_cases hv : v.val ∈ vars
        · have hp := List.idxOf_lt_length_iff.mpr hv
          simp only [proj, hv, ↓reduceDIte]
          rw [hbuild_occ ts ⟨vars.idxOf v.val, hp⟩]
          dsimp only [valAt]
          congr 1; apply Fin.ext; exact List.getElem_idxOf hp
        · simp [proj, hv, build, v.2]
      · funext p t
        have h1 := congrFun heq ⟨auxV N p.val t.val, hρ_lt p.val p.2 (t.val + 3) (by omega)⟩
        rwa [hbuild_aux, hbuild_aux] at h1
      · simp only [Finset.mem_filter] at hσ
        obtain ⟨hσS, hproj_eq⟩ := hσ
        let ts : Fin L → Fin G.auxVars → Bool := fun p t =>
          σ ⟨auxV N p.val t.val, hρ_lt p.val p.2 (t.val + 3) (by omega)⟩
        have hocc_val : ∀ p : Fin L,
            σ ⟨occ N p.val, hρ_lt p.val p.2 2 (by omega)⟩ = valAt p := fun p => by
          set v := vars[p.val]
          have hv_mem : v ∈ vars := List.getElem_mem p.2
          have hv_lt : v < N := hval.2 v hv_mem
          have hidx_lt : vars.idxOf v < L := List.idxOf_lt_length_iff.mpr hv_mem
          have hg : vars.getD p.val 0 = vars.getD (vars.idxOf v) 0 := by
            rw [getD_eq_getElem' _ _ p.2, getD_eq_getElem' _ _ hidx_lt, List.getElem_idxOf]
          have h1 := (hfiber_eq σ hσS p.val p.2 (vars.idxOf v) hidx_lt hg).1
          have h2 := congrFun hproj_eq ⟨v, hv_lt⟩
          simp only [proj, hv_mem, ↓reduceDIte] at h2
          exact h1.trans h2
        have hlink_val : ∀ p : Fin L,
            σ ⟨link N p.val, hρ_lt p.val p.2 0 (by omega)⟩ = valAt p := fun p =>
          (hfiber_eq σ hσS p.val p.2 p.val p.2 rfl).2.trans (hocc_val p)
        refine ⟨ts, ?_, ?_⟩
        · simp only [Fintype.mem_piFinset, GoodAux, Finset.mem_filter, Finset.mem_univ, true_and]
          intro p
          have hgad := ((hF'_eval σ).mp hσS).2.2 p.val p.2
          refine (CSP.eval_congr fun u hu => ?_).trans hgad
          have hult := G.vars_lt u hu
          rcases u with _ | _ | _ | u'
          · simp [hlink_val p]
          · have hpn := nextOcc_lt p.2
            have hval_eq : valAt ⟨nextOcc vars p.val, hpn⟩ = valAt p := by
              dsimp only [valAt]
              congr 1; apply Fin.ext; dsimp only
              have hg := getD_nextOcc p.2
              rw [getD_eq_getElem' _ _ hpn, getD_eq_getElem' _ _ p.2] at hg
              exact hg
            simp [hlink_val ⟨nextOcc vars p.val, hpn⟩, hval_eq]
          · simp [hocc_val p]
          · have hu' : u' < G.auxVars := by omega
            simp only [show ¬ (u' + 3 < 3) by omega, show ¬ (u' + 3 = 0) by omega,
              show ¬ (u' + 3 = 1) by omega, show ¬ (u' + 3 = 2) by omega,
              show u' + 3 - 3 < G.auxVars by omega, ↓reduceIte, ↓reduceDIte, ts]
        · funext x
          by_cases hxN : x.val < N
          · by_cases hv : x.val ∈ vars
            · have hpin := ((hF'_eval σ).mp hσS).2.1 x.val hxN hv
              simp [build, hxN, hv, hpin]
            · have ha_eq := congrFun hproj_eq ⟨x.val, hxN⟩
              simp [proj, hv] at ha_eq
              simp [build, hxN, hv, ha_eq]
          · set p := (x.val - N) / stride
            set r := (x.val - N) % stride
            have hpL : p < L := (Nat.div_lt_iff_lt_mul (by omega : 0 < stride)).mpr (by
              have := x.2; dsimp only [M] at this; omega)
            have hdm : N + p * stride + r = x.val := by
              have := Nat.div_add_mod (x.val - N) stride
              rw [mul_comm] at this; dsimp only [p, r]; omega
            by_cases hr0 : r = 0
            · have hx_eq : x = ⟨occ N p, hρ_lt p hpL 2 (by omega)⟩ :=
                Fin.ext (by dsimp only [occ]; omega)
              rw [hx_eq, hbuild_occ ts ⟨p, hpL⟩, hocc_val ⟨p, hpL⟩]
            · by_cases hr1 : r = 1
              · have hx_eq : x = ⟨link N p, hρ_lt p hpL 0 (by omega)⟩ :=
                  Fin.ext (by dsimp only [link]; omega)
                rw [hx_eq, hbuild_link ts ⟨p, hpL⟩, hlink_val ⟨p, hpL⟩]
              · have hrlt : r < stride := Nat.mod_lt _ (by omega)
                have hr2 : r - 2 < G.auxVars := by dsimp only [stride] at hrlt; omega
                have hx_eq : x = ⟨auxV N p (r - 2), hρ_lt p hpL (r - 2 + 3) (by omega)⟩ :=
                  Fin.ext (by dsimp only [auxV]; omega)
                rw [hx_eq, hbuild_aux ts ⟨p, hpL⟩ ⟨r - 2, hr2⟩]
    rw [Finset.card_eq_sum_card_fiberwise hproj_mem]
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  · simp only [red, mult, hval, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hinv : ¬ ValidCSPd (withPinsArity arity) d invalidInst := fun h => by
      have h0 := h.1.1 ⟨.pinZero, []⟩ (List.mem_cons_self ..)
      simp at h0
    rw [numCSPd_of_not_valid hinv, numCSP_of_not_valid hval]

end Papers.arxiv_1001_4987
