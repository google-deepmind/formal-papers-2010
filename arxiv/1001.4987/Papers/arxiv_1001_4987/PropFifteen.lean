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
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import Papers.arxiv_1001_4987.PropSixGadgets
import Papers.arxiv_1001_4987.BISBlowup
import Papers.arxiv_1001_4987.UnboundedComplexity
import Papers.arxiv_1001_4987.HypergraphReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bound from `OR-conj` / `NAND-conj` to hypergraph independent sets (Proposition 15)

This module proves **Proposition 15** (`prop:ORconj-to-HIS`, `dyer.tex:946-949`): for any finite
language `Γ ⊆ OR-conj` or `Γ ⊆ NAND-conj` with maximum width `w` and maximum variable occurrence
`k` in the normalized formulas defining `Γ`, `#CSP_d(Γ ∪ Γ_pin) ≤_AP #w-HIS_{kd}`.

## Main definitions

* `Papers.arxiv_1001_4987.langMaxWidth`: maximum width among relations in a finite language `Γ`.
* `Papers.arxiv_1001_4987.langMaxVarOcc`: maximum variable occurrence count in normalized
  formulas defining the relations in `Γ`.

## Main results

* `Papers.arxiv_1001_4987.prop_ORconj_to_HIS_lang`, `prop_ORconj_to_HIS` (Proposition 15)
-/

public section

namespace Papers.arxiv_1001_4987


private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Language-level width and maximum variable occurrence -/

/-- The greatest width `relWidth (langRel arity sem r)` over all relations `r` in a finite
constraint language `Γ`. -/
noncomputable def langMaxWidth {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) : ℕ := by
  let _ : Fintype Rel := Fintype.ofFinite Rel
  exact Finset.univ.sup fun r : Rel => relWidth (langRel arity sem r)

/-- The greatest variable occurrence count `relMaxVarOcc (langRel arity sem r)` in the normalized
formulas defining the relations `r` in a finite constraint language `Γ`. -/
noncomputable def langMaxVarOcc {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) : ℕ := by
  let _ : Fintype Rel := Fintype.ofFinite Rel
  exact Finset.univ.sup fun r : Rel => relMaxVarOcc (langRel arity sem r)

theorem relWidth_le_langMaxWidth {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (r : Rel) :
    relWidth (langRel arity sem r) ≤ langMaxWidth arity sem := by
  let : Fintype Rel := Fintype.ofFinite Rel
  unfold langMaxWidth
  exact Finset.le_sup (f := fun r : Rel => relWidth (langRel arity sem r)) (Finset.mem_univ r)

theorem relMaxVarOcc_le_langMaxVarOcc {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (r : Rel) :
    relMaxVarOcc (langRel arity sem r) ≤ langMaxVarOcc arity sem := by
  let : Fintype Rel := Fintype.ofFinite Rel
  unfold langMaxVarOcc
  exact Finset.le_sup (f := fun r : Rel => relMaxVarOcc (langRel arity sem r)) (Finset.mem_univ r)

theorem exists_relWidth_eq_langMaxWidth {Rel : Type} [Finite Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ∃ r : Rel, relWidth (langRel arity sem r) = langMaxWidth arity sem := by
  let : Fintype Rel := Fintype.ofFinite Rel
  unfold langMaxWidth
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun r : Rel => relWidth (langRel arity sem r))
  exact ⟨r, hr.symm⟩

private theorem isAffine_bwComp_iff {r : ℕ} (R : BoolRel r) :
    IsAffine (bwComp R) ↔ IsAffine R := by
  have hpar : ∀ b0 b1 b2 : Bool,
      (!(Cslib.parity 3 ![b0, b1, b2])) = Cslib.parity 3 ![!b0, !b1, !b2] := by decide
  have hdir : ∀ R : BoolRel r, IsAffine R → IsAffine (bwComp R) := by
    intro R hR
    rw [isAffine_iff_parity] at hR ⊢
    intro M hM
    have hM' : ∀ j : Fin 3, (fun i => !(M j i)) ∈ (R : Set (Fin r → Bool)) := fun j =>
      mem_bwComp.mp (hM j)
    have hres : (fun i => Cslib.parity 3 fun j => !(M j i)) ∈ R :=
      Finset.mem_coe.mp (hR (fun j i => !(M j i)) hM')
    change (fun i => Cslib.parity 3 (fun j => M j i)) ∈ bwComp R
    rw [mem_bwComp]
    convert hres using 1
    funext i
    have h1 : (fun j : Fin 3 => M j i) = ![M 0 i, M 1 i, M 2 i] := by
      funext j; fin_cases j <;> rfl
    have h2 : (fun j : Fin 3 => !(M j i)) = ![!(M 0 i), !(M 1 i), !(M 2 i)] := by
      funext j; fin_cases j <;> rfl
    rw [h1, h2, hpar]
  exact ⟨fun h => by simpa [bwComp_bwComp] using hdir (bwComp R) h, hdir R⟩

theorem two_le_langMaxWidth_of_not_affine {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hNotAff : ¬ ∀ r : Rel, IsAffine (langRel arity sem r))
    (hON : (∀ r : Rel, IsORConj (langRel arity sem r)) ∨
      (∀ r : Rel, IsNANDConj (langRel arity sem r))) :
    2 ≤ langMaxWidth arity sem := by
  classical
  push Not at hNotAff
  obtain ⟨r₀, hr₀⟩ := hNotAff
  have hne : (langRel arity sem r₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hr₀ (by rw [hemp]; exact isAffine_empty)
  have hON₀ : IsORConj (langRel arity sem r₀) ∨ IsNANDConj (langRel arity sem r₀) :=
    hON.imp (fun h => h r₀) (fun h => h r₀)
  rcases relWidth_eq_zero_or_two_le' hne hON₀ with hw0 | hw2
  · exfalso
    rcases hON₀ with hO | hN
    · exact hr₀ ((isAffine_iff_relWidth_eq_zero_of_isORConj hO).mpr hw0)
    · have hO' : IsORConj (bwComp (langRel arity sem r₀)) := isORConj_bwComp_iff.mpr hN
      have hw0' : relWidth (bwComp (langRel arity sem r₀)) = 0 := by
        rw [relWidth_bwComp (Or.inr hN), hw0]
      exact hr₀ ((isAffine_bwComp_iff _).mp
        ((isAffine_iff_relWidth_eq_zero_of_isORConj hO').mpr hw0'))
  · exact hw2.trans (relWidth_le_langMaxWidth arity sem r₀)

/-! ### Polynomial-time list deduplication and index lookup helpers -/

private def sameSetList (a b : List ℕ) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

private theorem sameSetList_eq_true_iff (a b : List ℕ) :
    sameSetList a b = true ↔ a.toFinset = b.toFinset := by
  simp only [sameSetList, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Finset.ext_iff, List.mem_toFinset]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩,
    fun h => ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩⟩

private theorem computableInPolyTime_sameSetList {α : Type} {enc : α ↪ List Bool}
    {f g : α → List ℕ} (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => sameSetList (f x) (g x)) enc encBool := by
  have h1 : ComputableInPolyTime (fun x => (f x).all fun u => (g x).contains u) enc encBool :=
    ComputableInPolyTime.allWithInput hf
      (ComputableInPolyTime.contains (hg.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat))
  have h2 : ComputableInPolyTime (fun x => (g x).all fun u => (f x).contains u) enc encBool :=
    ComputableInPolyTime.allWithInput hg
      (ComputableInPolyTime.contains (hf.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat))
  exact h1.bool_and' h2

private def dedupNat (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun i =>
    !(((List.range l.length).filter fun j => decide (j < i)).any fun j =>
      decide (l.getD j 0 = l.getD i 0))).map fun i => l.getD i 0

private theorem mem_dedupNat_iff {l : List ℕ} {x : ℕ} : x ∈ dedupNat l ↔ x ∈ l := by
  classical
  simp only [dedupNat, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, _⟩, rfl⟩
    rw [getD_eq_getElem' _ _ hi]; exact List.getElem_mem hi
  · intro hx
    let S : Finset ℕ := (Finset.range l.length).filter fun i => l.getD i 0 = x
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hx
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi₀, getD_eq_getElem' _ _ hi₀⟩⟩
    let iMin := S.min' hSne
    have hmem := S.min'_mem hSne
    have hiMin_lt : iMin < l.length := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hiMin_eq : l.getD iMin 0 = l[i₀] := (Finset.mem_filter.mp hmem).2
    refine ⟨iMin, ⟨hiMin_lt, fun j ⟨hj_len, hj⟩ hj_eq => ?_⟩, hiMin_eq⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj_len, hj_eq.trans hiMin_eq⟩
    have := S.min'_le j hjS
    omega

private theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup := by
  unfold dedupNat
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj heq
  have hi' := List.mem_filter.mp hi
  have hj' := List.mem_filter.mp hj
  simp only [List.mem_range, Bool.not_eq_true', List.any_eq_false, List.mem_filter,
    decide_eq_true_eq] at hi' hj'
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hj'.2 i ⟨hi'.1, hlt⟩)
  · rfl
  · exact absurd heq.symm (hi'.2 j ⟨hj'.1, hgt⟩)

private theorem length_dedupNat_le (l : List ℕ) : (dedupNat l).length ≤ l.length := by
  unfold dedupNat
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  have hrng : ComputableInPolyTime (fun l : List ℕ => List.range l.length)
      (encList encNat) (encList encNat) :=
    computableInPolyTime_rangeNat.comp (ComputableInPolyTime.length encNat)
  have hkeep : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        !(((List.range p.1.length).filter fun j => decide (j < p.2)).any fun j =>
          decide (p.1.getD j 0 = p.1.getD p.2 0)))
      (encPair (encList encNat) encNat) encBool := by
    have hlt_rng : ComputableInPolyTime
        (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun j => decide (j < p.2))
        (encPair (encList encNat) encNat) (encList encNat) :=
      ComputableInPolyTime.filterWithInput
        (test := fun (p : List ℕ × ℕ) (j : ℕ) => decide (j < p.2))
        (hrng.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).of_enc_eq
            fun _ => rfl)
    have hpred : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ => decide (q.1.1.getD q.2 0 = q.1.1.getD q.1.2 0))
        (encPair (encPair (encList encNat) encNat) encNat) encBool := by
      have hl : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1)
          (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hi : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encList encNat) encNat) encNat) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2)
          (encPair (encPair (encList encNat) encNat) encNat) encNat :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hl hj)
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hl hi)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hlt_rng hpred)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (l : List ℕ) (i : ℕ) =>
      !(((List.range l.length).filter fun j => decide (j < i)).any fun j =>
        decide (l.getD j 0 = l.getD i 0))) hrng hkeep
  exact ComputableInPolyTime.mapWithInput hfilt
    (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))

private def dedupSets (es : List (List ℕ)) : List (List ℕ) :=
  ((List.range es.length).filter fun i =>
    !(((List.range es.length).filter fun j => decide (j < i)).any fun j =>
      sameSetList (es.getD j []) (es.getD i []))).map fun i => es.getD i []

private theorem mem_dedupSets_imp {es : List (List ℕ)} {e : List ℕ} (he : e ∈ dedupSets es) :
    e ∈ es := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hilt : i < es.length := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [getD_eq_getElem' _ _ hilt]; exact List.getElem_mem hilt

private theorem exists_toFinset_eq_of_mem_dedupSets {es : List (List ℕ)} {e : List ℕ}
    (he : e ∈ es) :
    ∃ e' ∈ dedupSets es, e'.toFinset = e.toFinset := by
  classical
  let S : Finset ℕ := (Finset.range es.length).filter fun i => (es.getD i []).toFinset = e.toFinset
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp he
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hi₀, by rw [getD_eq_getElem' _ _ hi₀]⟩⟩
  let iMin := S.min' hSne
  have hmem := S.min'_mem hSne
  have hiMin_lt : iMin < es.length := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  have hiMin_eq : (es.getD iMin []).toFinset = es[i₀].toFinset := (Finset.mem_filter.mp hmem).2
  refine ⟨es.getD iMin [], ?_, hiMin_eq⟩
  refine List.mem_map.mpr ⟨iMin, List.mem_filter.mpr ⟨List.mem_range.mpr hiMin_lt, ?_⟩, rfl⟩
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_filter, List.mem_range,
    decide_eq_true_eq, sameSetList_eq_true_iff]
  rintro j ⟨hj_len, hj⟩ hj_eq
  have hjS : j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hj_len, hj_eq.trans hiMin_eq⟩
  have := S.min'_le j hjS
  omega

private theorem nodup_map_toFinset_dedupSets (es : List (List ℕ)) :
    ((dedupSets es).map List.toFinset).Nodup := by
  unfold dedupSets
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj heq
  simp only [Function.comp_apply] at heq
  have hi' := List.mem_filter.mp hi
  have hj' := List.mem_filter.mp hj
  simp only [List.mem_range, Bool.not_eq_true', List.any_eq_false, List.mem_filter,
    decide_eq_true_eq, sameSetList_eq_true_iff] at hi' hj'
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hj'.2 i ⟨hi'.1, hlt⟩)
  · rfl
  · exact absurd heq.symm (hi'.2 j ⟨hj'.1, hgt⟩)

private theorem countP_dedupSets_le (es : List (List ℕ)) (p : List ℕ → Bool) :
    (dedupSets es).countP p ≤ es.countP p := by
  unfold dedupSets
  rw [List.countP_map]
  have hsub : ((List.range es.length).filter fun i =>
      !(((List.range es.length).filter fun j => decide (j < i)).any fun j =>
        sameSetList (es.getD j []) (es.getD i []))).Sublist
      (List.range es.length) := List.filter_sublist
  have hle : ((List.range es.length).filter fun i =>
      !(((List.range es.length).filter fun j => decide (j < i)).any fun j =>
        sameSetList (es.getD j []) (es.getD i []))).countP (p ∘ fun i => es.getD i []) ≤
      (List.range es.length).countP (p ∘ fun i => es.getD i []) := hsub.countP_le
  have heq : (List.range es.length).countP (p ∘ fun i => es.getD i []) = es.countP p := by
    have hmap : (List.range es.length).map (fun i => es.getD i []) = es := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact getD_eq_getElem' _ _ hi2
    rw [← List.countP_map, hmap]
  exact hle.trans (le_of_eq heq)

private theorem computableInPolyTime_dedupSets :
    ComputableInPolyTime dedupSets (encList (encList encNat)) (encList (encList encNat)) := by
  have hrng : ComputableInPolyTime (fun es : List (List ℕ) => List.range es.length)
      (encList (encList encNat)) (encList encNat) :=
    computableInPolyTime_rangeNat.comp (ComputableInPolyTime.length (encList encNat))
  have hkeep : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ =>
        !(((List.range p.1.length).filter fun j => decide (j < p.2)).any fun j =>
          sameSetList (p.1.getD j []) (p.1.getD p.2 [])))
      (encPair (encList (encList encNat)) encNat) encBool := by
    have hlt_rng : ComputableInPolyTime
        (fun p : List (List ℕ) × ℕ => (List.range p.1.length).filter fun j => decide (j < p.2))
        (encPair (encList (encList encNat)) encNat) (encList encNat) :=
      ComputableInPolyTime.filterWithInput
        (test := fun (p : List (List ℕ) × ℕ) (j : ℕ) => decide (j < p.2))
        (hrng.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).of_enc_eq
            fun _ => rfl)
    have hpred : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ => sameSetList (q.1.1.getD q.2 []) (q.1.1.getD q.1.2 []))
        (encPair (encPair (encList (encList encNat)) encNat) encNat) encBool := by
      have hes : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1)
          (encPair (encPair (encList (encList encNat)) encNat) encNat) (encList (encList encNat)) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hi : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encList (encList encNat)) encNat) encNat) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.2)
          (encPair (encPair (encList (encList encNat)) encNat) encNat) encNat :=
        ComputableInPolyTime.snd _ _
      exact computableInPolyTime_sameSetList
        (ComputableInPolyTime.listGetD_binary (encA := encList encNat) [] hes hj)
        (ComputableInPolyTime.listGetD_binary (encA := encList encNat) [] hes hi)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hlt_rng hpred)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (es : List (List ℕ)) (i : ℕ) =>
      !(((List.range es.length).filter fun j => decide (j < i)).any fun j =>
        sameSetList (es.getD j []) (es.getD i []))) hrng hkeep
  exact ComputableInPolyTime.mapWithInput hfilt
    (ComputableInPolyTime.listGetD_binary (encA := encList encNat) []
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))

private def idxOfNat (l : List ℕ) (v : ℕ) : ℕ :=
  ((List.range l.length).filter fun i => decide (l.getD i 0 = v)).getD 0 0

private theorem idxOfNat_spec {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    idxOfNat l v < l.length ∧ l[idxOfNat l v]'(by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hne : ((List.range l.length).filter fun j => decide (l.getD j 0 = l[i])) ≠ [] := by
        intro hemp
        have hmem : i ∈ (List.range l.length).filter fun j => decide (l.getD j 0 = l[i]) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [getD_eq_getElem' _ _ hi]; simp⟩
        rw [hemp] at hmem; cases hmem
      have h0 := List.getElem_mem (l := (List.range l.length).filter fun j =>
        decide (l.getD j 0 = l[i])) (n := 0) (List.length_pos_of_ne_nil hne)
      have hget : idxOfNat l l[i] =
          ((List.range l.length).filter fun j => decide (l.getD j 0 = l[i]))[0]'(
            List.length_pos_of_ne_nil hne) := by
        unfold idxOfNat; rw [getD_eq_getElem' _ _ (List.length_pos_of_ne_nil hne)]
      rw [hget]
      exact List.mem_range.mp (List.mem_filter.mp h0).1) = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hne : ((List.range l.length).filter fun j => decide (l.getD j 0 = l[i])) ≠ [] := by
    intro hemp
    have hmem : i ∈ (List.range l.length).filter fun j => decide (l.getD j 0 = l[i]) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [getD_eq_getElem' _ _ hi]; simp⟩
    rw [hemp] at hmem; cases hmem
  have h0 := List.getElem_mem (l := (List.range l.length).filter fun j =>
    decide (l.getD j 0 = l[i])) (n := 0) (List.length_pos_of_ne_nil hne)
  have hget : idxOfNat l l[i] =
      ((List.range l.length).filter fun j => decide (l.getD j 0 = l[i]))[0]'(
        List.length_pos_of_ne_nil hne) := by
    unfold idxOfNat; rw [getD_eq_getElem' _ _ (List.length_pos_of_ne_nil hne)]
  have hpair := List.mem_filter.mp (hget ▸ h0)
  have hlt : idxOfNat l l[i] < l.length := List.mem_range.mp hpair.1
  refine ⟨hlt, ?_⟩
  have hEq := of_decide_eq_true hpair.2
  rwa [getD_eq_getElem' _ _ hlt] at hEq

private theorem idxOfNat_eq_of_getElem {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    idxOfNat l l[i] = i := by
  have ⟨_, heq⟩ := idxOfNat_spec (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private theorem computableInPolyTime_idxOfNat {α : Type} {enc : α ↪ List Bool}
    {fl : α → List ℕ} {fv : α → ℕ}
    (hfl : ComputableInPolyTime fl enc (encList encNat))
    (hfv : ComputableInPolyTime fv enc encNat) :
    ComputableInPolyTime (fun x => idxOfNat (fl x) (fv x)) enc encNat := by
  have hrng : ComputableInPolyTime (fun x => List.range (fl x).length) enc (encList encNat) :=
    computableInPolyTime_rangeNat.comp ((ComputableInPolyTime.length encNat).comp hfl)
  have hpred : ComputableInPolyTime
      (fun p : α × ℕ => decide ((fl p.1).getD p.2 0 = fv p.1))
      (encPair enc encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
        (hfl.comp (ComputableInPolyTime.fst enc encNat)) (ComputableInPolyTime.snd enc encNat))
      (hfv.comp (ComputableInPolyTime.fst enc encNat))
  exact ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (ComputableInPolyTime.filterWithInput hrng hpred) (.const 0)

/-! ### Proposition 15 (`prop:ORconj-to-HIS`) -/

/-- **Proposition 15 (language form)** (`prop:ORconj-to-HIS`, `dyer.tex:946-949`): if `Γ ⊆ OR-conj`
or `Γ ⊆ NAND-conj` with every relation of width at most `w` and maximum variable occurrence at most
`k`, then `#CSP_d(Γ ∪ Γ_pin) ≤_AP #w-HIS_{kd}` for every `d : ℕ`. -/
theorem prop_ORconj_to_HIS_lang {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hON : (∀ r : Rel, IsORConj (langRel arity sem r)) ∨
      (∀ r : Rel, IsNANDConj (langRel arity sem r)))
    {w k d : ℕ}
    (hw : ∀ r : Rel, relWidth (langRel arity sem r) ≤ w)
    (hk : ∀ r : Rel, relMaxVarOcc (langRel arity sem r) ≤ k) :
    APReducible (encDeclaredCSP (encWithPins encRel)) encHypergraph
      (numCSPd d (withPinsArity arity) (withPinsSem sem)) (numWHISd w (k * d)) := by
  classical
  cases nonempty_fintype Rel
  -- Unified flag `isOR = true` for `Γ ⊆ OR-conj` and `isOR = false` for `Γ ⊆ NAND-conj`.
  let isOR : Bool := decide (∀ r : Rel, IsORConj (langRel arity sem r))
  -- For each `r : WithPins Rel`, extract `(isEmp, pinGood, pinBad, clauses)`.
  have htab_exists : ∀ r : WithPins Rel,
      ∃ (isEmp : Bool) (pGood pBad : List ℕ) (cls : List (List ℕ)),
        (isEmp = true ↔ langRel (withPinsArity arity) (withPinsSem sem) r = ∅) ∧
        (∀ i ∈ pGood, i < withPinsArity arity r) ∧
        (∀ i ∈ pBad, i < withPinsArity arity r) ∧
        (∀ C ∈ cls, 2 ≤ C.length ∧ C.length ≤ w ∧ C.Nodup ∧ ∀ i ∈ C, i < withPinsArity arity r) ∧
        (∀ i : ℕ, cls.countP (fun C => decide (i ∈ C)) ≤ k) ∧
        (isEmp = false → ∀ a : Fin (withPinsArity arity r) → Bool,
          a ∈ langRel (withPinsArity arity) (withPinsSem sem) r ↔
            (∀ i (hi : i < withPinsArity arity r), i ∈ pGood → a ⟨i, hi⟩ = isOR) ∧
            (∀ i (hi : i < withPinsArity arity r), i ∈ pBad → a ⟨i, hi⟩ = !isOR) ∧
            (∀ C ∈ cls, ∃ i ∈ C, ∃ hi : i < withPinsArity arity r, a ⟨i, hi⟩ = isOR)) := by
    intro r
    cases r with
    | pinZero =>
      refine ⟨false, if isOR then [] else [0], if isOR then [0] else [], [], ?_, ?_, ?_, ?_, ?_,
        fun _ a => ?_⟩
      · simp only [Bool.false_eq_true, false_iff, Finset.eq_empty_iff_forall_notMem, not_forall,
          Classical.not_not]
        exact ⟨fun _ => false, by rw [mem_langRel]; rfl⟩
      · intro i hi; cases isOR <;> simp_all
      · intro i hi; cases isOR <;> simp_all
      · simp
      · simp
      · have h0lt : 0 < withPinsArity arity .pinZero := by simp
        have hmem0 : a ∈ langRel (withPinsArity arity) (withPinsSem sem) .pinZero ↔
            a ⟨0, h0lt⟩ = false := by
          rw [mem_langRel]
          have hof : List.ofFn a = [a ⟨0, h0lt⟩] := rfl
          rw [hof]
          cases a ⟨0, h0lt⟩ <;> simp
        rw [hmem0]
        cases isOR
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil,
            false_implies, implies_true, and_true]
          exact ⟨fun h i hi hi0 => by subst hi0; exact h, fun h => h 0 h0lt rfl⟩
        · simp only [↓reduceIte, List.not_mem_nil, false_implies, implies_true,
            List.mem_singleton, true_and, and_true, Bool.not_true]
          exact ⟨fun h i hi hi0 => by subst hi0; exact h, fun h => h 0 h0lt rfl⟩
    | pinOne =>
      refine ⟨false, if isOR then [0] else [], if isOR then [] else [0], [], ?_, ?_, ?_, ?_, ?_,
        fun _ a => ?_⟩
      · simp only [Bool.false_eq_true, false_iff, Finset.eq_empty_iff_forall_notMem, not_forall,
          Classical.not_not]
        exact ⟨fun _ => true, by rw [mem_langRel]; rfl⟩
      · intro i hi; cases isOR <;> simp_all
      · intro i hi; cases isOR <;> simp_all
      · simp
      · simp
      · have h0lt : 0 < withPinsArity arity .pinOne := by simp
        have hmem1 : a ∈ langRel (withPinsArity arity) (withPinsSem sem) .pinOne ↔
            a ⟨0, h0lt⟩ = true := by
          rw [mem_langRel]
          have hof : List.ofFn a = [a ⟨0, h0lt⟩] := rfl
          rw [hof]
          cases a ⟨0, h0lt⟩ <;> simp
        rw [hmem1]
        cases isOR
        · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_implies, implies_true,
            List.mem_singleton, true_and, and_true, Bool.not_false]
          exact ⟨fun h i hi hi0 => by subst hi0; exact h, fun h => h 0 h0lt rfl⟩
        · simp only [↓reduceIte, List.mem_singleton, List.not_mem_nil, false_implies, implies_true,
            and_true]
          exact ⟨fun h i hi hi0 => by subst hi0; exact h, fun h => h 0 h0lt rfl⟩
    | base r₀ =>
      set R₀ := langRel arity sem r₀
      have hbase : langRel (withPinsArity arity) (withPinsSem sem) (.base r₀) = R₀ := rfl
      by_cases hemp : R₀ = ∅
      · refine ⟨true, [], [], [], ?_, by simp, by simp, by simp, by simp, by simp⟩
        exact ⟨fun _ => hbase.trans hemp, fun _ => rfl⟩
      · have hne : R₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        by_cases hAllOR : ∀ r : Rel, IsORConj (langRel arity sem r)
        · have hisOR : isOR = true := decide_eq_true hAllOR
          obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne (hAllOR r₀)
          have hwφ : φ.width ≤ w := by
            rw [← relWidth_eq_of_normalized_OR hne hnorm hdef]; exact hw r₀
          have hkφ : φ.maxVarOcc ≤ k := by
            rw [← relMaxVarOcc_eq_of_normalized_OR hne hnorm hdef]; exact hk r₀
          let cls := φ.clauses.toList.map fun S => S.toList.map Fin.val
          refine ⟨false, φ.pins1.toList.map Fin.val, φ.pins0.toList.map Fin.val, cls,
            ?_, ?_, ?_, ?_, ?_, fun _ (a : Fin (arity r₀) → Bool) => ?_⟩
          · exact ⟨fun h => (by cases h), fun h => (hemp (hbase.symm.trans h)).elim⟩
          · intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2
          · intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2
          · intro C hC
            obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hC
            have hSm := Finset.mem_toList.mp hS
            refine ⟨by simpa using hnorm.2.1 S hSm,
              by rw [List.length_map, Finset.length_toList]
                 exact (Finset.le_sup (f := Finset.card) hSm).trans hwφ,
              (Finset.nodup_toList S).map Fin.val_injective,
              fun i hi => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2⟩
          · intro i
            by_cases hi : i < arity r₀
            · have hcnt : cls.countP (fun C => decide (i ∈ C)) =
                  (φ.clauses.filter fun S => (⟨i, hi⟩ : Fin (arity r₀)) ∈ S).card := by
                rw [List.countP_map]
                have hnd := Finset.nodup_toList φ.clauses
                rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
                congr 1; ext S
                simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList,
                  Function.comp_apply, decide_eq_true_eq, List.mem_map, Finset.mem_filter,
                  and_congr_right_iff]
                intro _
                exact ⟨fun ⟨j, hj, hji⟩ => by
                    have : j = ⟨i, hi⟩ := Fin.ext hji; exact this ▸ hj,
                  fun hm => ⟨⟨i, hi⟩, hm, rfl⟩⟩
              rw [hcnt]
              calc (φ.clauses.filter fun S => (⟨i, hi⟩ : Fin (arity r₀)) ∈ S).card
                  ≤ (φ.clauses.filter fun S => (⟨i, hi⟩ : Fin (arity r₀)) ∈ S).card +
                      (if (⟨i, hi⟩ : Fin (arity r₀)) ∈ φ.pins0 then 1 else 0) +
                      (if (⟨i, hi⟩ : Fin (arity r₀)) ∈ φ.pins1 then 1 else 0) := by omega
                _ ≤ φ.maxVarOcc := Finset.le_sup (f := fun j : Fin (arity r₀) =>
                      (φ.clauses.filter fun S => j ∈ S).card +
                        (if j ∈ φ.pins0 then 1 else 0) + (if j ∈ φ.pins1 then 1 else 0))
                      (Finset.mem_univ (⟨i, hi⟩ : Fin (arity r₀)))
                _ ≤ k := hkφ
            · have h0 : cls.countP (fun C => decide (i ∈ C)) = 0 := by
                rw [List.countP_eq_zero]
                intro C hC hmem
                obtain ⟨S, _, rfl⟩ := List.mem_map.mp hC
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true hmem)
                exact hi j.2
              omega
          · refine Iff.trans (hdef a) (show φ.evalOR a ↔
                (∀ i (hi : i < arity r₀), i ∈ φ.pins1.toList.map Fin.val → a ⟨i, hi⟩ = isOR) ∧
                (∀ i (hi : i < arity r₀), i ∈ φ.pins0.toList.map Fin.val → a ⟨i, hi⟩ = !isOR) ∧
                ∀ C ∈ cls, ∃ i ∈ C, ∃ hi : i < arity r₀, a ⟨i, hi⟩ = isOR by
              simp only [ORConjFormula.evalOR_iff, hisOR, Bool.not_true]
              constructor
              · rintro ⟨h0, h1, hC⟩
                refine ⟨fun i hi him => ?_, fun i hi him => ?_, fun C hCm => ?_⟩
                · obtain ⟨j, hj, hji⟩ := List.mem_map.mp him
                  have : (⟨i, hi⟩ : Fin (arity r₀)) = j := Fin.ext hji.symm
                  rw [this]; exact h1 j (Finset.mem_toList.mp hj)
                · obtain ⟨j, hj, hji⟩ := List.mem_map.mp him
                  have : (⟨i, hi⟩ : Fin (arity r₀)) = j := Fin.ext hji.symm
                  rw [this]; exact h0 j (Finset.mem_toList.mp hj)
                · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hCm
                  obtain ⟨j, hjS, hja⟩ := hC S (Finset.mem_toList.mp hS)
                  exact ⟨j.val, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hjS, rfl⟩, j.2, hja⟩
              · rintro ⟨h1, h0, hC⟩
                refine ⟨fun j hj => h0 j.val j.2
                    (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩),
                  fun j hj => h1 j.val j.2 (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩),
                  fun S hS => ?_⟩
                obtain ⟨i, hi, hilt, hia⟩ := hC (S.toList.map Fin.val)
                  (List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩)
                obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi
                have : j = ⟨i, hilt⟩ := Fin.ext hji
                exact ⟨j, Finset.mem_toList.mp hj, this ▸ hia⟩)
        · have hAllNAND : ∀ r : Rel, IsNANDConj (langRel arity sem r) := hON.resolve_left hAllOR
          have hisOR : isOR = false := decide_eq_false hAllOR
          obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_NAND hne (hAllNAND r₀)
          have hwφ : φ.width ≤ w := by
            rw [← relWidth_eq_of_normalized_NAND hne hnorm hdef]; exact hw r₀
          have hkφ : φ.maxVarOcc ≤ k := by
            rw [← relMaxVarOcc_eq_of_normalized_NAND hne hnorm hdef]; exact hk r₀
          let cls := φ.clauses.toList.map fun S => S.toList.map Fin.val
          refine ⟨false, φ.pins0.toList.map Fin.val, φ.pins1.toList.map Fin.val, cls,
            ?_, ?_, ?_, ?_, ?_, fun _ (a : Fin (arity r₀) → Bool) => ?_⟩
          · exact ⟨fun h => (by cases h), fun h => (hemp (hbase.symm.trans h)).elim⟩
          · intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2
          · intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2
          · intro C hC
            obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hC
            have hSm := Finset.mem_toList.mp hS
            refine ⟨by simpa using hnorm.2.1 S hSm,
              by rw [List.length_map, Finset.length_toList]
                 exact (Finset.le_sup (f := Finset.card) hSm).trans hwφ,
              (Finset.nodup_toList S).map Fin.val_injective,
              fun i hi => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2⟩
          · intro i
            by_cases hi : i < arity r₀
            · have hcnt : cls.countP (fun C => decide (i ∈ C)) =
                  (φ.clauses.filter fun S => (⟨i, hi⟩ : Fin (arity r₀)) ∈ S).card := by
                rw [List.countP_map]
                have hnd := Finset.nodup_toList φ.clauses
                rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
                congr 1; ext S
                simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList,
                  Function.comp_apply, decide_eq_true_eq, List.mem_map, Finset.mem_filter,
                  and_congr_right_iff]
                intro _
                exact ⟨fun ⟨j, hj, hji⟩ => by
                    have : j = ⟨i, hi⟩ := Fin.ext hji; exact this ▸ hj,
                  fun hm => ⟨⟨i, hi⟩, hm, rfl⟩⟩
              rw [hcnt]
              calc (φ.clauses.filter fun S => (⟨i, hi⟩ : Fin (arity r₀)) ∈ S).card
                  ≤ (φ.clauses.filter fun S => (⟨i, hi⟩ : Fin (arity r₀)) ∈ S).card +
                      (if (⟨i, hi⟩ : Fin (arity r₀)) ∈ φ.pins0 then 1 else 0) +
                      (if (⟨i, hi⟩ : Fin (arity r₀)) ∈ φ.pins1 then 1 else 0) := by omega
                _ ≤ φ.maxVarOcc := Finset.le_sup (f := fun j : Fin (arity r₀) =>
                      (φ.clauses.filter fun S => j ∈ S).card +
                        (if j ∈ φ.pins0 then 1 else 0) + (if j ∈ φ.pins1 then 1 else 0))
                      (Finset.mem_univ (⟨i, hi⟩ : Fin (arity r₀)))
                _ ≤ k := hkφ
            · have h0 : cls.countP (fun C => decide (i ∈ C)) = 0 := by
                rw [List.countP_eq_zero]
                intro C hC hmem
                obtain ⟨S, _, rfl⟩ := List.mem_map.mp hC
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true hmem)
                exact hi j.2
              omega
          · refine Iff.trans (hdef a) (show φ.evalNAND a ↔
                (∀ i (hi : i < arity r₀), i ∈ φ.pins0.toList.map Fin.val → a ⟨i, hi⟩ = isOR) ∧
                (∀ i (hi : i < arity r₀), i ∈ φ.pins1.toList.map Fin.val → a ⟨i, hi⟩ = !isOR) ∧
                ∀ C ∈ cls, ∃ i ∈ C, ∃ hi : i < arity r₀, a ⟨i, hi⟩ = isOR by
              simp only [ORConjFormula.evalNAND_iff, hisOR, Bool.not_false]
              constructor
              · rintro ⟨h0, h1, hC⟩
                refine ⟨fun i hi him => ?_, fun i hi him => ?_, fun C hCm => ?_⟩
                · obtain ⟨j, hj, hji⟩ := List.mem_map.mp him
                  have : (⟨i, hi⟩ : Fin (arity r₀)) = j := Fin.ext hji.symm
                  rw [this]; exact h0 j (Finset.mem_toList.mp hj)
                · obtain ⟨j, hj, hji⟩ := List.mem_map.mp him
                  have : (⟨i, hi⟩ : Fin (arity r₀)) = j := Fin.ext hji.symm
                  rw [this]; exact h1 j (Finset.mem_toList.mp hj)
                · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hCm
                  obtain ⟨j, hjS, hja⟩ := hC S (Finset.mem_toList.mp hS)
                  exact ⟨j.val, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hjS, rfl⟩, j.2, hja⟩
              · rintro ⟨h0, h1, hC⟩
                refine ⟨fun j hj => h0 j.val j.2
                    (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩),
                  fun j hj => h1 j.val j.2 (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩),
                  fun S hS => ?_⟩
                obtain ⟨i, hi, hilt, hia⟩ := hC (S.toList.map Fin.val)
                  (List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩)
                obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi
                have : j = ⟨i, hilt⟩ := Fin.ext hji
                exact ⟨j, Finset.mem_toList.mp hj, this ▸ hia⟩)
  choose isEmp pGoodTab pBadTab clsTab hisEmp hpGoodLt hpBadLt hclsProp hclsOcc htabSpec
    using htab_exists
  -- Instance-level extraction from `I : DeclaredCSP (WithPins Rel)`.
  let pinGoodVars (I : DeclaredCSP (WithPins Rel)) : List ℕ :=
    I.formula.flatMap fun c => (pGoodTab c.rel).map fun i => c.scope.getD i 0
  let pinBadVars (I : DeclaredCSP (WithPins Rel)) : List ℕ :=
    I.formula.flatMap fun c => (pBadTab c.rel).map fun i => c.scope.getD i 0
  let rawEdges (I : DeclaredCSP (WithPins Rel)) : List (List ℕ) :=
    I.formula.flatMap fun c => (clsTab c.rel).map fun C => C.map fun i => c.scope.getD i 0
  let shrunkEdges (I : DeclaredCSP (WithPins Rel)) : List (List ℕ) :=
    let pg := pinGoodVars I
    let pb := pinBadVars I
    ((rawEdges I).filter fun E => !(E.any fun v => pg.contains v)).map fun E =>
      dedupNat (E.filter fun v => !(pb.contains v))
  let hasEmptyRel (I : DeclaredCSP (WithPins Rel)) : Bool :=
    I.formula.any fun c => isEmp c.rel
  let hasPinConflict (I : DeclaredCSP (WithPins Rel)) : Bool :=
    (pinGoodVars I).any fun v => (pinBadVars I).contains v
  let hasEmptyClause (I : DeclaredCSP (WithPins Rel)) : Bool :=
    (shrunkEdges I).any List.isEmpty
  let freeVars (I : DeclaredCSP (WithPins Rel)) : List ℕ :=
    let pg := pinGoodVars I
    let pb := pinBadVars I
    (List.range I.numVars).filter fun v => !(pg.contains v || pb.contains v)
  let invalidH : HypergraphInstance := ⟨0, [[]]⟩
  have hinvalidH : ¬ invalidH.Valid w (k * d) := fun h => by
    have h0 := h.1 [] List.mem_cons_self
    simp at h0
  let red (I : DeclaredCSP (WithPins Rel)) : HypergraphInstance :=
    if decide (ValidCSPd (withPinsArity arity) d I) &&
        !(hasEmptyRel I || hasPinConflict I || hasEmptyClause I) then
      let fv := freeVars I
      let es := dedupSets ((shrunkEdges I).map fun E => E.map (idxOfNat fv))
      ⟨fv.length, es⟩
    else invalidH
  -- Polynomial-time computability of `red`.
  have hred_poly : ComputableInPolyTime red
      (encDeclaredCSP (encWithPins encRel)) encHypergraph := by
    let encW := encWithPins encRel
    let encI := encDeclaredCSP encW
    have hval := computableInPolyTime_validCSPd encW (withPinsArity arity) d
    have hF : ComputableInPolyTime (fun I : DeclaredCSP (WithPins Rel) => I.formula)
        encI (encCSP encW encNat) := encDeclaredCSP_formula_polyTime encW .id'
    have hN : ComputableInPolyTime (fun I : DeclaredCSP (WithPins Rel) => I.numVars)
        encI encUnary := encDeclaredCSP_numVars_polyTime encW .id'
    have hpg : ComputableInPolyTime pinGoodVars encI (encList encNat) := by
      have hc : ComputableInPolyTime
          (fun c : Constraint (WithPins Rel) ℕ => (pGoodTab c.rel).map fun i => c.scope.getD i 0)
          (encConstraint encW encNat) (encList encNat) :=
        ComputableInPolyTime.mapWithInput
          ((ComputableInPolyTime.of_finite pGoodTab).comp (encConstraint_rel_polyTime .id'))
          (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
            (encConstraint_scope_polyTime (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.flatMapWithInput hF (hc.comp (ComputableInPolyTime.snd encI _))
    have hpb : ComputableInPolyTime pinBadVars encI (encList encNat) := by
      have hc : ComputableInPolyTime
          (fun c : Constraint (WithPins Rel) ℕ => (pBadTab c.rel).map fun i => c.scope.getD i 0)
          (encConstraint encW encNat) (encList encNat) :=
        ComputableInPolyTime.mapWithInput
          ((ComputableInPolyTime.of_finite pBadTab).comp (encConstraint_rel_polyTime .id'))
          (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
            (encConstraint_scope_polyTime (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.flatMapWithInput hF (hc.comp (ComputableInPolyTime.snd encI _))
    have hraw : ComputableInPolyTime rawEdges encI (encList (encList encNat)) := by
      have hmapC : ComputableInPolyTime
          (fun p : Constraint (WithPins Rel) ℕ × List ℕ => p.2.map fun i => p.1.scope.getD i 0)
          (encPair (encConstraint encW encNat) (encList encNat)) (encList encNat) :=
        ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
            (encConstraint_scope_polyTime
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
            (ComputableInPolyTime.snd _ _))
      have hc : ComputableInPolyTime
          (fun c : Constraint (WithPins Rel) ℕ =>
            (clsTab c.rel).map fun C => C.map fun i => c.scope.getD i 0)
          (encConstraint encW encNat) (encList (encList encNat)) :=
        ComputableInPolyTime.mapWithInput
          ((ComputableInPolyTime.of_finite clsTab).comp (encConstraint_rel_polyTime .id')) hmapC
      exact ComputableInPolyTime.flatMapWithInput hF (hc.comp (ComputableInPolyTime.snd encI _))
    have hshrunk : ComputableInPolyTime shrunkEdges encI (encList (encList encNat)) := by
      have hkeep : ComputableInPolyTime
          (fun p : DeclaredCSP (WithPins Rel) × List ℕ =>
            !(p.2.any fun v => (pinGoodVars p.1).contains v))
          (encPair encI (encList encNat)) encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.contains
              (hpg.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
              (ComputableInPolyTime.snd _ _)))
      have hfilt := ComputableInPolyTime.filterWithInput
        (test := fun I E => !(E.any fun v => (pinGoodVars I).contains v)) hraw hkeep
      have hstrip : ComputableInPolyTime
          (fun p : DeclaredCSP (WithPins Rel) × List ℕ =>
            dedupNat (p.2.filter fun v => !((pinBadVars p.1).contains v)))
          (encPair encI (encList encNat)) (encList encNat) :=
        computableInPolyTime_dedupNat.comp
          (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.contains
                (hpb.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
                (ComputableInPolyTime.snd _ _))))
      exact ComputableInPolyTime.mapWithInput hfilt hstrip
    have hempRel : ComputableInPolyTime hasEmptyRel encI encBool :=
      ComputableInPolyTime.anyWithInput hF
        ((ComputableInPolyTime.of_finite isEmp).comp
          (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)))
    have hconf : ComputableInPolyTime hasPinConflict encI encBool :=
      ComputableInPolyTime.anyWithInput hpg
        (ComputableInPolyTime.contains (hpb.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))
    have hempCl : ComputableInPolyTime hasEmptyClause encI encBool :=
      ComputableInPolyTime.anyWithInput hshrunk
        ((ComputableInPolyTime.listIsEmpty' encNat).comp (ComputableInPolyTime.snd _ _))
    have hfv : ComputableInPolyTime freeVars encI (encList encNat) :=
      ComputableInPolyTime.filterWithInput (computableInPolyTime_rangeNat.comp hN)
        (ComputableInPolyTime.bool_not.comp
          ((ComputableInPolyTime.contains (hpg.comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _)).bool_or'
            (ComputableInPolyTime.contains (hpb.comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _))))
    have hfvLen : ComputableInPolyTime (fun I => (freeVars I).length) encI encUnary :=
      (ComputableInPolyTime.length encNat).comp hfv
    have hes : ComputableInPolyTime
        (fun I => dedupSets ((shrunkEdges I).map fun E => E.map (idxOfNat (freeVars I))))
        encI (encList (encList encNat)) := by
      have hrelabel : ComputableInPolyTime
          (fun p : DeclaredCSP (WithPins Rel) × List ℕ => p.2.map (idxOfNat (freeVars p.1)))
          (encPair encI (encList encNat)) (encList encNat) :=
        ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
          (computableInPolyTime_idxOfNat
            (hfv.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
            (ComputableInPolyTime.snd _ _))
      exact computableInPolyTime_dedupSets.comp (ComputableInPolyTime.mapWithInput hshrunk hrelabel)
    have hcond : ComputableInPolyTime
        (fun I => decide (ValidCSPd (withPinsArity arity) d I) &&
          !(hasEmptyRel I || hasPinConflict I || hasEmptyClause I)) encI encBool :=
      hval.bool_and'
        (ComputableInPolyTime.bool_not.comp ((hempRel.bool_or' hconf).bool_or' hempCl))
    exact hcond.ite' (encHypergraph_mk_polyTime hfvLen hes) (.const invalidH)
  -- Exact multiplicity-1 reduction via `APReducible.of_exact_mul`.
  refine APReducible.of_exact_mul red (fun _ => 1) hred_poly (.const 1) (fun _ => le_rfl)
    (fun I => ?_) (hasPolyBitLength_numCSPd (encWithPins encRel) d (withPinsArity arity)
      (withPinsSem sem))
  rw [one_mul]
  by_cases hv : ValidCSPd (withPinsArity arity) d I
  · -- Semantics of `I.formula.eval` when `hasEmptyRel I = false`.
    have heval_iff : hasEmptyRel I = false → ∀ σ : ℕ → Bool,
        I.formula.eval (withPinsSem sem) σ = true ↔
          (∀ v ∈ pinGoodVars I, σ v = isOR) ∧
          (∀ v ∈ pinBadVars I, σ v = !isOR) ∧
          (∀ E ∈ rawEdges I, ∃ v ∈ E, σ v = isOR) := by
      intro hne σ
      have hc_iff : ∀ c ∈ I.formula,
          c.eval (withPinsSem sem) σ = true ↔
            (∀ i ∈ pGoodTab c.rel, σ (c.scope.getD i 0) = isOR) ∧
            (∀ i ∈ pBadTab c.rel, σ (c.scope.getD i 0) = !isOR) ∧
            (∀ C ∈ clsTab c.rel, ∃ i ∈ C, σ (c.scope.getD i 0) = isOR) := by
        intro c hc
        have hlen := hv.1.1 c hc
        have hne_c : isEmp c.rel = false := by
          rw [Bool.eq_false_iff]; intro ht
          have h1 : hasEmptyRel I = true := List.any_eq_true.mpr ⟨c, hc, ht⟩
          rw [h1] at hne; cases hne
        let a : Fin (withPinsArity arity c.rel) → Bool := fun i => σ (c.scope.getD i.val 0)
        have hof : c.scope.map σ = List.ofFn a := by
          refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
          have hilt : i < c.scope.length := by simpa using hi1
          simp only [List.getElem_map, List.getElem_ofFn, a]
          rw [getD_eq_getElem' _ _ hilt]
        have hce : c.eval (withPinsSem sem) σ = true ↔
            a ∈ langRel (withPinsArity arity) (withPinsSem sem) c.rel := by
          rw [mem_langRel, Constraint.eval, hof]
        rw [hce, htabSpec c.rel hne_c a]
        constructor
        · rintro ⟨hG, hB, hC⟩
          refine ⟨fun i hi => hG i (hpGoodLt c.rel i hi) hi,
            fun i hi => hB i (hpBadLt c.rel i hi) hi, fun C hCm => ?_⟩
          obtain ⟨i, hi, _, hia⟩ := hC C hCm
          exact ⟨i, hi, hia⟩
        · rintro ⟨hG, hB, hC⟩
          refine ⟨fun i _ hi => hG i hi, fun i _ hi => hB i hi, fun C hCm => ?_⟩
          obtain ⟨i, hi, hia⟩ := hC C hCm
          exact ⟨i, hi, (hclsProp c.rel C hCm).2.2.2 i hi, hia⟩
      simp only [CSP.eval, List.all_eq_true]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · intro v hvG
          obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hvG
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
          exact ((hc_iff c hc).mp (hall c hc)).1 i hi
        · intro v hvB
          obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hvB
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
          exact ((hc_iff c hc).mp (hall c hc)).2.1 i hi
        · intro E hE
          obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hE
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hm
          obtain ⟨i, hi, hia⟩ := ((hc_iff c hc).mp (hall c hc)).2.2 C hC
          exact ⟨c.scope.getD i 0, List.mem_map.mpr ⟨i, hi, rfl⟩, hia⟩
      · rintro ⟨hG, hB, hE⟩ c hc
        refine (hc_iff c hc).mpr ⟨fun i hi => hG _ ?_, fun i hi => hB _ ?_, fun C hC => ?_⟩
        · exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
        · exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
        · obtain ⟨v, hvE, hσv⟩ := hE _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨C, hC, rfl⟩⟩)
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvE
          exact ⟨i, hi, hσv⟩
    by_cases hsat_ok : (hasEmptyRel I || hasPinConflict I || hasEmptyClause I) = false
    · have hcond_t : (decide (ValidCSPd (withPinsArity arity) d I) &&
          !(hasEmptyRel I || hasPinConflict I || hasEmptyClause I)) = true := by
        simp only [decide_eq_true hv, hsat_ok, Bool.not_false, Bool.and_self]
      simp only [red, hcond_t, ↓reduceIte]
      have hne_rel : hasEmptyRel I = false := by
        cases h : hasEmptyRel I <;> simp [h] at hsat_ok ⊢
      have hno_conf : hasPinConflict I = false := by
        cases h : hasPinConflict I <;> simp [h] at hsat_ok ⊢
      have hno_emp : hasEmptyClause I = false := by
        cases h : hasEmptyClause I <;> simp [h] at hsat_ok ⊢
      set fv := freeVars I
      set es := dedupSets ((shrunkEdges I).map fun E => E.map (idxOfNat fv))
      have hfv_nd : fv.Nodup := List.nodup_range.filter _
      have hfv_mem : ∀ v, v ∈ fv ↔ v < I.numVars ∧ v ∉ pinGoodVars I ∧ v ∉ pinBadVars I := by
        intro v; simp [fv, freeVars]
      have hdisj_pins : ∀ v, ¬ (v ∈ pinGoodVars I ∧ v ∈ pinBadVars I) := fun v ⟨hG, hB⟩ => by
        have h1 : hasPinConflict I = true :=
          List.any_eq_true.mpr ⟨v, hG, List.contains_iff_mem.mpr hB⟩
        rw [h1] at hno_conf; cases hno_conf
      have hshrunk_sub : ∀ E ∈ shrunkEdges I,
          1 ≤ E.length ∧ E.length ≤ w ∧ E.Nodup ∧ ∀ v ∈ E, v ∈ fv := by
        intro E hE
        obtain ⟨E₀, hE₀_f, rfl⟩ := List.mem_map.mp hE
        obtain ⟨hE₀_raw, hnoG⟩ := List.mem_filter.mp hE₀_f
        obtain ⟨c, hc, hCmap⟩ := List.mem_flatMap.mp hE₀_raw
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hCmap
        have hCprop := hclsProp c.rel C hC
        have hne_E : dedupNat ((C.map fun i => c.scope.getD i 0).filter fun v =>
            !(pinBadVars I).contains v) ≠ [] := by
          intro hemp
          have h1 : hasEmptyClause I = true :=
            List.any_eq_true.mpr ⟨_, hE, List.isEmpty_iff.mpr hemp⟩
          rw [h1] at hno_emp; cases hno_emp
        refine ⟨List.length_pos_of_ne_nil hne_E,
          (length_dedupNat_le _).trans ((List.length_filter_le _ _).trans
            (by simpa using hCprop.2.1)),
          nodup_dedupNat _, fun v hvE => ?_⟩
        rw [mem_dedupNat_iff, List.mem_filter] at hvE
        obtain ⟨hv_map, hv_notB⟩ := hvE
        obtain ⟨i, hiC, rfl⟩ := List.mem_map.mp hv_map
        have hilt : i < c.scope.length := by rw [hv.1.1 c hc]; exact hCprop.2.2.2 i hiC
        have hv_lt : c.scope.getD i 0 < I.numVars := by
          rw [getD_eq_getElem' _ _ hilt]
          exact hv.1.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hilt⟩)
        have hv_notG : c.scope.getD i 0 ∉ pinGoodVars I := by
          intro hG
          simp only [Bool.not_eq_true', List.any_eq_false, List.mem_map,
            List.contains_iff_mem] at hnoG
          exact hnoG (c.scope.getD i 0) ⟨i, hiC, rfl⟩ hG
        have hv_notB' : c.scope.getD i 0 ∉ pinBadVars I := by
          simpa [List.contains_iff_mem] using hv_notB
        exact (hfv_mem _).mpr ⟨hv_lt, hv_notG, hv_notB'⟩
      -- Show `⟨fv.length, es⟩` is `Valid w (k * d)`.
      have hvalidH : HypergraphInstance.Valid w (k * d) ⟨fv.length, es⟩ := by
        refine ⟨?_, nodup_map_toFinset_dedupSets _, ?_⟩
        · intro e he
          have he' := mem_dedupSets_imp he
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp he'
          obtain ⟨hE1, hEw, hEnd, hEfv⟩ := hshrunk_sub E hE
          refine ⟨by simpa using hE1, by simpa using hEw, ?_, fun u hu => ?_⟩
          · refine List.Nodup.map_on ?_ hEnd
            intro a ha b hb heq
            have ha' := idxOfNat_spec (hEfv a ha)
            have hb' := idxOfNat_spec (hEfv b hb)
            rw [← ha'.2, ← hb'.2]; simp only [heq]
          · obtain ⟨v, hvE, rfl⟩ := List.mem_map.mp hu
            exact (idxOfNat_spec (hEfv v hvE)).1
        · intro idx
          by_cases hidx : idx < fv.length
          · set u := fv[idx]
            have hstep1 : es.countP (fun e => decide (idx ∈ e)) ≤
                ((shrunkEdges I).map fun E => E.map (idxOfNat fv)).countP
                  (fun e => decide (idx ∈ e)) := countP_dedupSets_le _ _
            have hstep2 : ((shrunkEdges I).map fun E => E.map (idxOfNat fv)).countP
                  (fun e => decide (idx ∈ e)) ≤ (rawEdges I).countP (fun E => decide (u ∈ E)) := by
              rw [List.countP_map]
              have hle1 : (shrunkEdges I).countP (fun E => decide (idx ∈ E.map (idxOfNat fv))) ≤
                  (shrunkEdges I).countP (fun E => decide (u ∈ E)) := by
                have hpt : ∀ E ∈ shrunkEdges I,
                    decide (idx ∈ E.map (idxOfNat fv)) = decide (u ∈ E) := fun E hE => by
                  have hEfv := (hshrunk_sub E hE).2.2.2
                  rw [decide_eq_decide]
                  constructor
                  · intro hm
                    obtain ⟨v, hvE, hv_idx⟩ := List.mem_map.mp hm
                    have hv_spec := idxOfNat_spec (hEfv v hvE)
                    have : v = u := by rw [← hv_spec.2]; simp only [u, hv_idx]
                    exact this ▸ hvE
                  · intro huE
                    exact List.mem_map.mpr ⟨u, huE, idxOfNat_eq_of_getElem hfv_nd hidx⟩
                have hgen : ∀ (l : List (List ℕ)) (p q : List ℕ → Bool),
                    (∀ x ∈ l, p x = q x) → l.countP p = l.countP q := by
                  intro l p q hpq; induction l with
                  | nil => simp
                  | cons a tl ih =>
                    simp [List.countP_cons, hpq a List.mem_cons_self,
                      ih fun x hx => hpq x (List.mem_cons_of_mem _ hx)]
                exact le_of_eq (hgen _ _ _ hpt)
              refine hle1.trans ?_
              unfold shrunkEdges
              rw [List.countP_map]
              have hmono : ∀ (l : List (List ℕ)) (p q : List ℕ → Bool),
                  (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q := by
                intro l p q hpq; induction l with
                | nil => simp
                | cons a tl ih =>
                  simp only [List.countP_cons]
                  have hih := ih fun x hx => hpq x (List.mem_cons_of_mem _ hx)
                  cases hp : p a
                  · simp; omega
                  · simp [hpq a List.mem_cons_self hp]; omega
              have hle2 : ((rawEdges I).filter fun E =>
                    !(E.any fun v => (pinGoodVars I).contains v)).countP
                    (fun E => decide (u ∈ dedupNat
                      (E.filter fun v => !(pinBadVars I).contains v))) ≤
                  ((rawEdges I).filter fun E =>
                    !(E.any fun v => (pinGoodVars I).contains v)).countP
                    (fun E => decide (u ∈ E)) := by
                refine hmono _ _ _ fun E _ hmem => ?_
                have hu' := of_decide_eq_true hmem
                rw [mem_dedupNat_iff, List.mem_filter] at hu'
                exact decide_eq_true hu'.1
              exact hle2.trans List.filter_sublist.countP_le
            have hstep3 : (rawEdges I).countP (fun E => decide (u ∈ E)) ≤
                k * I.formula.vars.count u := by
              have hc_bound : ∀ c ∈ I.formula,
                  ((clsTab c.rel).map fun C => C.map fun i => c.scope.getD i 0).countP
                    (fun E => decide (u ∈ E)) ≤ k * c.scope.count u := by
                intro c hc
                rw [List.countP_map]
                have hlen := hv.1.1 c hc
                set Iu : Finset ℕ := (Finset.range c.scope.length).filter fun i =>
                  c.scope.getD i 0 = u
                have hIu_card : Iu.card = c.scope.count u := by
                  rw [List.count_eq_countP, List.countP_eq_length_filter]
                  have hmap : (List.range c.scope.length).map (fun i => c.scope.getD i 0) =
                      c.scope := by
                    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
                    simp only [List.getElem_map, List.getElem_range]
                    exact getD_eq_getElem' _ _ hi2
                  have : (c.scope.filter fun x => x == u).length =
                      ((List.range c.scope.length).filter fun i =>
                        decide (c.scope.getD i 0 = u)).length := by
                    conv_lhs => rw [← hmap]
                    rw [List.filter_map, List.length_map]
                    rfl
                  rw [this, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
                  congr 1; ext i; simp [Iu, List.mem_range]
                have hsub : ∀ C ∈ clsTab c.rel,
                    (if decide (u ∈ C.map fun i => c.scope.getD i 0) then 1 else 0) ≤
                      ∑ i ∈ Iu, if decide (i ∈ C) then 1 else 0 := by
                  intro C hC
                  by_cases huC : u ∈ C.map fun i => c.scope.getD i 0
                  · simp only [huC, decide_true, ↓reduceIte]
                    obtain ⟨i, hiC, hi_eq⟩ := List.mem_map.mp huC
                    have hilt : i < c.scope.length := by
                      rw [hlen]; exact (hclsProp c.rel C hC).2.2.2 i hiC
                    have hiIu : i ∈ Iu := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hi_eq⟩
                    calc 1 = if decide (i ∈ C) then 1 else 0 := by simp [hiC]
                      _ ≤ ∑ j ∈ Iu, if decide (j ∈ C) then 1 else 0 :=
                        Finset.single_le_sum (f := fun j => if decide (j ∈ C) then 1 else 0)
                          (fun _ _ => Nat.zero_le _) hiIu
                  · simp only [huC, decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact Nat.zero_le _
                have hcnt_sum : ∀ (l : List (List ℕ)) (p : List ℕ → Bool),
                    l.countP p = (l.map fun C => if p C then 1 else 0).sum := by
                  intro l p; induction l with
                  | nil => simp
                  | cons a tl ih =>
                    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
                    cases p a <;> simp [add_comm]
                have hsum_le : ∀ (l : List (List ℕ)) (f g : List ℕ → ℕ),
                    (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
                  intro l f g hfg; induction l with
                  | nil => simp
                  | cons a tl ih =>
                    simp only [List.map_cons, List.sum_cons]
                    exact Nat.add_le_add (hfg a List.mem_cons_self)
                      (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
                have hswap : ∀ (l : List (List ℕ)),
                    (l.map fun C => ∑ i ∈ Iu, if decide (i ∈ C) then 1 else 0).sum =
                      ∑ i ∈ Iu, l.countP (fun C => decide (i ∈ C)) := by
                  intro l; induction l with
                  | nil => simp
                  | cons a tl ih =>
                    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib,
                      List.countP_cons]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    cases decide (i ∈ a) <;> simp [add_comm]
                calc (clsTab c.rel).countP (fun C => decide (u ∈ C.map fun i => c.scope.getD i 0))
                    = ((clsTab c.rel).map fun C =>
                        if decide (u ∈ C.map fun i => c.scope.getD i 0) then 1 else 0).sum :=
                      hcnt_sum _ _
                  _ ≤ ((clsTab c.rel).map fun C =>
                        ∑ i ∈ Iu, if decide (i ∈ C) then 1 else 0).sum := hsum_le _ _ _ hsub
                  _ = ∑ i ∈ Iu, (clsTab c.rel).countP (fun C => decide (i ∈ C)) := hswap _
                  _ ≤ ∑ _i ∈ Iu, k := Finset.sum_le_sum fun i _ => hclsOcc c.rel i
                  _ = Iu.card * k := by rw [Finset.sum_const, smul_eq_mul]
                  _ = k * c.scope.count u := by rw [hIu_card, mul_comm]
              have hflat_ind : ∀ l : CSP (WithPins Rel) ℕ,
                  (∀ c ∈ l, ((clsTab c.rel).map fun C => C.map fun i => c.scope.getD i 0).countP
                      (fun E => decide (u ∈ E)) ≤ k * c.scope.count u) →
                  (l.flatMap fun c => (clsTab c.rel).map fun C => C.map fun i =>
                      c.scope.getD i 0).countP (fun E => decide (u ∈ E)) ≤ k * l.vars.count u := by
                intro l hl
                induction l with
                | nil => simp [CSP.vars]
                | cons c tl ih =>
                  simp only [List.flatMap_cons, List.countP_append, CSP.vars, List.count_append]
                  have hc1 := hl c List.mem_cons_self
                  have htl := ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
                  change _ + _ ≤ k * (c.scope.count u + (CSP.vars tl).count u)
                  rw [mul_add]; exact Nat.add_le_add hc1 htl
              exact hflat_ind I.formula hc_bound
            exact hstep1.trans (hstep2.trans (hstep3.trans (Nat.mul_le_mul_left k (hv.2 u))))
          · have h0 : es.countP (fun e => decide (idx ∈ e)) = 0 := by
              rw [List.countP_eq_zero]
              intro e he hm
              obtain ⟨E, hE, rfl⟩ := List.mem_map.mp (mem_dedupSets_imp he)
              obtain ⟨v, hvE, hv_eq⟩ := List.mem_map.mp (of_decide_eq_true hm)
              have := (idxOfNat_spec ((hshrunk_sub E hE).2.2.2 v hvE)).1
              omega
            rw [h0]; exact Nat.zero_le _
      -- Exact bijection between satisfying assignments of `I` and independent sets.
      rw [numCSPd_of_valid hv, numWHISd_of_valid hvalidH, modelCountOn_range_eq_fin_card]
      let toSet (σ : Fin I.numVars → Bool) : Finset ℕ :=
        (Finset.range fv.length).filter fun idx =>
          if h : idx < fv.length then
            σ ⟨fv[idx], ((hfv_mem fv[idx]).mp (List.getElem_mem h)).1⟩ = !isOR
          else False
      refine (Finset.card_bij (fun σ _ => toSet σ) ?_ ?_ ?_).symm
      · intro σ hσ
        have hsat := (heval_iff hne_rel _).mp (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.filter_subset _ _, fun e he hsub => ?_⟩
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp (mem_dedupSets_imp he)
        obtain ⟨E₀, hE₀_f, rfl⟩ := List.mem_map.mp hE
        obtain ⟨hE₀_raw, hnoG⟩ := List.mem_filter.mp hE₀_f
        obtain ⟨v, hvE₀, hσv⟩ := hsat.2.2 E₀ hE₀_raw
        have hv_notG : v ∉ pinGoodVars I := by
          intro hG
          simp only [Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hnoG
          exact hnoG v hvE₀ hG
        have hv_notB : v ∉ pinBadVars I := fun hB => by
          have hb := hsat.2.1 v hB
          rw [hσv] at hb; cases isOR <;> simp at hb
        have hvE : v ∈ dedupNat (E₀.filter fun u => !(pinBadVars I).contains u) :=
          mem_dedupNat_iff.mpr (List.mem_filter.mpr ⟨hvE₀, by simp [hv_notB]⟩)
        have hvfv : v ∈ fv := (hshrunk_sub _ hE).2.2.2 v hvE
        have hidx_spec := idxOfNat_spec hvfv
        have hmem_e : idxOfNat fv v ∈ (dedupNat (E₀.filter fun u =>
            !(pinBadVars I).contains u)).map (idxOfNat fv) := List.mem_map.mpr ⟨v, hvE, rfl⟩
        have hinS := hsub (List.mem_toFinset.mpr hmem_e)
        simp only [toSet, Finset.mem_filter, Finset.mem_range, hidx_spec.1, ↓reduceDIte] at hinS
        have hv_lt : v < I.numVars := ((hfv_mem v).mp hvfv).1
        simp only [hv_lt, ↓reduceDIte] at hσv
        have heq_s : σ ⟨fv[idxOfNat fv v]'hidx_spec.1,
            ((hfv_mem _).mp (List.getElem_mem hidx_spec.1)).1⟩ = σ ⟨v, hv_lt⟩ := by
          congr 1; exact Fin.ext hidx_spec.2
        rw [heq_s, hσv] at hinS
        cases isOR <;> simp at hinS
      · intro σ₁ h1 σ₂ h2 heq
        have hs1 := (heval_iff hne_rel _).mp (Finset.mem_filter.mp h1).2
        have hs2 := (heval_iff hne_rel _).mp (Finset.mem_filter.mp h2).2
        funext ⟨v, hvlt⟩
        by_cases hvG : v ∈ pinGoodVars I
        · have a1 := hs1.1 v hvG; have a2 := hs2.1 v hvG
          simp only [hvlt, ↓reduceDIte] at a1 a2; exact a1.trans a2.symm
        · by_cases hvB : v ∈ pinBadVars I
          · have a1 := hs1.2.1 v hvB; have a2 := hs2.2.1 v hvB
            simp only [hvlt, ↓reduceDIte] at a1 a2; exact a1.trans a2.symm
          · have hvfv : v ∈ fv := (hfv_mem v).mpr ⟨hvlt, hvG, hvB⟩
            have hidx_spec := idxOfNat_spec hvfv
            have hm := Finset.ext_iff.mp heq (idxOfNat fv v)
            simp only [toSet, Finset.mem_filter, Finset.mem_range, hidx_spec.1, true_and,
              ↓reduceDIte] at hm
            have heq1 : (⟨fv[idxOfNat fv v]'hidx_spec.1,
                ((hfv_mem _).mp (List.getElem_mem hidx_spec.1)).1⟩ : Fin I.numVars) = ⟨v, hvlt⟩ :=
              Fin.ext hidx_spec.2
            rw [heq1] at hm
            cases h1v : σ₁ ⟨v, hvlt⟩ <;> cases h2v : σ₂ ⟨v, hvlt⟩ <;> cases ho : isOR <;>
              simp [h1v, h2v, ho] at hm ⊢
      · intro S hS
        obtain ⟨hSpow, hSind⟩ := Finset.mem_filter.mp hS
        have hSsub : S ⊆ Finset.range fv.length := Finset.mem_powerset.mp hSpow
        let σ : Fin I.numVars → Bool := fun v =>
          if (pinGoodVars I).contains v.val then isOR
          else if (pinBadVars I).contains v.val then !isOR
          else if idxOfNat fv v.val ∈ S then !isOR else isOR
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (heval_iff hne_rel _).mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩
        · intro v hvG
          have hvlt : v < I.numVars := by
            obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hvG
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
            have hilt : i < c.scope.length := by rw [hv.1.1 c hc]; exact hpGoodLt c.rel i hi
            rw [getD_eq_getElem' _ _ hilt]
            exact hv.1.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hilt⟩)
          simp only [hvlt, ↓reduceDIte, σ, List.contains_iff_mem.mpr hvG, ↓reduceIte]
        · intro v hvB
          have hvlt : v < I.numVars := by
            obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hvB
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
            have hilt : i < c.scope.length := by rw [hv.1.1 c hc]; exact hpBadLt c.rel i hi
            rw [getD_eq_getElem' _ _ hilt]
            exact hv.1.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hilt⟩)
          have hnotG : v ∉ pinGoodVars I := fun hG => hdisj_pins v ⟨hG, hvB⟩
          simp [hvlt, σ, hnotG, hvB]
        · intro E₀ hE₀
          by_cases hhitG : (E₀.any fun v => (pinGoodVars I).contains v) = true
          · obtain ⟨v, hvE₀, hvG⟩ := List.any_eq_true.mp hhitG
            have hvlt : v < I.numVars := by
              obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hE₀
              obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hm
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvE₀
              have hilt : i < c.scope.length := by
                rw [hv.1.1 c hc]; exact (hclsProp c.rel C hC).2.2.2 i hi
              rw [getD_eq_getElem' _ _ hilt]
              exact hv.1.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hilt⟩)
            exact ⟨v, hvE₀, by simp only [hvlt, ↓reduceDIte, σ, hvG, ↓reduceIte]⟩
          · have hhitG_f : (E₀.any fun v => (pinGoodVars I).contains v) = false :=
              Bool.eq_false_iff.mpr hhitG
            have hE_in : dedupNat (E₀.filter fun v => !(pinBadVars I).contains v) ∈
                shrunkEdges I := List.mem_map.mpr
              ⟨E₀, List.mem_filter.mpr ⟨hE₀, by rw [hhitG_f]; rfl⟩, rfl⟩
            have hrel_in : (dedupNat (E₀.filter fun v => !(pinBadVars I).contains v)).map
                (idxOfNat fv) ∈ (shrunkEdges I).map fun E => E.map (idxOfNat fv) :=
              List.mem_map.mpr ⟨_, hE_in, rfl⟩
            obtain ⟨e', he'_mem, he'_eq⟩ := exists_toFinset_eq_of_mem_dedupSets hrel_in
            have hnot_sub : ¬ (e'.toFinset ⊆ S) := hSind.2 e' he'_mem
            rw [he'_eq] at hnot_sub
            obtain ⟨idx, hidx_mem, hidx_notS⟩ := Finset.not_subset.mp hnot_sub
            obtain ⟨v, hvE, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hidx_mem)
            have hvfv : v ∈ fv := (hshrunk_sub _ hE_in).2.2.2 v hvE
            obtain ⟨hvlt, hvnotG, hvnotB⟩ := (hfv_mem v).mp hvfv
            have hvE₀ : v ∈ E₀ := (List.mem_filter.mp (mem_dedupNat_iff.mp hvE)).1
            exact ⟨v, hvE₀, by simp [hvlt, σ, hvnotG, hvnotB, hidx_notS]⟩
        · ext idx
          by_cases hidx : idx < fv.length
          · have hufv : fv[idx] ∈ fv := List.getElem_mem hidx
            obtain ⟨hult, hunotG, hunotB⟩ := (hfv_mem fv[idx]).mp hufv
            simp only [toSet, Finset.mem_filter, Finset.mem_range, hidx, true_and, ↓reduceDIte, σ,
              List.contains_iff_mem, hunotG, hunotB, ↓reduceIte,
              idxOfNat_eq_of_getElem hfv_nd hidx]
            by_cases hmem : idx ∈ S <;> cases isOR <;> simp [hmem]
          · have hnotS : idx ∉ S := fun h => hidx (Finset.mem_range.mp (hSsub h))
            simp [toSet, hidx, hnotS]
    · -- Infeasible valid CSP instance: `numCSPd = 0 = numWHISd invalidH`.
      have hbad_t : (hasEmptyRel I || hasPinConflict I || hasEmptyClause I) = true :=
        Bool.eq_true_of_not_eq_false hsat_ok
      have hcond_f : (decide (ValidCSPd (withPinsArity arity) d I) &&
          !(hasEmptyRel I || hasPinConflict I || hasEmptyClause I)) = false := by
        simp only [decide_eq_true hv, hbad_t, Bool.not_true, Bool.and_false]
      simp only [red, hcond_f, Bool.false_eq_true, ↓reduceIte, numWHISd_of_not_valid hinvalidH,
        numCSPd_of_valid hv, modelCountOn_range_eq_fin_card]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ hsat
      have hno_empR : hasEmptyRel I = false := by
        by_contra hneR
        obtain ⟨c, hc, hemp_c⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false hneR)
        have hc_ev := List.all_eq_true.mp hsat c hc
        have hlen := hv.1.1 c hc
        let a : Fin (withPinsArity arity c.rel) → Bool := fun i =>
          if h : c.scope.getD i.val 0 < I.numVars then σ ⟨c.scope.getD i.val 0, h⟩ else false
        have hof : c.scope.map (fun v => if h : v < I.numVars then σ ⟨v, h⟩ else false) =
            List.ofFn a :=
          List.ext_getElem (by simp [hlen]) fun i hi1 _ => by
            simp only [List.getElem_map, List.getElem_ofFn, a]
            rw [getD_eq_getElem' _ _ (by simpa using hi1 : i < c.scope.length)]
        have hmem : a ∈ langRel (withPinsArity arity) (withPinsSem sem) c.rel := by
          rw [mem_langRel, ← hof]; exact hc_ev
        rw [(hisEmp c.rel).mp hemp_c] at hmem; cases hmem
      have hs := (heval_iff hno_empR _).mp hsat
      have hbad : hasPinConflict I = true ∨ hasEmptyClause I = true := by
        cases h2 : hasPinConflict I <;> cases h3 : hasEmptyClause I <;> simp_all
      rcases hbad with hconf | hempC
      · obtain ⟨v, hvG, hvB⟩ := List.any_eq_true.mp hconf
        have h1 := hs.1 v hvG
        have h2 := hs.2.1 v (List.contains_iff_mem.mp hvB)
        rw [h1] at h2; cases isOR <;> simp at h2
      · obtain ⟨E, hE, hEemp⟩ := List.any_eq_true.mp hempC
        obtain ⟨E₀, hE₀_f, rfl⟩ := List.mem_map.mp hE
        obtain ⟨hE₀_raw, _⟩ := List.mem_filter.mp hE₀_f
        obtain ⟨v, hvE₀, hσv⟩ := hs.2.2 E₀ hE₀_raw
        have hnotB : v ∉ pinBadVars I := fun hB => by
          have hb := hs.2.1 v hB
          rw [hσv] at hb; cases isOR <;> simp at hb
        have hv_in : v ∈ dedupNat (E₀.filter fun u => !(pinBadVars I).contains u) :=
          mem_dedupNat_iff.mpr (List.mem_filter.mpr ⟨hvE₀, by simp [hnotB]⟩)
        have hnil := List.isEmpty_iff.mp hEemp
        rw [hnil] at hv_in; cases hv_in
  · have hcond_f : (decide (ValidCSPd (withPinsArity arity) d I) &&
        !(hasEmptyRel I || hasPinConflict I || hasEmptyClause I)) = false := by
      simp [hv]
    simp only [red, hcond_f, Bool.false_eq_true, ↓reduceIte, numWHISd_of_not_valid hinvalidH,
      numCSPd_of_not_valid hv]

/-- **Proposition 15** (`prop:ORconj-to-HIS`, `dyer.tex:946-949`): for any `OR-conj` or `NAND-conj`
relation `R` of width `w = relWidth R` and maximum variable occurrence `k = relMaxVarOcc R`,
`#CSP_d({R} ∪ Γ_pin) ≤_AP #w-HIS_{kd}` for all `d ≥ 2`. -/
theorem prop_ORconj_to_HIS {r : ℕ} (R : BoolRel r) (hON : IsORConj R ∨ IsNANDConj R)
    {d : ℕ} (_hd : 2 ≤ d) :
    APReducible (encDeclaredCSP (encWithPins encUnit)) encHypergraph
      (numCSPd d (withPinsArity (fun _ : Unit => r)) (withPinsSem (singleSem R)))
      (numWHISd (relWidth R) (relMaxVarOcc R * d)) := by
  have hlang : ∀ u : Unit, langRel (fun _ : Unit => r) (singleSem R) u = R := by
    intro u; exact langRel_singleSem R u
  exact prop_ORconj_to_HIS_lang encUnit (fun _ : Unit => r) (singleSem R)
    (hON.imp (fun h u => by rwa [hlang u]) (fun h u => by rwa [hlang u]))
    (fun u => by rw [hlang u]) (fun u => by rw [hlang u])

end Papers.arxiv_1001_4987
