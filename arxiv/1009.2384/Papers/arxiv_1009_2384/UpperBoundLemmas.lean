module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Radon partitions in convexity
   spaces", arXiv:1009.2384 (v1), https://arxiv.org/abs/1009.2384. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1009_2384.Nerves
public import PaperLib.Combinatorics.SetFamily.MultidimensionalKruskalKatona
public import PaperLib.Combinatorics.SimpleGraph.AlonSudakov
public import PaperLib.Combinatorics.Hypergraph.DeCaen

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Combinatorial Lemmas for the `O(k^2 log^2 k)` Radon Upper Bound (`arXiv:1009.2384v1`, Section 3)

Formalizes the preparatory Lemmas 8–12 for Theorem 1 (`eckhoff.tex:404-496`) under standard Lean
axioms:

1. **Lemma 8 (Multidimensional Kruskal–Katona)**: `kk_lemma` proves the `1 ≤ r ≤ x` shadow bound
   via `Finset.multidimensional_kruskal_katona_eq`.
2. **Lemma 9 (Hypergraph Turán bound)**: `turan_bound_counterexample` refutes the literal
   `(#H.edges).choose s` misprint on `K_4 ⊔ K_3`, while `turan_bound` proves the repaired bound
   with `(Fintype.card V).choose s` via `TauCeti.UniformHypergraph.card_edges_le_deCaen`.
3. **Lemma 10 (Alon–Sudakov lemma)**: `lemma_alon_sudakov_counterexample` refutes the literal
   `t < s ≤ 2 * s - 3` statement on `K_3 ⊔ K_3`, while `lemma_alon_sudakov` gives the repaired
   `s ≤ 2 * t - 2`, `s ≤ Fintype.card V` bound.
4. **Lemma 11 (`r`-good tuples)**: defines `IsRGoodTuple` and proves `lemma_rgood` via
   conflict-graph spanning forests, leaf peeling, and pairwise-intersection fiber counting.
5. **Lemma 12 (Jamison's nerve lemma)**: `nerve_pow_radon_two` and `radonNumber_pow_two_le`
   (`r_{2^t} ≤ r₂^t`).
-/

public section

namespace Papers.arxiv_1009_2384

open Set Finset
open scoped Function

section KruskalKatona

/-- **Lemma 8 (Theorem 1 of [Buk10], `eckhoff.tex:404-414`)**: Bukh's multidimensional
Kruskal–Katona shadow bound for `1 ≤ r` and `(r : ℝ) ≤ x`. -/
theorem kk_lemma {α : Type*} [DecidableEq α] {d r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : (r : ℝ) ≤ x) {ℱ : Finset (Fin d → Finset α)}
    (hℱ : ∀ S ∈ ℱ, ∀ i : Fin d, #(S i) = r)
    (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d) :
    (Ring.choose x (r - 1)) ^ d ≤ (#(Finset.prodShadow ℱ) : ℝ) :=
  Finset.multidimensional_kruskal_katona_eq hr hx hℱ hcard

end KruskalKatona

section TuranAndAlonSudakov

/-- **Counterexample to literal Lemma 9 (`eckhoff.tex:420-424`)**: the literal misprint
`(#H.edges).choose s` fails for `H = K_4 ⊔ K_3` on `Fin 7` (`s = 2, l = 3`), where
`#H.edges = 9 < (1 / 2) * (5 / 6) * 9.choose 2 = 15`, yet `H.indepNum < 3`. -/
theorem turan_bound_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (s l : ℕ)
      (H : TauCeti.UniformHypergraph s V),
      2 ≤ s ∧ s < l ∧ l ≤ Fintype.card V ∧
      (#H.edges : ℝ) <
        (((l - 1).choose (s - 1) : ℝ))⁻¹ *
          ((Fintype.card V - l + 1 : ℝ) / (Fintype.card V - s + 1 : ℝ)) *
          ((#H.edges).choose s : ℝ) ∧
      H.indepNum < l ∧ ¬ ∃ I : Finset V, #I = l ∧ H.IsStrongIndep I := by
  let H : TauCeti.UniformHypergraph 2 (Fin 7) :=
    { edges := (Finset.univ.powersetCard 2).filter
        fun e ↦ (∀ x ∈ e, x.1 < 4) ∨ (∀ x ∈ e, 4 ≤ x.1)
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
  have hcard : #H.edges = 9 := by decide
  have hno3 : ∀ s : Finset (Fin 7), #s = 3 → ∃ e ∈ H.edges, e ⊆ s := by
    intro s hs
    let s1 := s.filter fun x : Fin 7 ↦ x.1 < 4
    let s2 := s.filter fun x : Fin 7 ↦ 4 ≤ x.1
    have hunion : s1 ∪ s2 = s := by
      ext x
      simp only [s1, s2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ if h : x.1 < 4 then
        Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, Nat.le_of_not_lt h⟩⟩
    have hsum : #s1 + #s2 = 3 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦
        absurd (Finset.mem_filter.mp h1).2 (Nat.not_lt.mpr (Finset.mem_filter.mp h2).2)),
        hunion, hs]
    rcases (by omega : 2 ≤ #s1 ∨ 2 ≤ #s2) with h2 | h2
    · obtain ⟨e, he, hecard⟩ := Finset.exists_subset_card_eq h2
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hecard⟩, Or.inl fun x hx ↦ (Finset.mem_filter.mp (he hx)).2⟩,
        he.trans (Finset.filter_subset _ _)⟩
    · obtain ⟨e, he, hecard⟩ := Finset.exists_subset_card_eq h2
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hecard⟩, Or.inr fun x hx ↦ (Finset.mem_filter.mp (he hx)).2⟩,
        he.trans (Finset.filter_subset _ _)⟩
  have hindep : H.indepNum < 3 := (H.indepNum_lt_iff (by decide : 1 ≤ 2)).mpr hno3
  refine ⟨Fin 7, inferInstance, inferInstance, 2, 3, H, by decide, by decide, by simp, ?_,
    hindep, fun ⟨I, hIc, hIi⟩ ↦ by have := H.card_le_indepNum_of_isStrongIndep hIi; omega⟩
  rw [hcard]
  have hch : Nat.choose 9 2 = 36 := by decide
  rw [hch]
  norm_num

/-- **Lemma 9 (repaired hypergraph Turán bound, `eckhoff.tex:420-424`)**: an `s`-uniform
hypergraph `H` on `n` vertices (`2 ≤ s < l ≤ n`) with fewer than `((l - 1).choose (s - 1))⁻¹ *
((n - l + 1) / (n - s + 1)) * n.choose s` edges has independence number at least `l`. -/
theorem turan_bound {V : Type*} [Fintype V] [DecidableEq V] {s l : ℕ}
    (hs : 2 ≤ s) (hsl : s < l) (hlV : l ≤ Fintype.card V)
    (H : TauCeti.UniformHypergraph s V)
    (hlt : (#H.edges : ℝ) <
      (((l - 1).choose (s - 1) : ℝ))⁻¹ *
        ((Fintype.card V - l + 1 : ℝ) / (Fintype.card V - s + 1 : ℝ)) *
        ((Fintype.card V).choose s : ℝ)) :
    l ≤ H.indepNum := by
  by_contra hlt_indep
  push Not at hlt_indep
  have hcompl_lt : H.compl.compl.indepNum < l := by simpa using hlt_indep
  have hfree : ¬ (TauCeti.UniformHypergraph.complete s (Fin l)).Embeds H.compl :=
    (H.compl.not_embeds_complete_iff_compl_indepNum_lt (by omega : 1 ≤ s)).mpr hcompl_lt
  have hdeCaen := H.compl.card_edges_le_deCaen hs hsl hlV hfree
  have hsum : (#H.edges : ℝ) + (#H.compl.edges : ℝ) = ((Fintype.card V).choose s : ℝ) := by
    exact_mod_cast H.card_edges_add_card_edges_compl
  rw [one_div] at hdeCaen
  linarith

/-- **Counterexample to literal Lemma 10 (`eckhoff.tex:425-429`)**: on `Fin 6`, `K_3 ⊔ K_3`
(`SimpleGraph.alonSudakovSharpnessGraph`) satisfies `t < s ≤ 2 * s - 3`, `s ≤ Fintype.card V`,
and every `4`-subset contains a `2`-element independent set, yet `G.indepNum = 2 < 6 - 4 + 1`. -/
theorem lemma_alon_sudakov_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (t s : ℕ),
      t < s ∧ s ≤ 2 * s - 3 ∧ s ≤ Fintype.card V ∧
      (∀ S : Finset V, #S = s → ∃ I ⊆ S, #I = t ∧ G.IsIndepSet (I : Set V)) ∧
      G.indepNum < Fintype.card V - s + 1 ∧
      ¬ ∃ I : Finset V, #I = Fintype.card V - s + 1 ∧ G.IsIndepSet (I : Set V) := by
  refine ⟨Fin 6, inferInstance, SimpleGraph.alonSudakovSharpnessGraph, 2, 4,
    by decide, by decide, by simp,
    SimpleGraph.alonSudakovSharpnessGraph_forall_card_four,
    SimpleGraph.alonSudakovSharpnessGraph_sharpness, ?_⟩
  rintro ⟨I, hIc, hIi⟩
  have hle := hIi.card_le_indepNum
  have hlt := SimpleGraph.alonSudakovSharpnessGraph_sharpness
  omega

/-- **Lemma 10 (repaired Alon–Sudakov bound, `eckhoff.tex:425-429`)**: if `t < s ≤ 2 * t - 2`
and `s ≤ Fintype.card V`, and every `s`-element subset of `V` contains a `t`-element independent
set of `G`, then `Fintype.card V - s + 1 ≤ G.indepNum`. -/
theorem lemma_alon_sudakov {V : Type*} [Fintype V] (G : SimpleGraph V) {t s : ℕ}
    (hts : t < s) (hs : s ≤ 2 * t - 2) (hsn : s ≤ Fintype.card V)
    (hsub : ∀ S : Finset V, #S = s → ∃ I ⊆ S, #I = t ∧ G.IsIndepSet (I : Set V)) :
    Fintype.card V - s + 1 ≤ G.indepNum :=
  SimpleGraph.indepNum_ge_of_forall_induce_indepNum G hts hs hsn hsub

end TuranAndAlonSudakov

section RGoodLemma

/-- A `d`-tuple of finsets `S : Fin d → Finset α` is *`r`-good* if it contains `r` pairwise
disjoint sets at distinct indices (`eckhoff.tex:432-433`). -/
def IsRGoodTuple {α : Type*} {d : ℕ} (r : ℕ) (S : Fin d → Finset α) : Prop :=
  ∃ f : Fin r → Fin d, Function.Injective f ∧ Pairwise (Disjoint on fun j ↦ S (f j))

/-- Definitional unfolding of `IsRGoodTuple`. -/
theorem isRGoodTuple_def {α : Type*} {d : ℕ} (r : ℕ) (S : Fin d → Finset α) :
    IsRGoodTuple r S =
      (∃ f : Fin r → Fin d, Function.Injective f ∧ Pairwise (Disjoint on fun j ↦ S (f j))) :=
  by rfl

/-- Characterization of `IsRGoodTuple`. -/
@[simp]
theorem isRGoodTuple_iff {α : Type*} {d : ℕ} (r : ℕ) (S : Fin d → Finset α) :
    IsRGoodTuple r S ↔
      ∃ f : Fin r → Fin d, Function.Injective f ∧ Pairwise (Disjoint on fun j ↦ S (f j)) :=
  by exact Iff.rfl

private def conflictGraph {α : Type*} {d : ℕ} (S : Fin d → Finset α) : SimpleGraph (Fin d) where
  Adj i j := i ≠ j ∧ ¬ Disjoint (S i) (S j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma conflictGraph_adj_iff {α : Type*} {d : ℕ} (S : Fin d → Finset α)
    {i j : Fin d} : (conflictGraph S).Adj i j ↔ i ≠ j ∧ ¬ Disjoint (S i) (S j) :=
  Iff.rfl

private lemma isRGoodTuple_iff_exists_isIndepSet {α : Type*} {d r : ℕ}
    (S : Fin d → Finset α) :
    IsRGoodTuple r S ↔
      ∃ I : Finset (Fin d), #I = r ∧ (conflictGraph S).IsIndepSet (I : Set (Fin d)) := by
  constructor
  · rintro ⟨f, hfinj, hdisj⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    · intro u hu v hv huv hadj
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨j₁, rfl⟩ := hu
      obtain ⟨j₂, rfl⟩ := hv
      have hj : j₁ ≠ j₂ := fun h ↦ huv (congrArg f h)
      exact (conflictGraph_adj_iff S).mp hadj |>.2 (hdisj hj)
  · rintro ⟨I, hIcard, hIind⟩
    let e := (I.equivFinOfCardEq hIcard).symm
    refine ⟨fun j ↦ (e j).1, Subtype.val_injective.comp e.injective, fun j₁ j₂ hj ↦ ?_⟩
    dsimp only [Function.onFun]
    have hne : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hj (e.injective (Subtype.ext h))
    by_contra hnot
    exact hIind (e j₁).2 (e j₂).2 hne ((conflictGraph_adj_iff S).mpr ⟨hne, hnot⟩)

private lemma exists_forest_witness_of_not_isRGoodTuple {α : Type*} {d r : ℕ}
    (hr : 1 ≤ r) (hrd : r ≤ d) {S : Fin d → Finset α} (hbad : ¬ IsRGoodTuple r S) :
    ∃ F : SimpleGraph (Fin d), F.IsAcyclic ∧
      F.edgeSet.ncard = d - r + 1 ∧ ∀ u v : Fin d, F.Adj u v → ¬ Disjoint (S u) (S v) := by
  classical
  let G := conflictGraph S
  obtain ⟨F₀, hF₀G, hF₀_acyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  let rep : F₀.ConnectedComponent → Fin d := fun c ↦ c.nonempty_supp.some
  have hrep_mem : ∀ c : F₀.ConnectedComponent, rep c ∈ c.supp := fun c ↦ c.nonempty_supp.some_mem
  have hrep_inj : Function.Injective rep := fun c₁ c₂ heq ↦ by
    have h1 := (c₁.mem_supp_iff (rep c₁)).mp (hrep_mem c₁)
    have h2 := (c₂.mem_supp_iff (rep c₂)).mp (hrep_mem c₂)
    rw [← h1, ← h2, heq]
  let I : Finset (Fin d) := Finset.univ.image rep
  have hI_card : #I = Fintype.card F₀.ConnectedComponent := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
  have hI_ind : G.IsIndepSet (I : Set (Fin d)) := by
    intro u hu v hv huv hadj
    simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨c₁, rfl⟩ := hu
    obtain ⟨c₂, rfl⟩ := hv
    have hc_ne : c₁ ≠ c₂ := fun h ↦ huv (congrArg rep h)
    have hnot_reach : ¬ F₀.Reachable (rep c₁) (rep c₂) := fun hr_uv ↦ hc_ne <| by
      have h1 := (c₁.mem_supp_iff (rep c₁)).mp (hrep_mem c₁)
      have h2 := (c₂.mem_supp_iff (rep c₂)).mp (hrep_mem c₂)
      rw [← h1, ← h2]
      exact SimpleGraph.ConnectedComponent.sound hr_uv
    rw [hreach] at hnot_reach
    exact hnot_reach hadj.reachable
  have hI_lt : #I < r := by
    by_contra hge
    push Not at hge
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hge
    have hJind : G.IsIndepSet (J : Set (Fin d)) := hI_ind.mono (Finset.coe_subset.mpr hJI)
    exact hbad ((isRGoodTuple_iff_exists_isIndepSet S).mpr ⟨J, hJcard, hJind⟩)
  have hcomp_le : Nat.card F₀.ConnectedComponent ≤ r - 1 := by
    rw [Nat.card_eq_fintype_card, ← hI_card]
    omega
  have hcard_eq := hF₀_acyc.ncard_edgeSet_add_card_connectedComponent
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_eq
  have hedge_ge : d - r + 1 ≤ F₀.edgeFinset.card := by
    rw [← Set.ncard_coe_finset F₀.edgeFinset, F₀.coe_edgeFinset]
    omega
  obtain ⟨E, hEF₀, hEcard⟩ := Finset.exists_subset_card_eq hedge_ge
  let F : SimpleGraph (Fin d) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin d)))
  have hFE : F.edgeSet = (E : Set (Sym2 (Fin d))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun hdiag ↦
      F₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hEF₀ he)) hdiag⟩⟩
  have hFF₀ : F ≤ F₀ := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hFE]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (hEF₀ he)
  refine ⟨F, hF₀_acyc.anti hFF₀, ?_, fun u v huv ↦ ?_⟩
  · rw [hFE, Set.ncard_coe_finset, hEcard]
  · exact ((conflictGraph_adj_iff S).mp (hF₀G (hFF₀ huv))).2

private lemma exists_degree_le_one_of_isAcyclic {U : Type*} [Fintype U] [Nonempty U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    ∃ u : U, H.degree u ≤ 1 := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hcomp := hH.ncard_edgeSet_add_card_connectedComponent
  have hc_pos : 0 < Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hedge_lt : #H.edgeFinset < Fintype.card U := by
    have hnc : H.edgeSet.ncard = #H.edgeFinset := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    simp only [Nat.card_eq_fintype_card] at hcomp hc_pos
    rw [hnc] at hcomp
    omega
  have hsum_lt : ∑ u : U, H.degree u < ∑ _u : U, 2 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  exact ⟨u, by omega⟩

private lemma mul_choose_sub_one {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    a * n.choose a = n * (n - 1).choose (a - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  simpa [Nat.add_sub_cancel, mul_comm] using (Nat.add_one_mul_choose_eq n' a').symm

private lemma card_powersetCard_not_disjoint_le {α : Type*} [DecidableEq α]
    {P : Finset α} (hP : P.Nonempty) {a : ℕ} (ha : 1 ≤ a)
    {B : Finset α} (hB : B ∈ P.powersetCard a) :
    (#((P.powersetCard a).filter fun A ↦ ¬ Disjoint A B) : ℝ) ≤
      ((a : ℝ) ^ 2 / (#P : ℝ)) * ((#P).choose a : ℝ) := by
  have hBP := Finset.mem_powersetCard.mp hB
  have hsub : (P.powersetCard a).filter (fun A ↦ ¬ Disjoint A B) ⊆
      B.biUnion fun x ↦ (P.powersetCard a).filter (x ∈ ·) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.not_disjoint_iff] at hA
    obtain ⟨x, hxA, hxB⟩ := hA.2
    exact Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_filter.mpr ⟨hA.1, hxA⟩⟩
  have hfiber : ∀ x ∈ B, #((P.powersetCard a).filter (x ∈ ·)) ≤ (#P - 1).choose (a - 1) := by
    intro x hxB
    have hxP : x ∈ P := hBP.1 hxB
    have himg : ((P.powersetCard a).filter (x ∈ ·)).image (·.erase x) ⊆
        (P.erase x).powersetCard (a - 1) := by
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase x hA.1.1, by
        rw [Finset.card_erase_of_mem hA.2, hA.1.2]⟩
    have hinj : Set.InjOn (·.erase x)
        (((P.powersetCard a).filter (x ∈ ·) : Finset (Finset α)) : Set (Finset α)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      have := congrArg (insert x) heq
      rwa [Finset.insert_erase hA₁.2, Finset.insert_erase hA₂.2] at this
    calc #((P.powersetCard a).filter (x ∈ ·))
        = #(((P.powersetCard a).filter (x ∈ ·)).image (·.erase x)) :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ #((P.erase x).powersetCard (a - 1)) := Finset.card_le_card himg
      _ = (#P - 1).choose (a - 1) := by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxP]
  have hcard_nat : #((P.powersetCard a).filter fun A ↦ ¬ Disjoint A B) ≤
      a * (#P - 1).choose (a - 1) := by
    calc #((P.powersetCard a).filter fun A ↦ ¬ Disjoint A B)
        ≤ #(B.biUnion fun x ↦ (P.powersetCard a).filter (x ∈ ·)) := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ B, #((P.powersetCard a).filter (x ∈ ·)) := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ B, (#P - 1).choose (a - 1) := Finset.sum_le_sum hfiber
      _ = a * (#P - 1).choose (a - 1) := by rw [Finset.sum_const, hBP.2, smul_eq_mul]
  have hPpos : (0 : ℝ) < (#P : ℝ) := by exact_mod_cast hP.card_pos
  have hnat_id : ((a * (#P).choose a : ℕ) : ℝ) =
      ((#P * (#P - 1).choose (a - 1) : ℕ) : ℝ) := by
    exact_mod_cast mul_choose_sub_one hP.card_pos ha
  have hcard_real : (#((P.powersetCard a).filter fun A ↦ ¬ Disjoint A B) : ℝ) ≤
      (a : ℝ) * ((#P - 1).choose (a - 1) : ℝ) := by
    exact_mod_cast hcard_nat
  calc (#((P.powersetCard a).filter fun A ↦ ¬ Disjoint A B) : ℝ)
      ≤ (a : ℝ) * ((#P - 1).choose (a - 1) : ℝ) := hcard_real
    _ = ((a : ℝ) ^ 2 / (#P : ℝ)) * ((#P).choose a : ℝ) := by
        push_cast at hnat_id
        field_simp [hPpos.ne']
        nlinarith

private noncomputable def forestWitnesses {α : Type*} [DecidableEq α] (P : Finset α) (a : ℕ)
    {d : ℕ} (F : SimpleGraph (Fin d)) (S : Finset (Fin d)) : Finset (Fin d → Finset α) :=
  by
    classical
    exact (Fintype.piFinset fun i : Fin d ↦
      if i ∈ S then P.powersetCard a else {∅}).filter
      fun T ↦ ∀ u ∈ S, ∀ v ∈ S, F.Adj u v → ¬ Disjoint (T u) (T v)

private lemma card_forestWitnesses_le {α : Type*} [DecidableEq α] {P : Finset α}
    (hP : P.Nonempty) {a : ℕ} (ha : 1 ≤ a) {d : ℕ} (F : SimpleGraph (Fin d))
    [Fintype ↑F.edgeSet] (hF : F.IsAcyclic) :
    ∀ (k : ℕ) (S : Finset (Fin d)), #S = k →
      (#(forestWitnesses P a F S) : ℝ) ≤
        ((a : ℝ) ^ 2 / (#P : ℝ)) ^
          #(F.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S) *
          ((#P).choose a : ℝ) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    have hE0 : (F.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ (∅ : Finset (Fin d))) = ∅ := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false,
        not_and]
      intro _ hall
      induction e using Sym2.ind with
      | _ x y => exact hall x (Sym2.mem_mk_left x y)
    rw [hE0, Finset.card_empty, pow_zero, pow_zero, mul_one]
    have hsub : forestWitnesses P a F ∅ ⊆ {fun _ : Fin d ↦ ∅} := by
      intro T hT
      simp only [forestWitnesses, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton] at hT ⊢
      funext i
      exact hT.1 i
    have hle : #(forestWitnesses P a F ∅) ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hle
  | succ k' ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty ↥(S : Set (Fin d)) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    let H := F.induce (S : Set (Fin d))
    have hH_acyc : H.IsAcyclic := hF.induce (S : Set (Fin d))
    obtain ⟨u₀, hu₀⟩ := exists_degree_le_one_of_isAcyclic H hH_acyc
    let u : Fin d := u₀.1
    have huS : u ∈ S := u₀.2
    let S' : Finset (Fin d) := S.erase u
    have hS'card : #S' = k' := by rw [Finset.card_erase_of_mem huS, hS]; omega
    let N_u : Finset (Fin d) := S'.filter (F.Adj u)
    have hNu_card_eq : #N_u = H.degree u₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ ⟨w, Finset.erase_subset _ _ (Finset.mem_filter.mp ‹_›).1⟩)
        (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun v hv ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hw).2
      · rw [SimpleGraph.mem_neighborFinset] at hv
        refine ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, v.2⟩, hv⟩, rfl⟩
        exact fun heq ↦ (H.ne_of_adj hv) (Subtype.ext heq.symm)
    have hNu_le : #N_u ≤ 1 := hNu_card_eq ▸ hu₀
    let E_S := F.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S
    let E_S' := F.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S'
    have hE_split : E_S = E_S' ∪ N_u.image (fun w ↦ s(u, w)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E_S, E_S', Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
          forall_eq, N_u, S', Finset.mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨hxy, hxS, hyS⟩
          by_cases hxu : x = u
          · subst hxu
            right
            exact ⟨y, ⟨⟨hxy.symm.ne, hyS⟩, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
          · by_cases hyu : y = u
            · subst hyu
              right
              exact ⟨x, ⟨⟨hxy.ne, hxS⟩, hxy.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
            · left
              exact ⟨hxy, ⟨hxu, hxS⟩, ⟨hyu, hyS⟩⟩
        · rintro (⟨hxy, ⟨_, hxS⟩, ⟨_, hyS⟩⟩ | ⟨w, ⟨⟨_, hwS⟩, huw⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
          · exact ⟨hxy, hxS, hyS⟩
          · exact ⟨huw, huS, hwS⟩
          · exact ⟨huw.symm, hwS, huS⟩
    have hE_disj : Disjoint E_S' (N_u.image (fun w ↦ s(u, w))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he2
      have := (Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left u w)
      exact (Finset.mem_erase.mp this).1 rfl
    have hmk_inj : Set.InjOn (fun w ↦ s(u, w)) (N_u : Set (Fin d)) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁).1).1
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h h1
    have hES_card : #E_S = #E_S' + #N_u := by
      rw [hE_split, Finset.card_union_of_disjoint hE_disj,
        Finset.card_image_of_injOn hmk_inj]
    have hT_update_mem : ∀ T ∈ forestWitnesses P a F S,
        Function.update T u ∅ ∈ forestWitnesses P a F S' ∧ T u ∈ P.powersetCard a := by
      intro T hT
      simp only [forestWitnesses, Finset.mem_filter, Fintype.mem_piFinset] at hT ⊢
      refine ⟨⟨fun i ↦ ?_, fun x hx y hy hxy ↦ ?_⟩, ?_⟩
      · by_cases hi : i = u
        · subst hi
          have hnot : u ∉ S' := Finset.notMem_erase u S
          simp [hnot]
        · simp only [Function.update_of_ne hi, S', Finset.mem_erase, hi, ne_eq, not_false_eq_true,
            true_and]
          exact hT.1 i
      · have hx' := Finset.mem_erase.mp hx
        have hy' := Finset.mem_erase.mp hy
        rw [Function.update_of_ne hx'.1, Function.update_of_ne hy'.1]
        exact hT.2 x hx'.2 y hy'.2 hxy
      · simpa [huS] using hT.1 u
    have hT_inj : Set.InjOn (fun T : Fin d → Finset α ↦ (Function.update T u ∅, T u))
        (forestWitnesses P a F S : Set (Fin d → Finset α)) := by
      intro T₁ _ T₂ _ heq
      have hup := congrArg Prod.fst heq
      have huval := congrArg Prod.snd heq
      funext i
      by_cases hi : i = u
      · subst hi; exact huval
      · have h1 := congrFun hup i
        simpa only [Function.update_of_ne hi] using h1
    have hIH := ih S' hS'card
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hNu_le with hN0 | hN1
    · have hES_eq : #E_S = #E_S' := by rw [hES_card, hN0, add_zero]
      have himg : (forestWitnesses P a F S).image
          (fun T ↦ (Function.update T u ∅, T u)) ⊆
          forestWitnesses P a F S' ×ˢ P.powersetCard a := by
        intro p hp
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_product]
        exact hT_update_mem T hT
      have hcard_le : #(forestWitnesses P a F S) ≤
          #(forestWitnesses P a F S') * (#P).choose a := by
        calc #(forestWitnesses P a F S)
            = #((forestWitnesses P a F S).image
                (fun T ↦ (Function.update T u ∅, T u))) :=
              (Finset.card_image_of_injOn hT_inj).symm
          _ ≤ #(forestWitnesses P a F S' ×ˢ P.powersetCard a) := Finset.card_le_card himg
          _ = #(forestWitnesses P a F S') * (#P).choose a := by
              rw [Finset.card_product, Finset.card_powersetCard]
      have hcard_le_r : (#(forestWitnesses P a F S) : ℝ) ≤
          (#(forestWitnesses P a F S') : ℝ) * ((#P).choose a : ℝ) := by
        exact_mod_cast hcard_le
      calc (#(forestWitnesses P a F S) : ℝ)
          ≤ (#(forestWitnesses P a F S') : ℝ) * ((#P).choose a : ℝ) := hcard_le_r
        _ ≤ (((a : ℝ) ^ 2 / (#P : ℝ)) ^ #E_S' * ((#P).choose a : ℝ) ^ k') *
              ((#P).choose a : ℝ) := mul_le_mul_of_nonneg_right hIH (Nat.cast_nonneg _)
        _ = ((a : ℝ) ^ 2 / (#P : ℝ)) ^ #E_S * ((#P).choose a : ℝ) ^ (k' + 1) := by
            rw [hES_eq, pow_succ]; ring
    · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hN1
      have hwNu : w ∈ N_u := hw_eq ▸ Finset.mem_singleton_self w
      have hwS' : w ∈ S' := (Finset.mem_filter.mp hwNu).1
      have hwS : w ∈ S := Finset.erase_subset _ _ hwS'
      have huw : F.Adj u w := (Finset.mem_filter.mp hwNu).2
      have hwu_ne : w ≠ u := (Finset.mem_erase.mp hwS').1
      have hES_eq : #E_S = #E_S' + 1 := by rw [hES_card, hN1]
      let fibers : Finset ((Fin d → Finset α) × Finset α) :=
        (forestWitnesses P a F S').biUnion fun T' ↦
          ((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)).map
            ⟨fun A ↦ (T', A), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
      have himg : (forestWitnesses P a F S).image
          (fun T ↦ (Function.update T u ∅, T u)) ⊆ fibers := by
        intro p hp
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hp
        have hup := hT_update_mem T hT
        refine Finset.mem_biUnion.mpr ⟨Function.update T u ∅, hup.1, Finset.mem_map.mpr ?_⟩
        refine ⟨T u, Finset.mem_filter.mpr ⟨hup.2, ?_⟩, rfl⟩
        rw [Function.update_of_ne hwu_ne]
        exact ((Finset.mem_filter.mp hT).2 u huS w hwS huw)
      have hcard_le_fibers : (#(forestWitnesses P a F S) : ℝ) ≤
          ∑ T' ∈ forestWitnesses P a F S',
            (#((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)) : ℝ) := by
        have h1 : #(forestWitnesses P a F S) ≤
            ∑ T' ∈ forestWitnesses P a F S',
              #((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)) := by
          calc #(forestWitnesses P a F S)
              = #((forestWitnesses P a F S).image
                  (fun T ↦ (Function.update T u ∅, T u))) :=
                (Finset.card_image_of_injOn hT_inj).symm
            _ ≤ #fibers := Finset.card_le_card himg
            _ ≤ ∑ T' ∈ forestWitnesses P a F S',
                  #(((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)).map
                    ⟨fun A ↦ (T', A), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) :=
                Finset.card_biUnion_le
            _ = ∑ T' ∈ forestWitnesses P a F S',
                  #((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)) := by
                simp only [Finset.card_map]
        exact_mod_cast h1
      have hterm_le : ∀ T' ∈ forestWitnesses P a F S',
          (#((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)) : ℝ) ≤
            ((a : ℝ) ^ 2 / (#P : ℝ)) * ((#P).choose a : ℝ) := fun T' hT' ↦ by
        have hTw : T' w ∈ P.powersetCard a := by
          have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT').1) w
          simpa [hwS'] using this
        exact card_powersetCard_not_disjoint_le hP ha hTw
      calc (#(forestWitnesses P a F S) : ℝ)
          ≤ ∑ T' ∈ forestWitnesses P a F S',
              (#((P.powersetCard a).filter fun A ↦ ¬ Disjoint A (T' w)) : ℝ) :=
            hcard_le_fibers
        _ ≤ ∑ _T' ∈ forestWitnesses P a F S',
              ((a : ℝ) ^ 2 / (#P : ℝ)) * ((#P).choose a : ℝ) := Finset.sum_le_sum hterm_le
        _ = (#(forestWitnesses P a F S') : ℝ) *
              (((a : ℝ) ^ 2 / (#P : ℝ)) * ((#P).choose a : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((a : ℝ) ^ 2 / (#P : ℝ)) ^ #E_S' * ((#P).choose a : ℝ) ^ k') *
              (((a : ℝ) ^ 2 / (#P : ℝ)) * ((#P).choose a : ℝ)) :=
            mul_le_mul_of_nonneg_right hIH (by positivity)
        _ = ((a : ℝ) ^ 2 / (#P : ℝ)) ^ #E_S * ((#P).choose a : ℝ) ^ (k' + 1) := by
            rw [hES_eq, pow_succ, pow_succ]; ring

private noncomputable def acyclicForestsOfCard {d : ℕ} (m : ℕ) :
    Finset (SimpleGraph (Fin d)) :=
  by
    classical
    exact Finset.univ.filter fun F : SimpleGraph (Fin d) ↦ F.IsAcyclic ∧ F.edgeSet.ncard = m

private lemma card_acyclicForestsOfCard_le (d m : ℕ) :
    #(acyclicForestsOfCard (d := d) m) ≤ 2 ^ (d * d) := by
  classical
  let allPairs : Finset (Sym2 (Fin d)) :=
    Finset.univ.offDiag.image (fun p : Fin d × Fin d ↦ s(p.1, p.2))
  have himg : (acyclicForestsOfCard (d := d) m).image
      (fun F : SimpleGraph (Fin d) ↦ F.edgeFinset) ⊆ allPairs.powerset := by
    intro E hE
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hE
    rw [Finset.mem_powerset]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, he.ne⟩, rfl⟩
  have hinj : Set.InjOn (fun F : SimpleGraph (Fin d) ↦ F.edgeFinset)
      (acyclicForestsOfCard (d := d) m : Set (SimpleGraph (Fin d))) := by
    intro F₁ _ F₂ _ h
    exact SimpleGraph.edgeFinset_inj.mp h
  have hall_le : #allPairs ≤ d * d := by
    calc #allPairs
        ≤ #(Finset.univ.offDiag : Finset (Fin d × Fin d)) := Finset.card_image_le
      _ ≤ #(Finset.univ : Finset (Fin d × Fin d)) := Finset.card_le_card (Finset.subset_univ _)
      _ = d * d := by simp [Fintype.card_prod]
  calc #(acyclicForestsOfCard (d := d) m)
      = #((acyclicForestsOfCard (d := d) m).image
          (fun F : SimpleGraph (Fin d) ↦ F.edgeFinset)) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(allPairs.powerset) := Finset.card_le_card himg
    _ = 2 ^ #allPairs := Finset.card_powerset allPairs
    _ ≤ 2 ^ (d * d) := Nat.pow_le_pow_right (by decide) hall_le

/-- **Lemma 11 (`eckhoff.tex:434-441`)**: for finite nonempty `P` and `1 ≤ r ≤ d`, the number of
`r`-bad tuples in `(P.powersetCard a)^d` is at most
`2^(d^2) * (a^2 / #P)^(d - r + 1) * ((#P).choose a)^d`. -/
theorem lemma_rgood {α : Type*} {P : Finset α} (hP : P.Nonempty)
    {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (a : ℕ)
    [DecidablePred (IsRGoodTuple (α := α) (d := d) r)] :
    (#((Fintype.piFinset fun _ : Fin d ↦ P.powersetCard a).filter
      fun S ↦ ¬ IsRGoodTuple r S) : ℝ) ≤
      (2 ^ (d * d) : ℝ) * ((a : ℝ) ^ 2 / (#P : ℝ)) ^ (d - r + 1) *
        ((#P).choose a : ℝ) ^ d := by
  let bad := (Fintype.piFinset fun _ : Fin d ↦ P.powersetCard a).filter
    fun S ↦ ¬ IsRGoodTuple r S
  change (#bad : ℝ) ≤ _
  classical
  by_cases ha : a = 0
  · subst ha
    have hbad_empty : bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have hgood : IsRGoodTuple r S := by
        refine ⟨Fin.castLE hrd, Fin.castLE_injective hrd, fun i j _ ↦ ?_⟩
        dsimp only [Function.onFun]
        have hi := Finset.mem_powersetCard.mp
          ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hS).1) (Fin.castLE hrd i))
        have h0 : S (Fin.castLE hrd i) = ∅ := Finset.card_eq_zero.mp hi.2
        rw [h0]
        exact Finset.disjoint_empty_left _
      exact (Finset.mem_filter.mp hS).2 hgood
    rw [hbad_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    let forests := acyclicForestsOfCard (d := d) (d - r + 1)
    have hsub : bad ⊆ forests.biUnion fun F ↦ forestWitnesses P a F Finset.univ := by
      intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨F, hFa, hFcard, hFadj⟩ := exists_forest_witness_of_not_isRGoodTuple hr hrd hS.2
      refine Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFa, hFcard⟩, ?_⟩
      simp only [forestWitnesses, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ,
        ↓reduceIte]
      exact ⟨Fintype.mem_piFinset.mp hS.1, fun u _ v _ huv ↦ hFadj u v huv⟩
    have hcard_nat : #bad ≤ ∑ F ∈ forests, #(forestWitnesses P a F Finset.univ) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_real : (#bad : ℝ) ≤
        ∑ F ∈ forests, (#(forestWitnesses P a F Finset.univ) : ℝ) := by
      exact_mod_cast hcard_nat
    have hterm : ∀ F ∈ forests,
        (#(forestWitnesses P a F Finset.univ) : ℝ) ≤
          ((a : ℝ) ^ 2 / (#P : ℝ)) ^ (d - r + 1) * ((#P).choose a : ℝ) ^ d := by
      intro F hF
      have hFmem := (Finset.mem_filter.mp hF).2
      have hbound := card_forestWitnesses_le hP ha1 F hFmem.1 d Finset.univ (Finset.card_fin d)
      have hE_eq : #(F.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ (Finset.univ : Finset (Fin d))) =
          d - r + 1 := by
        have hfeq : (F.edgeFinset.filter fun e ↦
            ∀ x ∈ e, x ∈ (Finset.univ : Finset (Fin d))) = F.edgeFinset := by
          ext e; simp
        rw [hfeq, ← Set.ncard_coe_finset F.edgeFinset, F.coe_edgeFinset, hFmem.2]
      rwa [hE_eq] at hbound
    have hforests_le : (#forests : ℝ) ≤ (2 ^ (d * d) : ℝ) := by
      exact_mod_cast card_acyclicForestsOfCard_le d (d - r + 1)
    calc (#bad : ℝ)
        ≤ ∑ F ∈ forests, (#(forestWitnesses P a F Finset.univ) : ℝ) := hcard_real
      _ ≤ ∑ _F ∈ forests,
            ((a : ℝ) ^ 2 / (#P : ℝ)) ^ (d - r + 1) * ((#P).choose a : ℝ) ^ d :=
          Finset.sum_le_sum hterm
      _ = (#forests : ℝ) *
            (((a : ℝ) ^ 2 / (#P : ℝ)) ^ (d - r + 1) * ((#P).choose a : ℝ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ (d * d) : ℝ) *
            (((a : ℝ) ^ 2 / (#P : ℝ)) ^ (d - r + 1) * ((#P).choose a : ℝ) ^ d) := by
          gcongr
      _ = (2 ^ (d * d) : ℝ) * ((a : ℝ) ^ 2 / (#P : ℝ)) ^ (d - r + 1) *
            ((#P).choose a : ℝ) ^ d := by ring

end RGoodLemma

section JamisonNerve

private lemma finset_partition_mul {α : Type*} :
    ∀ (n q : ℕ) (P : Finset α), #P = n * q →
      ∃ B : Fin n → Finset α, Pairwise (Disjoint on B) ∧ (∀ i, #(B i) = q) ∧ (∀ i, B i ⊆ P)
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, q, P, hP => by
    classical
    have hqP : q ≤ #P := by rw [hP, Nat.succ_mul]; exact Nat.le_add_left q (n * q)
    obtain ⟨B₀, hB₀P, hB₀card⟩ := Finset.exists_subset_card_eq hqP
    have hrest : #(P \ B₀) = n * q := by
      rw [Finset.card_sdiff_of_subset hB₀P, hP, hB₀card, Nat.succ_mul, Nat.add_sub_cancel]
    obtain ⟨B', hB'disj, hB'card, hB'sub⟩ := finset_partition_mul n q (P \ B₀) hrest
    refine ⟨Fin.cons B₀ B', ?_, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' =>
          exact Finset.disjoint_left.mpr fun x hx0 hxj ↦
            (Finset.mem_sdiff.mp (hB'sub j' hxj)).2 hx0
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          exact Finset.disjoint_right.mpr fun x hx0 hxi ↦
            (Finset.mem_sdiff.mp (hB'sub i' hxi)).2 hx0
        | succ j' => exact hB'disj fun h ↦ hij (congrArg Fin.succ h)
    · intro i
      cases i using Fin.cases with
      | zero => exact hB₀card
      | succ i' => exact hB'card i'
    · intro i
      cases i using Fin.cases with
      | zero => exact hB₀P
      | succ i' => exact (hB'sub i').trans Finset.sdiff_subset

/-- **Lemma 12 (Jamison's nerve lemma, `eckhoff.tex:473-496`)**: if `C.radonNumber 2 ≤ r₂` and
`#P = r₂ ^ t`, then `nerve C P` contains a family of `2 ^ t` pairwise disjoint nonempty subsets of
`P`. -/
theorem nerve_pow_radon_two {X : Type*} (C : Convex.ClosureSpace X) {r₂ : ℕ}
    (hr₂ : C.radonNumber 2 ≤ (r₂ : ℕ∞)) :
    ∀ (t : ℕ) (P : Finset X), #P = r₂ ^ t →
      ∃ parts : Fin (2 ^ t) → Finset X,
        Pairwise (Disjoint on parts) ∧ (∀ j, (parts j).Nonempty) ∧
          (∀ j, parts j ⊆ P) ∧
          Set.range (fun j ↦ (parts j : Set X)) ∈ nerve C (P : Set X) := by
  classical
  intro t
  induction t with
  | zero =>
    intro P hP
    rw [pow_zero] at hP ⊢
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hP
    refine ⟨fun _ ↦ {p}, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun _ ↦ ⟨p, Finset.mem_singleton_self p⟩, fun _ ↦ hp ▸ Finset.Subset.refl _, ?_⟩
    have hpt : Set.range (fun _ : Fin 1 ↦ (({p} : Finset X) : Set X)) ⊆
        pointFamilyOn (P : Set X) p := by
      rintro _ ⟨_, rfl⟩
      rw [mem_pointFamilyOn_iff, Finset.coe_singleton]
      exact ⟨Set.singleton_subset_iff.mpr (by rw [hp]; simp), Set.mem_singleton p⟩
    exact isNerveDownset_iff.mp (nerve_isNerveDownset C (P : Set X))
      (isNervePointOn_iff.mp (nerve_isNervePointOn C (P : Set X)) p (by rw [hp]; simp))
      hpt
  | succ m ih =>
    intro P hP
    rw [pow_succ'] at hP
    obtain ⟨B, hBdisj, hBcard, hBsub⟩ := finset_partition_mul r₂ (r₂ ^ m) P hP
    have hsub_parts : ∀ i : Fin r₂,
        ∃ R : Fin (2 ^ m) → Finset X,
          Pairwise (Disjoint on R) ∧ (∀ j, (R j).Nonempty) ∧
            (∀ j, R j ⊆ B i) ∧
            Set.range (fun j ↦ (R j : Set X)) ∈ nerve C (B i : Set X) :=
      fun i ↦ ih (B i) (hBcard i)
    choose R hRdisj hRne hRsub hRnerve using hsub_parts
    let F : Fin r₂ → Set (Set X) :=
      fun i ↦ hatFamilyOn (P : Set X) (Set.range fun j ↦ (R i j : Set X))
    have hF_nerve : ∀ i : Fin r₂, F i ∈ nerve C (P : Set X) := fun i ↦
      isNerveUpwardClosedOn_iff.mp (nerve_isNerveUpwardClosedOn C (P : Set X))
        (nerve_mono C (Finset.coe_subset.mpr (hBsub i)) (hRnerve i))
    have hF_inj : Function.Injective F := fun i₁ i₂ heq ↦ by
      by_contra hne
      let j₀ : Fin (2 ^ m) := ⟨0, Nat.one_le_two_pow⟩
      have hmem : (R i₁ j₀ : Set X) ∈ F i₁ :=
        (mem_hatFamilyOn_iff _ _ _).mpr
          ⟨Finset.coe_subset.mpr ((hRsub i₁ j₀).trans (hBsub i₁)),
            (R i₁ j₀ : Set X), Set.mem_range_self j₀, Set.Subset.rfl⟩
      rw [heq] at hmem
      obtain ⟨_, _, ⟨j, rfl⟩, hsub⟩ :=
        (mem_hatFamilyOn_iff (P : Set X) (Set.range fun j ↦ (R i₂ j : Set X))
          (R i₁ j₀ : Set X)).mp hmem
      obtain ⟨x, hx⟩ := hRne i₂ j
      have hx1 : x ∈ B i₁ := hRsub i₁ j₀ (Finset.mem_coe.mp (hsub (Finset.mem_coe.mpr hx)))
      have hx2 : x ∈ B i₂ := hRsub i₂ j hx
      exact Finset.disjoint_left.mp (hBdisj hne) hx1 hx2
    let 𝔉 : Finset (Set (Set X)) := Finset.univ.image F
    have h𝔉_card : #𝔉 = r₂ := by
      rw [Finset.card_image_of_injective _ hF_inj, Finset.card_fin]
    have h𝔉_sub : (𝔉 : Set (Set (Set X))) ⊆ nerve C (P : Set X) := by
      rintro _ hmem
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      exact hF_nerve i
    obtain ⟨fparts, hfdisj, hfunion, hfne, hfnerve⟩ :=
      isNerveInterUnion_iff.mp (nerve_isNerveInterUnion_two C (P : Set X) hr₂) 𝔉 h𝔉_card h𝔉_sub
    let I0 : Finset (Fin r₂) := Finset.univ.filter fun i ↦ F i ∈ fparts 0
    let I1 : Finset (Fin r₂) := Finset.univ.filter fun i ↦ F i ∈ fparts 1
    have hI0_ne : I0.Nonempty := by
      obtain ⟨G, hG⟩ := hfne 0
      have hG𝔉 : G ∈ (𝔉 : Set (Set (Set X))) := hfunion ▸ Set.mem_iUnion.mpr ⟨0, hG⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG𝔉)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hG⟩⟩
    have hI1_ne : I1.Nonempty := by
      obtain ⟨G, hG⟩ := hfne 1
      have hG𝔉 : G ∈ (𝔉 : Set (Set (Set X))) := hfunion ▸ Set.mem_iUnion.mpr ⟨1, hG⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG𝔉)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hG⟩⟩
    have hI_disj : Disjoint I0 I1 := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
      Set.disjoint_left.mp (hfdisj (by decide : (0 : Fin 2) ≠ 1))
        (Finset.mem_filter.mp hi0).2 (Finset.mem_filter.mp hi1).2
    let S0 : Fin (2 ^ m) → Finset X := fun j ↦ I0.biUnion fun i ↦ R i j
    let S1 : Fin (2 ^ m) → Finset X := fun j ↦ I1.biUnion fun i ↦ R i j
    let parts : Fin (2 ^ (m + 1)) → Finset X := fun k ↦
      if hk : k.1 < 2 ^ m then S0 ⟨k.1, hk⟩ else S1 ⟨k.1 - 2 ^ m, by
        have hk2 : k.1 < 2 * 2 ^ m := Nat.lt_of_lt_of_eq k.2 (pow_succ' 2 m)
        omega⟩
    have hS0_sub : ∀ j, S0 j ⊆ P := fun j ↦
      Finset.biUnion_subset.mpr fun i _ ↦ (hRsub i j).trans (hBsub i)
    have hS1_sub : ∀ j, S1 j ⊆ P := fun j ↦
      Finset.biUnion_subset.mpr fun i _ ↦ (hRsub i j).trans (hBsub i)
    have hS0_ne : ∀ j, (S0 j).Nonempty := fun j ↦
      let ⟨i, hi⟩ := hI0_ne; let ⟨x, hx⟩ := hRne i j; ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
    have hS1_ne : ∀ j, (S1 j).Nonempty := fun j ↦
      let ⟨i, hi⟩ := hI1_ne; let ⟨x, hx⟩ := hRne i j; ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
    have hS0_disj : Pairwise (Disjoint on S0) := fun j₁ j₂ hj ↦
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨i₁, _, hxi1⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨i₂, _, hxi2⟩ := Finset.mem_biUnion.mp hx2
        have hi : i₁ = i₂ := by_contra fun hne ↦
          Finset.disjoint_left.mp (hBdisj hne) (hRsub i₁ j₁ hxi1) (hRsub i₂ j₂ hxi2)
        subst hi
        exact Finset.disjoint_left.mp (hRdisj i₁ hj) hxi1 hxi2
    have hS1_disj : Pairwise (Disjoint on S1) := fun j₁ j₂ hj ↦
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨i₁, _, hxi1⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨i₂, _, hxi2⟩ := Finset.mem_biUnion.mp hx2
        have hi : i₁ = i₂ := by_contra fun hne ↦
          Finset.disjoint_left.mp (hBdisj hne) (hRsub i₁ j₁ hxi1) (hRsub i₂ j₂ hxi2)
        subst hi
        exact Finset.disjoint_left.mp (hRdisj i₁ hj) hxi1 hxi2
    have hS01_disj : ∀ j₁ j₂, Disjoint (S0 j₁) (S1 j₂) := fun j₁ j₂ ↦
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨i₁, hi1, hxi1⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨i₂, hi2, hxi2⟩ := Finset.mem_biUnion.mp hx2
        have hne : i₁ ≠ i₂ := fun h ↦ Finset.disjoint_left.mp hI_disj hi1 (h ▸ hi2)
        exact Finset.disjoint_left.mp (hBdisj hne) (hRsub i₁ j₁ hxi1) (hRsub i₂ j₂ hxi2)
    refine ⟨parts, fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · dsimp only [Function.onFun, parts]
      split_ifs with h1 h2
      · exact hS0_disj (Fin.ne_of_val_ne fun h ↦ hk (Fin.ext h))
      · exact hS01_disj _ _
      · exact (hS01_disj _ _).symm
      · refine hS1_disj (Fin.ne_of_val_ne fun h ↦ hk (Fin.ext ?_))
        dsimp only at h
        omega
    · dsimp only [parts]; split_ifs with hk
      · exact hS0_ne _
      · exact hS1_ne _
    · dsimp only [parts]; split_ifs with hk
      · exact hS0_sub _
      · exact hS1_sub _
    · refine isNerveDownset_iff.mp (nerve_isNerveDownset C (P : Set X)) hfnerve ?_
      rintro _ ⟨k, rfl⟩
      dsimp only [parts]
      split_ifs with hk
      · refine Set.mem_iUnion.mpr ⟨0, fun G hG ↦ ?_⟩
        have hG𝔉 : G ∈ (𝔉 : Set (Set (Set X))) := hfunion ▸ Set.mem_iUnion.mpr ⟨0, hG⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG𝔉)
        have hi0 : i ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hG⟩
        exact (mem_hatFamilyOn_iff _ _ _).mpr ⟨Finset.coe_subset.mpr (hS0_sub _),
          (R i ⟨k.1, hk⟩ : Set X), ⟨⟨k.1, hk⟩, rfl⟩,
          Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem (fun i ↦ R i ⟨k.1, hk⟩) hi0)⟩
      · refine Set.mem_iUnion.mpr ⟨1, fun G hG ↦ ?_⟩
        have hG𝔉 : G ∈ (𝔉 : Set (Set (Set X))) := hfunion ▸ Set.mem_iUnion.mpr ⟨1, hG⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG𝔉)
        have hi1 : i ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hG⟩
        have hk2 : k.1 < 2 * 2 ^ m := Nat.lt_of_lt_of_eq k.2 (pow_succ' 2 m)
        exact (mem_hatFamilyOn_iff _ _ _).mpr ⟨Finset.coe_subset.mpr (hS1_sub _),
          (R i ⟨k.1 - 2 ^ m, by omega⟩ : Set X),
          ⟨⟨k.1 - 2 ^ m, by omega⟩, rfl⟩,
          Finset.coe_subset.mpr
            (Finset.subset_biUnion_of_mem (fun i ↦ R i ⟨k.1 - 2 ^ m, by omega⟩) hi1)⟩

/-- **Jamison's inequality**: `C.radonNumber (2 ^ t) ≤ (r₂ ^ t : ℕ)` whenever
`C.radonNumber 2 ≤ r₂`. -/
theorem radonNumber_pow_two_le {X : Type*} (C : Convex.ClosureSpace X) {r₂ : ℕ}
    (hr₂ : C.radonNumber 2 ≤ (r₂ : ℕ∞)) (t : ℕ) :
    C.radonNumber (2 ^ t) ≤ (r₂ ^ t : ℕ) := by
  rw [C.radonNumber_le_iff_finset_eq Nat.one_le_two_pow]
  intro P hP
  obtain ⟨parts, hdisj, hne, _, hnerve⟩ := nerve_pow_radon_two C hr₂ t P hP
  refine (nerve_hasRadonPartition_iff_exists_disjoint C Nat.one_le_two_pow (P : Set X)).mpr
    ⟨fun j ↦ (parts j : Set X), fun i j hij ↦ ?_, fun j ↦ Finset.coe_nonempty.mpr (hne j),
      hnerve⟩
  simpa [Function.onFun, Finset.disjoint_coe] using hdisj hij

end JamisonNerve

end Papers.arxiv_1009_2384
