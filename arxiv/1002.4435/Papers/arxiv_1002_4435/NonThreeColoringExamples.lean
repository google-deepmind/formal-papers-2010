module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1002_4435.NonThreeColoringComplexity

import Mathlib.Tactic.FinCases

/-!
# Odd Wheels and the Grötzsch Graph: Degree-1 Certificates (Section 2)

Formalizes the Section 2 applications of `thm_non3color` (`ejc.tex:312–365`, `oddwheel.eps.png`,
`groetzsch.eps.png`) from J. A. De Loera, C. Hillar, P. N. Malkin, and M. Omar, *"Recognizing Graph
Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`):

1. **Odd wheels (`oddWheelGraph`, `ejc.tex:312–339`, `oddwheel.eps.png`)**:
   construction of the wheel graph `W_{m+1}` on `Fin (m + 1)` with hub `0` and rim `i.succ`, its
   cycle-cover parity certificate on `{partialThreeArcs i.succ 0 (nextRim i).succ | i : Fin m}`
   for odd `m ≥ 3`, degree-1 Nullstellensatz certificate and non-3-colorability, and inheritance to
   any finite graph containing an odd wheel (`SimpleGraph.Copy` / `SimpleGraph.IsContained`).
2. **Grötzsch graph, source erratum, and repair (`groetzschGraph`, `ejc.tex:341–365`,
   `groetzsch.eps.png`)**:
   formalization of the 11-vertex triangle-free Grötzsch graph (`groetzschGraph_triangleFree`),
   verification that the 9 chordless 4-cycles printed in `ejc.tex:348–350`
   (`groetzschPaperNineCycles`) are valid oriented chordless 4-cycles that fail Condition 1 at
   `{0, 1}` (1-based `{1, 2}`), and repair to the 10-cycle cover `groetzschRepairTenCycles`
   inserting `(4, 0, 1, 5)` (1-based `(5, 1, 2, 6)`, matching the arrowheads in
   `groetzsch.eps.png`), yielding `HasCycleCoverParityCond groetzschGraph`,
   `HasDegOneNullstellensatzCert groetzschGraph`, and `¬ groetzschGraph.Colorable 3`.
3. **Negative non-vacuity witness (`not_hasDegOneCert_completeGraph_fin3`)**:
   explicit proof from 3-colorability of `K_3` (`⊤ : SimpleGraph (Fin 3)`) that
   `¬ HasDegOneNullstellensatzCert (⊤ : SimpleGraph (Fin 3))` and
   `¬ HasCycleCoverParityCond (⊤ : SimpleGraph (Fin 3))`.

All declarations live in `namespace Papers.arxiv_1002_4435` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Source paper (`arXiv:1002.4435v3`, Section 2, lines 312–365): Odd wheel corollary and Grötzsch
  graph example (`oddwheel.eps`, `groetzsch.eps`).
-/

public section

namespace Papers.arxiv_1002_4435

/-! ### 1. Odd Wheels (`ejc.tex:312–339`, `oddwheel.eps.png`) -/

section OddWheels

/-- The wheel graph on `Fin (m + 1)` with hub `0` adjacent to every rim vertex `i.succ`
(`i : Fin m`), and rim vertices `i.succ` and `j.succ` adjacent iff `i ≠ j` and either
`j.1 = (i.1 + 1) % m` or `i.1 = (j.1 + 1) % m`. -/
def oddWheelGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      ∃ i j : Fin m, u = i.succ ∧ v = j.succ ∧ i ≠ j ∧
        (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨i, j, rfl, rfl, hij, hstep⟩
    · exact .inr (.inl ⟨rfl, hv⟩)
    · exact .inl ⟨rfl, hu⟩
    · exact .inr (.inr ⟨j, i, rfl, rfl, hij.symm, hstep.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨i, j, rfl, heq, hij, _⟩
    · exact hu rfl
    · exact hu rfl
    · exact hij (Fin.succ_inj.mp heq)⟩

/-- Definitional unfolding of adjacency in `oddWheelGraph`. -/
lemma oddWheelGraph_def (m : ℕ) (u v : Fin (m + 1)) :
    (oddWheelGraph m).Adj u v =
      ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
        ∃ i j : Fin m, u = i.succ ∧ v = j.succ ∧ i ≠ j ∧
          (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m)) := by
  delta oddWheelGraph; rfl

/-- Adjacency characterization for `oddWheelGraph`. -/
@[simp]
theorem oddWheelGraph_adj (m : ℕ) (u v : Fin (m + 1)) :
    (oddWheelGraph m).Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
        ∃ i j : Fin m, u = i.succ ∧ v = j.succ ∧ i ≠ j ∧
          (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m) := by
  rw [oddWheelGraph_def]

private lemma fin_next_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ i := by
  intro h
  have hv : (i.1 + 1) % m = i.1 := congrArg Fin.val h
  rcases Nat.lt_or_ge (i.1 + 1) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have him : i.1 + 1 = m := by omega
    rw [him, Nat.mod_self] at hv; omega

private lemma fin_next_eq_iff {m : ℕ} (hm : 2 ≤ m) (i k : Fin m) :
    (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k ↔
      i = ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  simp only [Fin.ext_iff]
  rcases Nat.lt_or_ge (i.1 + 1) m with hi | hi <;>
    rcases Nat.eq_zero_or_pos k.1 with hk | hk
  · rw [Nat.mod_eq_of_lt hi, hk, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt hi,
      show k.1 + m - 1 = (k.1 - 1) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have him : i.1 + 1 = m := by omega
    rw [him, Nat.mod_self, hk, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have him : i.1 + 1 = m := by omega
    rw [him, Nat.mod_self,
      show k.1 + m - 1 = (k.1 - 1) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Every odd wheel with `3 ≤ m` rim vertices and `Odd m` satisfies the cycle-cover parity
condition via the oriented partial 3-cycles covering the hub and rim edges. -/
theorem hasCycleCoverParityCond_oddWheelGraph {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    HasCycleCoverParityCond (oddWheelGraph m) := by
  classical
  rw [hasCycleCoverParityCond_iff]
  let next : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prev : Fin m → Fin m := fun k ↦ ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  let cyc : Fin m → Finset (Fin (m + 1) × Fin (m + 1)) :=
    fun i ↦ partialThreeArcs i.succ 0 (next i).succ
  let C : Finset (Finset (Fin (m + 1) × Fin (m + 1))) := Finset.univ.image cyc
  have hcyc_inj : Function.Injective cyc := by
    intro i j hij
    have hmem : (i.succ, (0 : Fin (m + 1))) ∈ cyc j := by
      rw [← hij]
      simp [cyc, partialThreeArcs_def]
    simp only [cyc, partialThreeArcs_def, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨hi, _⟩ | ⟨h0, _⟩
    · exact Fin.succ_inj.mp hi
    · exact absurd h0 (Fin.succ_ne_zero i)
  have harc_sum : ∀ u v : Fin (m + 1),
      arcIncidenceCount C u v = ∑ i : Fin m, if (u, v) ∈ cyc i then 1 else 0 := by
    intro u v
    rw [arcIncidenceCount_eq_sum C u v]
    exact Finset.sum_image fun i _ j _ h ↦ hcyc_inj h
  have harc_in : ∀ (k : Fin m), arcIncidenceCount C k.succ 0 = 1 := by
    intro k
    rw [harc_sum]
    have hmem : ∀ i : Fin m, (k.succ, (0 : Fin (m + 1))) ∈ cyc i ↔ i = k := by
      intro i
      simp only [cyc, partialThreeArcs_def, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Fin.succ_inj]
      constructor
      · rintro (⟨h, _⟩ | ⟨h0, _⟩)
        · exact h.symm
        · exact absurd h0 (Fin.succ_ne_zero k)
      · rintro rfl; exact .inl ⟨rfl, trivial⟩
    simp only [hmem, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have harc_out : ∀ (k : Fin m), arcIncidenceCount C 0 k.succ = 1 := by
    intro k
    rw [harc_sum]
    have hmem : ∀ i : Fin m, ((0 : Fin (m + 1)), k.succ) ∈ cyc i ↔ i = prev k := by
      intro i
      simp only [cyc, partialThreeArcs_def, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Fin.succ_inj]
      constructor
      · rintro (⟨h0, _⟩ | ⟨_, h⟩)
        · exact absurd h0.symm (Fin.succ_ne_zero i)
        · exact (fin_next_eq_iff (by omega) i k).mp h.symm
      · intro hi
        exact .inr ⟨trivial, ((fin_next_eq_iff (by omega) i k).mpr hi).symm⟩
    simp only [hmem, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have harc_rim : ∀ (j k : Fin m), arcIncidenceCount C j.succ k.succ = 0 := by
    intro j k
    rw [harc_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : (j.succ, k.succ) ∉ cyc i := by
      simp only [cyc, partialThreeArcs_def, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      rintro (⟨_, hk0⟩ | ⟨hj0, _⟩)
      · exact Fin.succ_ne_zero k hk0
      · exact Fin.succ_ne_zero j hj0
    simp [hnot]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    refine isCycleCertElem_partialThreeArcs (isOrientedPartialThreeCycle_iff.mpr ⟨?_, ?_, ?_⟩)
    · exact (oddWheelGraph_adj m _ _).mpr (.inr (.inl ⟨rfl, Fin.succ_ne_zero i⟩))
    · exact (oddWheelGraph_adj m _ _).mpr (.inl ⟨rfl, Fin.succ_ne_zero (next i)⟩)
    · exact (oddWheelGraph_adj m _ _).mpr
        (.inr (.inr ⟨next i, i, rfl, rfl, fin_next_ne_self (by omega) i, .inr rfl⟩))
  · intro u v huv
    rcases (oddWheelGraph_adj m u v).mp huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨i, j, rfl, rfl, _⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hv
      rw [harc_out k, harc_in k]
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hu
      rw [harc_in k, harc_out k]
    · rw [harc_rim i j, harc_rim j i]
  · let E₁ := Finset.univ.filter
      (fun a : Fin (m + 1) × Fin (m + 1) ↦ (oddWheelGraph m).Adj a.1 a.2 ∧ a.1 < a.2)
    let S₀ : Finset (Fin (m + 1) × Fin (m + 1)) :=
      Finset.univ.image (fun k : Fin m ↦ ((0 : Fin (m + 1)), k.succ))
    have hS₀_sub : S₀ ⊆ E₁ := by
      intro a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Fin.succ_pos k⟩
      exact (oddWheelGraph_adj m _ _).mpr (.inl ⟨rfl, Fin.succ_ne_zero k⟩)
    have hrest : ∀ a ∈ E₁, a ∉ S₀ → arcIncidenceCount C a.1 a.2 = 0 := by
      intro a ha hnot
      obtain ⟨u, v⟩ := a
      obtain ⟨hadj, hlt⟩ := (Finset.mem_filter.mp ha).2
      have hu0 : u ≠ 0 := by
        intro hu
        subst hu
        have hv0 : v ≠ 0 := ne_of_gt hlt
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hv0
        exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hv0 : v ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) hlt)
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hu0
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hv0
      change arcIncidenceCount C u v = 0
      rw [← hj, ← hk, harc_rim]
    have hsum_eq : ∑ a ∈ E₁, arcIncidenceCount C a.1 a.2 =
        ∑ a ∈ S₀, arcIncidenceCount C a.1 a.2 :=
      (Finset.sum_subset hS₀_sub hrest).symm
    have hS₀_sum : ∑ a ∈ S₀, arcIncidenceCount C a.1 a.2 = m := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Fin.succ_inj.mp (Prod.mk.inj h).2)]
      have hterm : ∀ k : Fin m, arcIncidenceCount C 0 k.succ = 1 := fun k ↦ harc_out k
      simp [hterm]
    change (∑ a ∈ E₁, arcIncidenceCount C a.1 a.2) % 2 = 1
    rw [hsum_eq, hS₀_sum]
    exact Nat.odd_iff.mp hodd

/-- Every odd wheel with `3 ≤ m` rim vertices and `Odd m` admits a degree-1 Nullstellensatz
certificate of non-3-colorability over `ZMod 2`. -/
theorem hasDegOneCert_oddWheelGraph {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    HasDegOneNullstellensatzCert (oddWheelGraph m) :=
  (thm_non3color (oddWheelGraph m)).mpr (hasCycleCoverParityCond_oddWheelGraph hm hodd)

/-- Every odd wheel with `3 ≤ m` rim vertices and `Odd m` is not 3-colorable. -/
theorem not_colorable_oddWheelGraph {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ¬ (oddWheelGraph m).Colorable 3 :=
  not_colorable_of_hasDegOneCert (hasDegOneCert_oddWheelGraph hm hodd)

/-- Any finite simple graph containing a copy (`SimpleGraph.Copy`) of an odd wheel admits a
degree-1 Nullstellensatz certificate of non-3-colorability over `ZMod 2`. -/
theorem hasDegOneCert_of_oddWheel_copy {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (f : SimpleGraph.Copy (oddWheelGraph m) G) :
    HasDegOneNullstellensatzCert G :=
  hasDegOneCert_of_copy f (hasDegOneCert_oddWheelGraph hm hodd)

/-- Any finite simple graph containing an odd wheel (`SimpleGraph.IsContained`) admits a degree-1
Nullstellensatz certificate of non-3-colorability over `ZMod 2`. -/
theorem hasDegOneCert_of_oddWheel_isContained {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hcont : SimpleGraph.IsContained (oddWheelGraph m) G) :
    HasDegOneNullstellensatzCert G :=
  hasDegOneCert_of_isContained hcont (hasDegOneCert_oddWheelGraph hm hodd)

/-- Any finite simple graph containing an odd wheel (`SimpleGraph.IsContained`) is not
3-colorable. -/
theorem not_colorable_of_oddWheel_isContained {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hcont : SimpleGraph.IsContained (oddWheelGraph m) G) :
    ¬ G.Colorable 3 := by
  let _ := Fintype.ofFinite V
  exact not_colorable_of_hasDegOneCert (hasDegOneCert_of_oddWheel_isContained hm hodd hcont)

end OddWheels

/-! ### 2. Grötzsch Graph, Paper Erratum, and 10-Cycle Repair (`ejc.tex:341–365`) -/

section GroetzschGraph

/-- Boolean adjacency predicate for the 11-vertex Grötzsch graph on `Fin 11` (0-indexed; vertices
`0..4` form the outer pentagon, `5..9` form the inner ring with `5 + k` adjacent to `(k + 4) % 5`
and `(k + 1) % 5`, and `10` is the apex adjacent to `5..9`). -/
def groetzschAdj (u v : Fin 11) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a < 5 ∧ b < 5 then
    b == a + 1 || (a == 0 && b == 4)
  else if a < 5 ∧ 5 ≤ b ∧ b < 10 then
    let k := b - 5
    a == (k + 4) % 5 || a == (k + 1) % 5
  else if 5 ≤ a ∧ a < 10 ∧ b == 10 then
    true
  else
    false

/-- Definitional unfolding of `groetzschAdj`. -/
lemma groetzschAdj_def (u v : Fin 11) :
    groetzschAdj u v =
      (let a := min u.1 v.1
       let b := max u.1 v.1
       if a < 5 ∧ b < 5 then
         b == a + 1 || (a == 0 && b == 4)
       else if a < 5 ∧ 5 ≤ b ∧ b < 10 then
         let k := b - 5
         a == (k + 4) % 5 || a == (k + 1) % 5
       else if 5 ≤ a ∧ a < 10 ∧ b == 10 then
         true
       else
         false) := by
  delta groetzschAdj; rfl

private lemma groetzschAdj_symm (u v : Fin 11) : groetzschAdj u v = groetzschAdj v u := by
  rw [groetzschAdj_def, groetzschAdj_def, min_comm u.1 v.1, max_comm u.1 v.1]

private lemma groetzschAdj_irrefl (u : Fin 11) : groetzschAdj u u = false := by
  rw [groetzschAdj_def]
  revert u
  decide

/-- The 11-vertex Grötzsch graph (`Mycielski C_5`) on `Fin 11`. -/
def groetzschGraph : SimpleGraph (Fin 11) where
  Adj u v := groetzschAdj u v = true
  symm := ⟨fun u v h ↦ by rwa [groetzschAdj_symm]⟩
  loopless := ⟨fun u h ↦ by rw [groetzschAdj_irrefl] at h; exact Bool.false_ne_true h⟩

/-- Definitional unfolding of adjacency in `groetzschGraph`. -/
lemma groetzschGraph_def (u v : Fin 11) :
    groetzschGraph.Adj u v = (groetzschAdj u v = true) := by
  delta groetzschGraph; rfl

/-- Adjacency characterization for `groetzschGraph`. -/
@[simp]
theorem groetzschGraph_adj (u v : Fin 11) :
    groetzschGraph.Adj u v ↔ groetzschAdj u v = true := by
  rw [groetzschGraph_def]

/-- The Grötzsch graph is triangle-free, i.e., admits no oriented partial 3-cycles. -/
theorem groetzschGraph_triangleFree :
    ∀ i j k : Fin 11, ¬ IsOrientedPartialThreeCycle groetzschGraph i j k := by
  simp only [isOrientedPartialThreeCycle_iff, groetzschGraph_adj, groetzschAdj_def]
  decide

/-- The 9 oriented chordless 4-cycles explicitly printed in the source paper (translated to
0-based vertices `0..10`), omitting `(4, 0, 1, 5)` (1-based `(5, 1, 2, 6)`). -/
def groetzschPaperNineCycles : Finset (Finset (Fin 11 × Fin 11)) :=
  { chordlessFourArcs 0 1 2 6,
    chordlessFourArcs 1 2 3 7,
    chordlessFourArcs 2 3 4 8,
    chordlessFourArcs 3 4 0 9,
    chordlessFourArcs 0 9 10 6,
    chordlessFourArcs 1 5 10 7,
    chordlessFourArcs 2 6 10 8,
    chordlessFourArcs 3 7 10 9,
    chordlessFourArcs 4 8 10 5 }

/-- Definitional unfolding of `groetzschPaperNineCycles`. -/
lemma groetzschPaperNineCycles_def :
    groetzschPaperNineCycles =
      { chordlessFourArcs 0 1 2 6,
        chordlessFourArcs 1 2 3 7,
        chordlessFourArcs 2 3 4 8,
        chordlessFourArcs 3 4 0 9,
        chordlessFourArcs 0 9 10 6,
        chordlessFourArcs 1 5 10 7,
        chordlessFourArcs 2 6 10 8,
        chordlessFourArcs 3 7 10 9,
        chordlessFourArcs 4 8 10 5 } := by
  delta groetzschPaperNineCycles; rfl

private lemma groetzsch_isFourCycle {i j k l : Fin 11}
    (h : groetzschAdj i j = true ∧ groetzschAdj j k = true ∧
      groetzschAdj k l = true ∧ groetzschAdj l i = true ∧
      i ≠ k ∧ j ≠ l ∧ groetzschAdj i k ≠ true ∧ groetzschAdj j l ≠ true) :
    IsCycleCertElem groetzschGraph (chordlessFourArcs i j k l) := by
  refine isCycleCertElem_chordlessFourArcs (isOrientedChordlessFourCycle_iff.mpr ?_)
  simpa only [groetzschGraph_adj] using h

private lemma arcIncidenceCount_nine (u v : Fin 11) :
    arcIncidenceCount groetzschPaperNineCycles u v =
      (if (u, v) ∈ chordlessFourArcs 0 1 2 6 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 1 2 3 7 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 2 3 4 8 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 3 4 0 9 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 0 9 10 6 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 1 5 10 7 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 2 6 10 8 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 3 7 10 9 then 1 else 0) +
      (if (u, v) ∈ chordlessFourArcs 4 8 10 5 then 1 else 0) := by
  rw [arcIncidenceCount_eq_sum, groetzschPaperNineCycles_def]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_insert (by simp only [chordlessFourArcs_def]; decide)]
  rw [Finset.sum_singleton]
  omega

/-- Every element of `groetzschPaperNineCycles` is a valid oriented chordless 4-cycle of
`groetzschGraph`, yet the 9-cycle set fails Condition 1 (in particular on the edge `{0, 1}`). -/
theorem groetzschPaperNineCycles_valid_and_fails_cond1 :
    (∀ c ∈ groetzschPaperNineCycles, IsCycleCertElem groetzschGraph c) ∧
      ¬ (∀ u v : Fin 11, groetzschGraph.Adj u v →
        (arcIncidenceCount groetzschPaperNineCycles u v +
          arcIncidenceCount groetzschPaperNineCycles v u) % 2 = 0) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [groetzschPaperNineCycles_def] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
  · intro h
    have h01 := h 0 1 (by rw [groetzschGraph_adj, groetzschAdj_def]; decide)
    rw [arcIncidenceCount_nine, arcIncidenceCount_nine] at h01
    simp only [chordlessFourArcs_def] at h01
    revert h01
    decide

/-- The repaired 10-cycle cover for the Grötzsch graph, inserting the oriented chordless 4-cycle
`(4, 0, 1, 5)` (1-based `(5, 1, 2, 6)`, matching the arrowheads in the figure). -/
def groetzschRepairTenCycles : Finset (Finset (Fin 11 × Fin 11)) :=
  insert (chordlessFourArcs 4 0 1 5) groetzschPaperNineCycles

/-- Definitional unfolding of `groetzschRepairTenCycles`. -/
lemma groetzschRepairTenCycles_def :
    groetzschRepairTenCycles =
      insert (chordlessFourArcs 4 0 1 5) groetzschPaperNineCycles := by
  delta groetzschRepairTenCycles; rfl

private lemma arcIncidenceCount_ten (u v : Fin 11) :
    arcIncidenceCount groetzschRepairTenCycles u v =
      (if (u, v) ∈ chordlessFourArcs 4 0 1 5 then 1 else 0) +
        arcIncidenceCount groetzschPaperNineCycles u v := by
  rw [arcIncidenceCount_eq_sum, groetzschRepairTenCycles_def]
  rw [Finset.sum_insert (by
    rw [groetzschPaperNineCycles_def]
    simp only [chordlessFourArcs_def]
    decide)]
  rw [arcIncidenceCount_eq_sum]

/-- The 10-cycle set `groetzschRepairTenCycles` consists of valid oriented chordless 4-cycles of
`groetzschGraph`, satisfies Condition 1 on every edge, and has Condition 2 sum congruent to
`1 (mod 2)`. -/
theorem groetzschRepairTenCycles_witness :
    (∀ c ∈ groetzschRepairTenCycles, IsCycleCertElem groetzschGraph c) ∧
      (∀ u v : Fin 11, groetzschGraph.Adj u v →
        (arcIncidenceCount groetzschRepairTenCycles u v +
          arcIncidenceCount groetzschRepairTenCycles v u) % 2 = 0) ∧
      (let _ := Classical.decRel groetzschGraph.Adj
       (∑ a ∈ Finset.univ.filter (fun a : Fin 11 × Fin 11 ↦
           groetzschGraph.Adj a.1 a.2 ∧ a.1 < a.2),
         arcIncidenceCount groetzschRepairTenCycles a.1 a.2) % 2 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [groetzschRepairTenCycles_def, Finset.mem_insert] at hc
    rcases hc with rfl | hc9
    · exact groetzsch_isFourCycle (by simp only [groetzschAdj_def]; decide)
    · exact groetzschPaperNineCycles_valid_and_fails_cond1.1 c hc9
  · intro u v huv
    rw [groetzschGraph_adj, groetzschAdj_def] at huv
    rw [arcIncidenceCount_ten, arcIncidenceCount_ten,
      arcIncidenceCount_nine, arcIncidenceCount_nine]
    simp only [chordlessFourArcs_def]
    revert u v huv
    decide
  · let _ : DecidableRel groetzschGraph.Adj :=
      fun u v ↦ decidable_of_iff (groetzschAdj u v = true) (groetzschGraph_adj u v).symm
    have hcomp :
        (∑ a ∈ Finset.univ.filter (fun a : Fin 11 × Fin 11 ↦
            groetzschGraph.Adj a.1 a.2 ∧ a.1 < a.2),
          arcIncidenceCount groetzschRepairTenCycles a.1 a.2) % 2 = 1 := by
      have hfilt :
          Finset.univ.filter (fun a : Fin 11 × Fin 11 ↦
              groetzschGraph.Adj a.1 a.2 ∧ a.1 < a.2) =
            Finset.univ.filter (fun a : Fin 11 × Fin 11 ↦
              groetzschAdj a.1 a.2 = true ∧ a.1 < a.2) := by
        refine Finset.filter_congr fun a _ ↦ ?_
        simp only [groetzschGraph_adj]
      rw [hfilt]
      have hterm : ∀ a : Fin 11 × Fin 11,
          arcIncidenceCount groetzschRepairTenCycles a.1 a.2 =
            (if a ∈ chordlessFourArcs 4 0 1 5 then 1 else 0) +
            ((if a ∈ chordlessFourArcs 0 1 2 6 then 1 else 0) +
            (if a ∈ chordlessFourArcs 1 2 3 7 then 1 else 0) +
            (if a ∈ chordlessFourArcs 2 3 4 8 then 1 else 0) +
            (if a ∈ chordlessFourArcs 3 4 0 9 then 1 else 0) +
            (if a ∈ chordlessFourArcs 0 9 10 6 then 1 else 0) +
            (if a ∈ chordlessFourArcs 1 5 10 7 then 1 else 0) +
            (if a ∈ chordlessFourArcs 2 6 10 8 then 1 else 0) +
            (if a ∈ chordlessFourArcs 3 7 10 9 then 1 else 0) +
            (if a ∈ chordlessFourArcs 4 8 10 5 then 1 else 0)) := fun a ↦ by
        rw [arcIncidenceCount_ten, arcIncidenceCount_nine]
      simp_rw [hterm, chordlessFourArcs_def, groetzschAdj_def]
      decide
    convert hcomp

/-- The Grötzsch graph satisfies the cycle-cover parity condition `HasCycleCoverParityCond`. -/
theorem hasCycleCoverParityCond_groetzschGraph :
    HasCycleCoverParityCond groetzschGraph := by
  let _ := Classical.decRel groetzschGraph.Adj
  rw [hasCycleCoverParityCond_iff]
  exact ⟨groetzschRepairTenCycles, groetzschRepairTenCycles_witness⟩

/-- The Grötzsch graph admits a degree-1 Nullstellensatz certificate of non-3-colorability over
`ZMod 2`. -/
theorem hasDegOneCert_groetzschGraph :
    HasDegOneNullstellensatzCert groetzschGraph :=
  (thm_non3color groetzschGraph).mpr hasCycleCoverParityCond_groetzschGraph

/-- The Grötzsch graph is not 3-colorable. -/
theorem not_colorable_groetzschGraph : ¬ groetzschGraph.Colorable 3 :=
  not_colorable_of_hasDegOneCert hasDegOneCert_groetzschGraph

end GroetzschGraph

/-! ### 3. Negative Non-Vacuity Witness on `K_3` -/

section CompleteGraphFin3

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) is 3-colorable, and therefore admits
neither a degree-1 Nullstellensatz certificate over `ZMod 2` nor a cycle-cover parity
certificate. -/
theorem not_hasDegOneCert_completeGraph_fin3 :
    ¬ HasDegOneNullstellensatzCert (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ HasCycleCoverParityCond (⊤ : SimpleGraph (Fin 3)) := by
  have hcol : (⊤ : SimpleGraph (Fin 3)).Colorable 3 :=
    ⟨SimpleGraph.Coloring.mk id (fun huv ↦ (⊤ : SimpleGraph (Fin 3)).ne_of_adj huv)⟩
  have hcert : ¬ HasDegOneNullstellensatzCert (⊤ : SimpleGraph (Fin 3)) :=
    fun h ↦ not_colorable_of_hasDegOneCert h hcol
  exact ⟨hcert, fun h ↦ hcert ((thm_non3color (⊤ : SimpleGraph (Fin 3))).mpr h)⟩

end CompleteGraphFin3

end Papers.arxiv_1002_4435
