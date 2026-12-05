module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.AlgDomGrowCorrect
public import Papers.arxiv_1011_0620.BridgeContractionAlg
public import Papers.arxiv_1011_0620.UpperBounds

import Mathlib.Tactic.Ring

/-!
# Approximation Algorithms for Rainbow Coloring Bridgeless Graphs

This module formalizes the two approximation algorithms for bridgeless graphs in Section 3.1 of
Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius*
(`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`):

1. **Iterated Algorithm 1 (`optFinTable`, `iterAlgDomGrow`, `iterAlgDomGrow_spec`)**:
   - Repeatedly invokes `algDomGrow` and `algDomGrowCombineTable` from a connected `m`-step
     dominating set `Dk` down to `m = 0` (`D^0 = Set.univ`), maintaining an explicit `ℕ`-valued
     symmetric coloring table bounded by `c₀ + m * (m + 2)` in at most
     `m * (4 * ∑ v, (A.adj v).length + 1)` steps.
2. **$O(nm)$-time $(r + 2)$-factor approximation algorithm (`findCentralVertex`,
   `radApproxColoring`, `radApproxColoring_spec`)**:
   - Computes the eccentricity of every vertex via `adjListBfs` to locate a central vertex
     `u₀` (`G.eccent u₀ = G.radius.toNat`) in at most `n * ∑ v, (A.adj v).length` steps, then
     runs `iterAlgDomGrow` from `{u₀}` to produce a verified rainbow-connected coloring using at
     most `G.radius.toNat * (G.radius.toNat + 2)` colors in at most
     `5 * n * ∑ v, (A.adj v).length` steps.
3. **$O(dm)$-time $(d + 2)$-factor approximation algorithm (`bfsEccent`, `diamApproxColoring`,
   `diamApproxColoring_spec`)**:
   - Picks an arbitrary vertex `v₀`, measures `k₀ = (G.eccent v₀).toNat ≤ G.diam` with a single
     `adjListBfs`, and runs `iterAlgDomGrow` from `{v₀}` to produce a verified rainbow-connected
     coloring using `k₀ * (k₀ + 2) ≤ G.diam * (G.diam + 2)` colors in at most
     `6 * G.diam * ∑ v, (A.adj v).length` steps.
4. **Concrete witness (`bridgelessApprox_cycleGraph_five_witness`)**:
   - Instantiates both algorithms on `cycleFiveAdjList` (`cycleGraph 5`, `radius.toNat = 2`,
     `diam = 2`).

## Main declarations

- `optFinTable`, `optFinTable_def`, `optFinTable_isSome_of_spec`, `iterAlgDomGrow`,
  `iterAlgDomGrow_zero`, `iterAlgDomGrow_succ`, `iterAlgDomGrow_spec`,
  `iterAlgDomGrow_from_singleton`
- `bfsEccent`, `bfsEccent_def`, `bfsEccent_spec`, `findCentralVertexAux`, `findCentralVertex`,
  `findCentralVertex_def`, `findCentralVertex_spec`
- `radApproxColoring`, `radApproxColoring_def`, `radApproxColoring_spec`,
  `radApproxColoring_isKRainbowConnected`
- `diamApproxColoring`, `diamApproxColoring_def`, `diamApproxColoring_spec`,
  `diamApproxColoring_isKRainbowConnected`
- `bridgelessApprox_cycleGraph_five_witness`

## Source correspondence

Corresponds to `main.tex`:
- Sections 3.1 and 3.1.1: `findCentralVertex`,
  `radApproxColoring`, `radApproxColoring_spec`.
- Section 3.1.2: `diamApproxColoring`, `diamApproxColoring_spec`.
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Iterated Algorithm 1 Growth Loop -/

section IteratedAlgDomGrow

/-- Restrict a natural-number partial edge-coloring table `col` to `Option (Fin c₀)`. -/
@[expose]
def optFinTable {n : ℕ} (c₀ : ℕ) (col : Fin n → Fin n → Option ℕ) :
    Fin n → Fin n → Option (Fin c₀) :=
  fun a b ↦ match col a b with
    | some x => if h : x < c₀ then some ⟨x, h⟩ else none
    | none => none

/-- Definitional expansion of `optFinTable`. -/
lemma optFinTable_def {n : ℕ} (c₀ : ℕ) (col : Fin n → Fin n → Option ℕ) (a b : Fin n) :
    optFinTable c₀ col a b = match col a b with
      | some x => if h : x < c₀ then some ⟨x, h⟩ else none
      | none => none := rfl

/-- Iterated Algorithm 1 loop running `m` domination-growth and coloring steps starting from a
connected `m`-step dominating set `Dk` with `c₀` base colors. Returns `(colTable, steps)`. -/
@[expose]
def iterAlgDomGrow {n : ℕ} (A : AdjListGraph n) :
    ℕ → ℕ → Finset (Fin n) → (Fin n → Fin n → Option ℕ) → (Fin n → Fin n → ℕ) × ℕ
  | 0, _, _, baseCol =>
    (fun u v ↦ if u ≤ v then (baseCol u v).getD 0 else (baseCol v u).getD 0, 0)
  | m + 1, c₀, Dk, baseCol =>
    let res := algDomGrow A Dk
    let baseFin := optFinTable c₀ baseCol
    let comb := algDomGrowCombineTable A Dk baseFin (m + 1) res.earCol
    let nextCol : Fin n → Fin n → Option ℕ := fun u v ↦
      some (if u ≤ v then comb.1 u v else comb.1 v u).1
    let recRes := iterAlgDomGrow A m (c₀ + (2 * (m + 1) + 1)) res.dNext nextCol
    (recRes.1, res.steps + comb.2 + recRes.2)

/-- Base-case expansion of `iterAlgDomGrow`. -/
lemma iterAlgDomGrow_zero {n : ℕ} (A : AdjListGraph n) (c₀ : ℕ) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option ℕ) :
    iterAlgDomGrow A 0 c₀ Dk baseCol =
      (fun u v ↦ if u ≤ v then (baseCol u v).getD 0 else (baseCol v u).getD 0, 0) := rfl

/-- Recursive-step expansion of `iterAlgDomGrow`. -/
lemma iterAlgDomGrow_succ {n : ℕ} (A : AdjListGraph n) (m c₀ : ℕ) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option ℕ) :
    iterAlgDomGrow A (m + 1) c₀ Dk baseCol =
      let res := algDomGrow A Dk
      let baseFin := optFinTable c₀ baseCol
      let comb := algDomGrowCombineTable A Dk baseFin (m + 1) res.earCol
      let nextCol : Fin n → Fin n → Option ℕ := fun u v ↦
        some (if u ≤ v then comb.1 u v else comb.1 v u).1
      let recRes := iterAlgDomGrow A m (c₀ + (2 * (m + 1) + 1)) res.dNext nextCol
      (recRes.1, res.steps + comb.2 + recRes.2) := rfl

/-- Lifting `baseCol` bounds via `optFinTable` preserves `isSome` on `Dk`-internal edges. -/
lemma optFinTable_isSome_of_spec {n c₀ : ℕ} {Dk : Finset (Fin n)}
    {G : SimpleGraph (Fin n)} {baseCol : Fin n → Fin n → Option ℕ}
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      ∃ c < c₀, (if u ≤ v then baseCol u v else baseCol v u) = some c) :
    ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then optFinTable c₀ baseCol u v else optFinTable c₀ baseCol v u).isSome := by
  intro u v hu hv huv
  obtain ⟨c, hc, heq⟩ := hbase u v hu hv huv
  split_ifs with hle
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)] at heq
    simp [optFinTable, heq, hc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)] at heq
    simp [optFinTable, heq, hc]

/-- General invariant specification of `iterAlgDomGrow`: starting from any connected `m`-step
dominating set `Dk` whose induced subgraph is rainbow-colored within `Fin c₀`, `iterAlgDomGrow`
produces a symmetric edge coloring of `G` using at most `c₀ + m * (m + 2)` colors in at most
`m * (4 * ∑ v, (A.adj v).length + 1)` steps. -/
theorem iterAlgDomGrow_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hbr : IsBridgeless G)
    (m c₀ : ℕ) (Dk : Finset (Fin n)) (baseCol : Fin n → Fin n → Option ℕ)
    (hDk : G.IsConnectedStepDominatingSet m (Dk : Set (Fin n)))
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      ∃ c < c₀, (if u ≤ v then baseCol u v else baseCol v u) = some c)
    (hc₀ : (G.induce (Dk : Set (Fin n))).IsRainbowConnectedColoring
      (baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
        (optFinTable_isSome_of_spec hbase))) :
    let res := iterAlgDomGrow A m c₀ Dk baseCol
    (∀ u v, G.Adj u v → res.1 u v < c₀ + m * (m + 2)) ∧
    (∀ u v, res.1 u v = res.1 v u) ∧
    (∀ hlt : (∀ u v, G.Adj u v → res.1 u v < c₀ + m * (m + 2)),
      G.IsRainbowConnectedColoring
        (inducedSymEdgeLabeling G (c₀ + m * (m + 2)) res.1 hlt)) ∧
    res.2 ≤ m * (4 * ∑ v : Fin n, (A.adj v).length + 1) := by
  induction m generalizing c₀ Dk baseCol with
  | zero =>
    dsimp only [iterAlgDomGrow]
    have huniv : (Dk : Set (Fin n)) = Set.univ := (G.isStepDominatingSet_zero_iff _).mp hDk.2
    have hmem : ∀ u : Fin n, u ∈ Dk := fun u ↦ by
      change u ∈ (Dk : Set (Fin n)); rw [huniv]; exact Set.mem_univ u
    have hlt : ∀ u v, G.Adj u v →
        (if u ≤ v then (baseCol u v).getD 0 else (baseCol v u).getD 0) <
          c₀ + 0 * (0 + 2) := by
      intro u v huv
      obtain ⟨c, hc, heq⟩ := hbase u v (hmem u) (hmem v) huv
      rw [Nat.zero_mul, Nat.add_zero]
      split_ifs with hle
      · simp only [hle, ↓reduceIte] at heq; simp [heq, hc]
      · simp only [hle, ↓reduceIte] at heq; simp [heq, hc]
    refine ⟨hlt, fun u v ↦ ?_, fun hlt' ↦ ?_, by simp⟩
    · rcases lt_trichotomy u v with h | rfl | h
      · simp [h.le, not_le_of_gt h]
      · simp
      · simp [h.le, not_le_of_gt h]
    · let e_univ : G ≃g G.induce (Dk : Set (Fin n)) :=
        { toFun := fun u ↦ ⟨u, hmem u⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hpb : (baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
          (optFinTable_isSome_of_spec hbase)).pullback e_univ.toHom =
          inducedSymEdgeLabeling G (c₀ + 0 * (0 + 2))
            (fun u v ↦ if u ≤ v then (baseCol u v).getD 0 else (baseCol v u).getD 0) hlt' := by
        funext ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := hs
        obtain ⟨c, hc, heq⟩ := hbase u v (hmem u) (hmem v) huv
        have h1 : some (baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
            (optFinTable_isSome_of_spec hbase) ⟨s(⟨u, hmem u⟩, ⟨v, hmem v⟩), huv⟩) =
            if u ≤ v then optFinTable c₀ baseCol u v else optFinTable c₀ baseCol v u :=
          baseEdgeLabeling_mk (optFinTable_isSome_of_spec hbase) (hmem u) (hmem v) huv
        have h2 : (if u ≤ v then optFinTable c₀ baseCol u v else optFinTable c₀ baseCol v u) =
            some ⟨c, hc⟩ := by
          split_ifs with hle
          · simp only [hle, ↓reduceIte] at heq; simp [optFinTable, heq, hc]
          · simp only [hle, ↓reduceIte] at heq; simp [optFinTable, heq, hc]
        have hval1 : (baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
            (optFinTable_isSome_of_spec hbase) ⟨s(⟨u, hmem u⟩, ⟨v, hmem v⟩), huv⟩).1 = c := by
          have := Option.some.inj (h1.trans h2)
          exact congrArg Fin.val this
        have hval2 : ((inducedSymEdgeLabeling G (c₀ + 0 * (0 + 2))
            (fun u v ↦ if u ≤ v then (baseCol u v).getD 0 else (baseCol v u).getD 0) hlt')
            ⟨s(u, v), huv⟩).1 = c := by
          rw [inducedSymEdgeLabeling_apply _ _ _ hlt' huv]
          rcases le_or_gt u.1 v.1 with hle | hgt
          · have hle' : u ≤ v := hle
            simp only [hle, hle', ↓reduceIte] at heq ⊢
            simp [heq]
          · have hnle : ¬ u.1 ≤ v.1 := not_le_of_gt hgt
            have hnle' : ¬ u ≤ v := hnle
            have hvu : v ≤ u := hgt.le
            simp only [hnle', ↓reduceIte] at heq
            simp only [hnle, ↓reduceIte, hvu, heq, Option.getD_some]
        apply Fin.ext
        rw [EdgeLabeling.pullback_apply]
        change (baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
            (optFinTable_isSome_of_spec hbase) ⟨s(⟨u, hmem u⟩, ⟨v, hmem v⟩), huv⟩).1 = _
        exact hval1.trans hval2.symm
      intro u v huv
      obtain ⟨p, hp⟩ := (isRainbowConnectedColoring_iff_forall.mp hc₀) (e_univ u) (e_univ v)
      have hp' : (p.map e_univ.symm.toHom).IsRainbow
          (inducedSymEdgeLabeling G (c₀ + 0 * (0 + 2))
            (fun u v ↦ if u ≤ v then (baseCol u v).getD 0 else (baseCol v u).getD 0) hlt') := by
        rw [← hpb]
        have hpb2 : (baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
            (optFinTable_isSome_of_spec hbase)) =
            ((baseEdgeLabeling G Dk (optFinTable c₀ baseCol)
              (optFinTable_isSome_of_spec hbase)).pullback e_univ.toHom).pullback
              e_univ.symm.toHom := by
          funext ⟨s, hs⟩
          induction s using Sym2.ind with | _ a b =>
          rfl
        rw [hpb2] at hp
        exact Walk.IsRainbow.map hp
      exact ⟨p.map e_univ.symm.toHom, hp'⟩
  | succ m ih =>
    rw [iterAlgDomGrow_succ]
    dsimp only
    set res := algDomGrow A Dk
    set baseFin := optFinTable c₀ baseCol
    set comb := algDomGrowCombineTable A Dk baseFin (m + 1) res.earCol
    set nextCol : Fin n → Fin n → Option ℕ := fun u v ↦
      some (if u ≤ v then comb.1 u v else comb.1 v u).1
    have hfull := algDomGrow_full_spec hA hbr (by omega : 1 ≤ m + 1) hDk baseFin
      (optFinTable_isSome_of_spec hbase) hc₀
    have hDk' : G.IsConnectedStepDominatingSet m (res.dNext : Set (Fin n)) := by
      simpa using hfull.2.1
    have hbase' : ∀ u v, u ∈ res.dNext → v ∈ res.dNext → G.Adj u v →
        ∃ c < c₀ + (2 * (m + 1) + 1),
          (if u ≤ v then nextCol u v else nextCol v u) = some c := by
      intro u v hu hv huv
      refine ⟨(if u ≤ v then comb.1 u v else comb.1 v u).1, ?_, ?_⟩
      · split_ifs
        · exact (comb.1 u v).2
        · exact (comb.1 v u).2
      · rcases lt_trichotomy u v with hlt | rfl | hgt
        · simp [nextCol, hlt.le]
        · simp [nextCol]
        · simp [nextCol, hgt.le, not_le_of_gt hgt]
    have hcongr_next : ∀ e : (G.induce (res.dNext : Set (Fin n))).edgeSet,
        baseEdgeLabeling G res.dNext (optFinTable (c₀ + (2 * (m + 1) + 1)) nextCol)
          (optFinTable_isSome_of_spec hbase') e =
        algDomGrowLabeling G Dk baseFin (m + 1) res.earCol
          (algDomGrow_earCol_symm hA hDk.1) res.dNext e := by
      rintro ⟨e', he'⟩
      induction e' using Sym2.ind with | _ u v =>
      have huv : G.Adj u.1 v.1 := he'
      have hbm := baseEdgeLabeling_mk (optFinTable_isSome_of_spec hbase') u.2 v.2 huv
      have heq_opt :
          (if u.1 ≤ v.1 then optFinTable (c₀ + (2 * (m + 1) + 1)) nextCol u.1 v.1
           else optFinTable (c₀ + (2 * (m + 1) + 1)) nextCol v.1 u.1) =
          some (if u.1 ≤ v.1 then comb.1 u.1 v.1 else comb.1 v.1 u.1) := by
        rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
        · simp [hlt.le, optFinTable, nextCol]
        · exact absurd heq huv.ne
        · simp [hgt.le, not_le_of_gt hgt, optFinTable, nextCol]
      have hcomb_eq : (if u.1 ≤ v.1 then comb.1 u.1 v.1 else comb.1 v.1 u.1) =
          algDomGrowLabeling G Dk baseFin (m + 1) res.earCol
            (algDomGrow_earCol_symm hA hDk.1) res.dNext ⟨s(u, v), huv⟩ := by
        split_ifs
        · exact hfull.2.2.2.1 u.1 v.1 u.2 v.2 huv
        · rw [hfull.2.2.2.1 v.1 u.1 v.2 u.2 huv.symm]
          congr 1; exact Subtype.ext Sym2.eq_swap
      exact Option.some.inj ((hbm.trans heq_opt).trans (congrArg some hcomb_eq))
    have hc' : (G.induce (res.dNext : Set (Fin n))).IsRainbowConnectedColoring
        (baseEdgeLabeling G res.dNext (optFinTable (c₀ + (2 * (m + 1) + 1)) nextCol)
          (optFinTable_isSome_of_spec hbase')) := by
      rw [show baseEdgeLabeling G res.dNext (optFinTable (c₀ + (2 * (m + 1) + 1)) nextCol)
          (optFinTable_isSome_of_spec hbase') =
          algDomGrowLabeling G Dk baseFin (m + 1) res.earCol
            (algDomGrow_earCol_symm hA hDk.1) res.dNext from funext hcongr_next]
      exact hfull.2.2.1
    have hrec := ih (c₀ + (2 * (m + 1) + 1)) res.dNext nextCol hDk' hbase' hc'
    set recRes := iterAlgDomGrow A m (c₀ + (2 * (m + 1) + 1)) res.dNext nextCol
    have hdim : c₀ + (2 * (m + 1) + 1) + m * (m + 2) = c₀ + (m + 1) * ((m + 1) + 2) := by ring
    have hlt_new : ∀ u v, G.Adj u v → recRes.1 u v < c₀ + (m + 1) * ((m + 1) + 2) :=
      fun u v huv ↦ hdim ▸ hrec.1 u v huv
    refine ⟨hlt_new, hrec.2.1, fun hlt' ↦ ?_, ?_⟩
    · have hlt_old : ∀ u v, G.Adj u v → recRes.1 u v < c₀ + (2 * (m + 1) + 1) + m * (m + 2) :=
        fun u v huv ↦ hdim.symm ▸ hlt' u v huv
      have hrc_old := hrec.2.2.1 hlt_old
      have hcomp : inducedSymEdgeLabeling G (c₀ + (m + 1) * ((m + 1) + 2)) recRes.1 hlt' =
          (inducedSymEdgeLabeling G
            (c₀ + (2 * (m + 1) + 1) + m * (m + 2)) recRes.1 hlt_old).compRight
            (Fin.cast hdim) := by
        funext ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b =>
        apply Fin.ext
        rfl
      rw [hcomp]
      exact hrc_old.compRight_of_injective (Fin.cast_injective hdim)
    · have hstp1 : res.steps + comb.2 ≤ 4 * ∑ v : Fin n, (A.adj v).length + 1 := hfull.2.2.2.2
      have hstp2 : recRes.2 ≤ m * (4 * ∑ v : Fin n, (A.adj v).length + 1) := hrec.2.2.2
      have hmul : m * (4 * ∑ v : Fin n, (A.adj v).length + 1) +
          (4 * ∑ v : Fin n, (A.adj v).length + 1) =
          (m + 1) * (4 * ∑ v : Fin n, (A.adj v).length + 1) := by ring
      omega

/-- Specialized specification for running `iterAlgDomGrow` from a singleton `{u₀}` (`c₀ = 0`)
whenever `G.eccent u₀ ≤ k`. -/
theorem iterAlgDomGrow_from_singleton {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hbr : IsBridgeless G) {u₀ : Fin n} {k : ℕ}
    (hk : G.eccent u₀ ≤ k) :
    let res := iterAlgDomGrow A k 0 {u₀} (fun _ _ ↦ none)
    (∀ u v, G.Adj u v → res.1 u v < k * (k + 2)) ∧
    (∀ u v, res.1 u v = res.1 v u) ∧
    (∀ hlt : (∀ u v, G.Adj u v → res.1 u v < k * (k + 2)),
      G.IsRainbowConnectedColoring (inducedSymEdgeLabeling G (k * (k + 2)) res.1 hlt)) ∧
    res.2 ≤ k * (4 * ∑ v : Fin n, (A.adj v).length + 1) := by
  have hDk := isConnectedStepDominatingSet_singleton_of_eccent_le hk
  have hDk' : G.IsConnectedStepDominatingSet k (({u₀} : Finset (Fin n)) : Set (Fin n)) := by
    simpa using hDk
  have hbase : ∀ u v : Fin n, u ∈ ({u₀} : Finset (Fin n)) → v ∈ ({u₀} : Finset (Fin n)) →
      G.Adj u v → ∃ c < 0, (if u ≤ v then (none : Option ℕ) else none) = some c := by
    intro u v hu hv huv
    simp only [Finset.mem_singleton] at hu hv
    subst hu hv
    exact (huv.ne rfl).elim
  have hc₀ : (G.induce (({u₀} : Finset (Fin n)) : Set (Fin n))).IsRainbowConnectedColoring
      (baseEdgeLabeling G {u₀} (optFinTable 0 (fun _ _ ↦ none))
        (optFinTable_isSome_of_spec hbase)) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact (hne (Subtype.ext (hu.trans hv.symm))).elim
  have hspec := iterAlgDomGrow_spec hA hbr k 0 {u₀} (fun _ _ ↦ none) hDk' hbase hc₀
  have hdim : 0 + k * (k + 2) = k * (k + 2) := Nat.zero_add _
  dsimp only at hspec ⊢
  refine ⟨fun u v huv ↦ hdim ▸ hspec.1 u v huv, hspec.2.1, fun hlt ↦ ?_, hspec.2.2.2⟩
  have hlt0 : ∀ u v, G.Adj u v →
      (iterAlgDomGrow A k 0 {u₀} (fun _ _ ↦ none)).1 u v < 0 + k * (k + 2) :=
    fun u v huv ↦ hdim.symm ▸ hlt u v huv
  have hrc := hspec.2.2.1 hlt0
  have hcomp : inducedSymEdgeLabeling G (k * (k + 2))
        (iterAlgDomGrow A k 0 {u₀} (fun _ _ ↦ none)).1 hlt =
      (inducedSymEdgeLabeling G (0 + k * (k + 2))
        (iterAlgDomGrow A k 0 {u₀} (fun _ _ ↦ none)).1 hlt0).compRight (Fin.cast hdim) := by
    funext ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    apply Fin.ext
    rfl
  rw [hcomp]
  exact hrc.compRight_of_injective (Fin.cast_injective hdim)

end IteratedAlgDomGrow

/-! ### 2. BFS Eccentricity and Central Vertex Selection -/

section BfsCentralVertex

/-- Compute `(eccentricity u, bfsSteps)` via one `adjListBfs` run rooted at `u`. -/
@[expose]
def bfsEccent {n : ℕ} (A : AdjListGraph n) (u : Fin n) : ℕ × ℕ :=
  let res := adjListBfs A u
  ((res.1 res.2.1).getD 0, res.2.2)

/-- Definitional expansion of `bfsEccent`. -/
lemma bfsEccent_def {n : ℕ} (A : AdjListGraph n) (u : Fin n) :
    bfsEccent A u =
      let res := adjListBfs A u
      ((res.1 res.2.1).getD 0, res.2.2) := rfl

private lemma natCast_dist_eq_edist_of_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) : (G.dist u v : ℕ∞) = G.edist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact le_antisymm natCast_dist_le_edist (p.edist_le.trans (by rw [hp]))

/-- Correctness and $O(m)$ step bound of `bfsEccent` on connected graphs. -/
theorem bfsEccent_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (u : Fin n) :
    ((bfsEccent A u).1 : ℕ∞) = G.eccent u ∧
      (bfsEccent A u).2 ≤ ∑ v : Fin n, (A.adj v).length := by
  rw [bfsEccent_def]
  dsimp only
  set far := (adjListBfs A u).2.1
  have hdist : (adjListBfs A u).1 far = some (G.dist u far) := adjListBfs_dist_eq hA hG u far
  rw [hdist, Option.getD_some]
  refine ⟨le_antisymm ?_ ?_, adjListBfs_steps_le hA u⟩
  · rw [natCast_dist_eq_edist_of_reachable (hG u far)]
    exact edist_le_eccent
  · rw [eccent_def]
    refine iSup_le fun v ↦ ?_
    rw [← natCast_dist_eq_edist_of_reachable (hG u v), Nat.cast_le]
    exact adjListBfs_farthest_spec hA hG u v

/-- Helper loop scanning candidate vertices `vs` to minimize `bfsEccent`. -/
@[expose]
def findCentralVertexAux {n : ℕ} (A : AdjListGraph n) :
    List (Fin n) → Fin n → ℕ → ℕ → Fin n × ℕ × ℕ
  | [], bestU, bestE, steps => (bestU, bestE, steps)
  | u :: rest, bestU, bestE, steps =>
    let r := bfsEccent A u
    if r.1 < bestE then findCentralVertexAux A rest u r.1 (steps + r.2)
    else findCentralVertexAux A rest bestU bestE (steps + r.2)

/-- Compute a central vertex `(u₀, rad, steps)` of a nonempty connected graph via `n` BFS runs. -/
@[expose]
def findCentralVertex {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) : Fin n × ℕ × ℕ :=
  match List.finRange n with
  | [] => (⟨0, hn⟩, 0, 0)
  | u₀ :: rest =>
    let r₀ := bfsEccent A u₀
    findCentralVertexAux A rest u₀ r₀.1 r₀.2

/-- Definitional expansion of `findCentralVertex`. -/
lemma findCentralVertex_def {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    findCentralVertex A hn =
      match List.finRange n with
      | [] => (⟨0, hn⟩, 0, 0)
      | u₀ :: rest =>
        let r₀ := bfsEccent A u₀
        findCentralVertexAux A rest u₀ r₀.1 r₀.2 := rfl

private lemma findCentralVertexAux_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) :
    ∀ (vs : List (Fin n)) (bestU : Fin n) (bestE steps : ℕ),
      (bestE : ℕ∞) = G.eccent bestU →
      let res := findCentralVertexAux A vs bestU bestE steps
      (res.2.1 : ℕ∞) = G.eccent res.1 ∧
      res.2.1 ≤ bestE ∧
      (∀ v ∈ vs, (res.2.1 : ℕ∞) ≤ G.eccent v) ∧
      res.2.2 ≤ steps + vs.length * ∑ v : Fin n, (A.adj v).length := by
  intro vs
  induction vs with
  | nil =>
    intro bestU bestE steps hbest
    exact ⟨hbest, le_rfl, fun _ h ↦ by simp at h, by simp [findCentralVertexAux]⟩
  | cons u rest ih =>
    intro bestU bestE steps hbest
    dsimp only [findCentralVertexAux]
    have hbu := bfsEccent_spec hA hG u
    set r := bfsEccent A u
    split_ifs with hlt
    · have hih := ih u r.1 (steps + r.2) hbu.1
      refine ⟨hih.1, hih.2.1.trans hlt.le, fun v hv ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hmem
        · rw [← hbu.1, Nat.cast_le]; exact hih.2.1
        · exact hih.2.2.1 v hmem
      · rw [List.length_cons, Nat.succ_mul]
        have := hih.2.2.2; have := hbu.2; omega
    · have hih := ih bestU bestE (steps + r.2) hbest
      refine ⟨hih.1, hih.2.1, fun v hv ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hmem
        · rw [← hbu.1, Nat.cast_le]; have := hih.2.1; omega
        · exact hih.2.2.1 v hmem
      · rw [List.length_cons, Nat.succ_mul]
        have := hih.2.2.2; have := hbu.2; omega

/-- Full correctness and $O(nm)$ step bound for `findCentralVertex`: returns `(u₀, r₀, steps)`
with `r₀ = G.radius.toNat`, `G.eccent u₀ = G.radius.toNat`, and
`steps ≤ n * ∑ v, (A.adj v).length`. -/
theorem findCentralVertex_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (hn : 0 < n) :
    let res := findCentralVertex A hn
    res.2.1 = G.radius.toNat ∧ G.eccent res.1 = G.radius.toNat ∧
      res.2.2 ≤ n * ∑ v : Fin n, (A.adj v).length := by
  rw [findCentralVertex_def]
  cases hfr : List.finRange n with
  | nil =>
    have := List.length_finRange (n := n)
    rw [hfr, List.length_nil] at this
    omega
  | cons u₀ rest =>
    dsimp only
    have hu0 := bfsEccent_spec hA hG u₀
    have haux := findCentralVertexAux_spec hA hG rest u₀ (bfsEccent A u₀).1 (bfsEccent A u₀).2
      hu0.1
    set res := findCentralVertexAux A rest u₀ (bfsEccent A u₀).1 (bfsEccent A u₀).2
    have hall : ∀ v : Fin n, (res.2.1 : ℕ∞) ≤ G.eccent v := fun v ↦ by
      have hv : v ∈ u₀ :: rest := by rw [← hfr]; exact List.mem_finRange v
      rcases List.mem_cons.mp hv with rfl | hv_rest
      · rw [← hu0.1, Nat.cast_le]; exact haux.2.1
      · exact haux.2.2.1 v hv_rest
    have hle_rad : (res.2.1 : ℕ∞) ≤ G.radius := le_iInf hall
    have hrad_le : G.radius ≤ (res.2.1 : ℕ∞) := by
      rw [haux.1]; exact SimpleGraph.radius_le_eccent
    have hrad_eq : (res.2.1 : ℕ∞) = (G.radius.toNat : ℕ∞) :=
      (le_antisymm hle_rad hrad_le).trans hG.coe_toNat_radius.symm
    have hrad : res.2.1 = G.radius.toNat := Nat.cast_injective hrad_eq
    have hlen : 1 + rest.length = n := by
      have := List.length_finRange (n := n)
      rw [hfr, List.length_cons] at this
      omega
    have hstp : res.2.2 ≤ n * ∑ v : Fin n, (A.adj v).length := by
      have h1 := hu0.2
      have h2 := haux.2.2.2
      have hmul : (1 + rest.length) * ∑ v : Fin n, (A.adj v).length =
          n * ∑ v : Fin n, (A.adj v).length := by rw [hlen]
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    exact ⟨hrad, by rw [← haux.1, hrad], hstp⟩

end BfsCentralVertex

/-! ### 3. $O(nm)$-Time $(r + 2)$-Factor and $O(dm)$-Time $(d + 2)$-Factor Algorithms -/

section ApproximationAlgorithms

private lemma sum_adj_length_ge_of_connected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hG : G.Connected) (hn : 2 ≤ n) :
    n ≤ ∑ v : Fin n, (A.adj v).length := by
  have hdeg : ∀ v : Fin n, 1 ≤ (A.adj v).length := fun v ↦ by
    obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hv] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hv (by simpa [Fin.ext_iff] using h.symm)⟩
    obtain ⟨p⟩ := hG v w
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem
      ((hA.mem_adj_iff v p.snd).mpr (p.adj_snd (p.not_nil_of_ne hw.symm))))
  simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hdeg v

private lemma diam_lt_card_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 0 < n) : G.diam ≤ n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hed : G.ediam ≤ (n - 1 : ℕ) := by
    rw [ediam_le_iff]
    intro u v
    obtain ⟨p, hp⟩ := (hG u v).exists_isPath
    have hcard : p.support.length ≤ n := by
      simpa using hp.support_nodup.length_le_card
    have hlen : p.length ≤ n - 1 := by
      rw [Walk.length_support] at hcard; omega
    exact p.edist_le.trans (Nat.cast_le.mpr hlen)
  exact ENat.toNat_le_of_le_natCast hed

private lemma one_le_diam_of_two_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) : 1 ≤ G.diam := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  have h1 : (1 : ℕ∞) ≤ G.ediam :=
    (Order.one_le_iff_pos.mpr (edist_pos_of_ne h01)).trans edist_le_ediam
  rw [← natCast_diam_eq_ediam_iff.mpr hne] at h1
  exact_mod_cast h1

/-- Computable $O(nm)$-time $(r + 2)$-factor rainbow-coloring algorithm for bridgeless graphs
(Section 3.1.1), returning `(colTable, colorBudget, totalSteps)`. -/
@[expose]
def radApproxColoring {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    (Fin n → Fin n → ℕ) × ℕ × ℕ :=
  let cv := findCentralVertex A hn
  let res := iterAlgDomGrow A cv.2.1 0 {cv.1} (fun _ _ ↦ none)
  (res.1, cv.2.1 * (cv.2.1 + 2), cv.2.2 + res.2)

/-- Definitional expansion of `radApproxColoring`. -/
lemma radApproxColoring_def {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    radApproxColoring A hn =
      let cv := findCentralVertex A hn
      let res := iterAlgDomGrow A cv.2.1 0 {cv.1} (fun _ _ ↦ none)
      (res.1, cv.2.1 * (cv.2.1 + 2), cv.2.2 + res.2) := rfl

/-- Full correctness, $(r + 2)$-approximation ratio, and $O(nm)$ complexity specification for
`radApproxColoring` (Section 3.1.1). -/
theorem radApproxColoring_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hbr : IsBridgeless G) (hn : 0 < n) :
    let res := radApproxColoring A hn
    res.2.1 = G.radius.toNat * (G.radius.toNat + 2) ∧
    (∀ u v, G.Adj u v → res.1 u v < G.radius.toNat * (G.radius.toNat + 2)) ∧
    (∀ u v, res.1 u v = res.1 v u) ∧
    (∀ hlt : (∀ u v, G.Adj u v → res.1 u v < G.radius.toNat * (G.radius.toNat + 2)),
      G.IsRainbowConnectedColoring
        (inducedSymEdgeLabeling G (G.radius.toNat * (G.radius.toNat + 2)) res.1 hlt)) ∧
    res.2.1 ≤ (G.radius.toNat + 2) * G.rainbowConnectionNumber.toNat ∧
    res.2.2 ≤ 5 * n * ∑ v : Fin n, (A.adj v).length := by
  rw [radApproxColoring_def]
  dsimp only
  obtain ⟨hrad, hecc, hcv_stp⟩ := findCentralVertex_spec hA hbr.connected hn
  set cv := findCentralVertex A hn
  have hiter := iterAlgDomGrow_from_singleton hA hbr (u₀ := cv.1) (k := cv.2.1)
    (by rw [hecc, hrad])
  rw [hrad] at hiter ⊢
  have hrad_lb : G.radius.toNat ≤ G.rainbowConnectionNumber.toNat := by
    have hle := rad_le_rainbowConnectionNumber hbr.connected
    rwa [← ENat.natCast_toNat hbr.rainbowConnectionNumber_ne_top, Nat.cast_le] at hle
  have hratio : G.radius.toNat * (G.radius.toNat + 2) ≤
      (G.radius.toNat + 2) * G.rainbowConnectionNumber.toNat := by
    rw [Nat.mul_comm G.radius.toNat (G.radius.toNat + 2)]
    exact Nat.mul_le_mul_left (G.radius.toNat + 2) hrad_lb
  have hsteps : cv.2.2 + (iterAlgDomGrow A G.radius.toNat 0 {cv.1} (fun _ _ ↦ none)).2 ≤
      5 * n * ∑ v : Fin n, (A.adj v).length := by
    by_cases hn1 : n = 1
    · subst hn1
      have hrad0 : G.radius.toNat = 0 := by
        have := toNat_radius_le_diam hbr.connected
        have := diam_lt_card_of_connected hbr.connected (by decide)
        omega
      have hadj0 : ∑ v : Fin 1, (A.adj v).length = 0 := by
        have h0 : A.adj 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw ↦
          ((hA.mem_adj_iff 0 w).mp hw).ne (Subsingleton.elim _ _)
        simp [h0]
      have h4 : (iterAlgDomGrow A G.radius.toNat 0 {cv.1} (fun _ _ ↦ none)).2 ≤
          G.radius.toNat * (4 * ∑ v : Fin 1, (A.adj v).length + 1) := hiter.2.2.2
      simp only [hrad0, hadj0, Nat.zero_mul, Nat.mul_zero] at h4 hcv_stp ⊢
      omega
    · have hsum_ge := sum_adj_length_ge_of_connected hA hbr.connected (by omega)
      have hrad_le : G.radius.toNat ≤ n - 1 :=
        (toNat_radius_le_diam hbr.connected).trans (diam_lt_card_of_connected hbr.connected hn)
      have hmul1 : G.radius.toNat * (4 * ∑ v : Fin n, (A.adj v).length + 1) ≤
          (n - 1) * (4 * ∑ v : Fin n, (A.adj v).length + 1) :=
        Nat.mul_le_mul_right _ hrad_le
      have hmul2 : (n - 1) * (4 * ∑ v : Fin n, (A.adj v).length + 1) +
          n * ∑ v : Fin n, (A.adj v).length ≤ 5 * n * ∑ v : Fin n, (A.adj v).length := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
        set M := ∑ v : Fin (2 + m), (A.adj v).length
        have hsub : 2 + m - 1 = m + 1 := by omega
        rw [hsub]
        nlinarith
      have h4 : (iterAlgDomGrow A G.radius.toNat 0 {cv.1} (fun _ _ ↦ none)).2 ≤
          G.radius.toNat * (4 * ∑ v : Fin n, (A.adj v).length + 1) := hiter.2.2.2
      omega
  exact ⟨rfl, hiter.1, hiter.2.1, hiter.2.2.1, hratio, hsteps⟩

/-- Witness corollary: `radApproxColoring` certifies
`G.IsKRainbowConnected (G.radius.toNat * (G.radius.toNat + 2))` and
`G.rainbowConnectionNumber ≤ G.radius.toNat * (G.radius.toNat + 2)` constructively. -/
theorem radApproxColoring_isKRainbowConnected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hbr : IsBridgeless G) (hn : 0 < n) :
    G.IsKRainbowConnected (G.radius.toNat * (G.radius.toNat + 2)) := by
  have hspec := radApproxColoring_spec hA hbr hn
  simpa using (hspec.2.2.2.1 hspec.2.1).isKRainbowConnected

/-- Computable $O(dm)$-time $(d + 2)$-factor rainbow-coloring algorithm for bridgeless graphs
(Section 3.1.2): picks an arbitrary vertex `⟨0, hn⟩`, computes its eccentricity
in one BFS, and runs `iterAlgDomGrow`. Returns `(colTable, colorBudget, totalSteps)`. -/
@[expose]
def diamApproxColoring {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    (Fin n → Fin n → ℕ) × ℕ × ℕ :=
  let v₀ : Fin n := ⟨0, hn⟩
  let b := bfsEccent A v₀
  let res := iterAlgDomGrow A b.1 0 {v₀} (fun _ _ ↦ none)
  (res.1, b.1 * (b.1 + 2), b.2 + res.2)

/-- Definitional expansion of `diamApproxColoring`. -/
lemma diamApproxColoring_def {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    diamApproxColoring A hn =
      let v₀ : Fin n := ⟨0, hn⟩
      let b := bfsEccent A v₀
      let res := iterAlgDomGrow A b.1 0 {v₀} (fun _ _ ↦ none)
      (res.1, b.1 * (b.1 + 2), b.2 + res.2) := rfl

/-- Full correctness, $(d + 2)$-approximation ratio, and $O(dm)$ complexity specification for
`diamApproxColoring` (Section 3.1.2). -/
theorem diamApproxColoring_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hbr : IsBridgeless G) (hn : 0 < n) :
    let res := diamApproxColoring A hn
    res.2.1 ≤ G.diam * (G.diam + 2) ∧
    (∀ u v, G.Adj u v → res.1 u v < res.2.1) ∧
    (∀ u v, res.1 u v = res.1 v u) ∧
    (∀ hlt : (∀ u v, G.Adj u v → res.1 u v < res.2.1),
      G.IsRainbowConnectedColoring (inducedSymEdgeLabeling G res.2.1 res.1 hlt)) ∧
    res.2.1 ≤ (G.diam + 2) * G.rainbowConnectionNumber.toNat ∧
    res.2.2 ≤ 6 * G.diam * ∑ v : Fin n, (A.adj v).length := by
  rw [diamApproxColoring_def]
  dsimp only
  set v₀ : Fin n := ⟨0, hn⟩
  set b := bfsEccent A v₀
  obtain ⟨hb_ecc, hb_stp⟩ := bfsEccent_spec hA hbr.connected v₀
  have hiter := iterAlgDomGrow_from_singleton hA hbr (u₀ := v₀) (k := b.1) (by rw [hb_ecc])
  have hk_le_diam : b.1 ≤ G.diam := by
    have : Nonempty (Fin n) := ⟨v₀⟩
    have h1 : (b.1 : ℕ∞) ≤ G.ediam := hb_ecc.symm ▸ eccent_le_ediam
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hbr.connected),
      Nat.cast_le] at h1
    exact h1
  have hcol_le : b.1 * (b.1 + 2) ≤ G.diam * (G.diam + 2) :=
    Nat.mul_le_mul hk_le_diam (Nat.add_le_add_right hk_le_diam 2)
  have hdiam_lb : G.diam ≤ G.rainbowConnectionNumber.toNat := by
    have hle := diam_le_rainbowConnectionNumber hbr.connected
    rwa [← ENat.natCast_toNat hbr.rainbowConnectionNumber_ne_top, Nat.cast_le] at hle
  have hratio : b.1 * (b.1 + 2) ≤ (G.diam + 2) * G.rainbowConnectionNumber.toNat := by
    calc b.1 * (b.1 + 2)
        ≤ G.diam * (G.diam + 2) := hcol_le
      _ = (G.diam + 2) * G.diam := Nat.mul_comm _ _
      _ ≤ (G.diam + 2) * G.rainbowConnectionNumber.toNat := Nat.mul_le_mul_left _ hdiam_lb
  have hsteps : b.2 + (iterAlgDomGrow A b.1 0 {v₀} (fun _ _ ↦ none)).2 ≤
      6 * G.diam * ∑ v : Fin n, (A.adj v).length := by
    by_cases hn1 : n = 1
    · subst hn1
      have hdiam0 : G.diam = 0 := by
        have := diam_lt_card_of_connected hbr.connected (by decide)
        omega
      have hk0 : b.1 = 0 := by omega
      have hadj0 : ∑ v : Fin 1, (A.adj v).length = 0 := by
        have h0 : A.adj 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw ↦
          ((hA.mem_adj_iff 0 w).mp hw).ne (Subsingleton.elim _ _)
        simp [h0]
      have h4 : (iterAlgDomGrow A b.1 0 {v₀} (fun _ _ ↦ none)).2 ≤
          b.1 * (4 * ∑ v : Fin 1, (A.adj v).length + 1) := hiter.2.2.2
      have hbst : b.2 ≤ 0 := hadj0 ▸ hb_stp
      simp only [hk0, hadj0, Nat.zero_mul, Nat.mul_zero] at h4 ⊢
      omega
    · have hdiam_pos := one_le_diam_of_two_le hbr.connected (by omega)
      have hsum_ge := sum_adj_length_ge_of_connected hA hbr.connected (by omega)
      have hmul1 : b.1 * (4 * ∑ v : Fin n, (A.adj v).length + 1) ≤
          G.diam * (4 * ∑ v : Fin n, (A.adj v).length + 1) :=
        Nat.mul_le_mul_right _ hk_le_diam
      set M := ∑ v : Fin n, (A.adj v).length
      have hM_pos : 1 ≤ M := by omega
      have hmul2 : M + G.diam * (4 * M + 1) ≤ 6 * G.diam * M := by nlinarith
      have h4 : (iterAlgDomGrow A b.1 0 {v₀} (fun _ _ ↦ none)).2 ≤ b.1 * (4 * M + 1) := hiter.2.2.2
      have hbst : b.2 ≤ M := hb_stp
      omega
  exact ⟨hcol_le, hiter.1, hiter.2.1, hiter.2.2.1, hratio, hsteps⟩

/-- Witness corollary: `diamApproxColoring` certifies
`G.IsKRainbowConnected (G.diam * (G.diam + 2))` constructively in $O(dm)$ steps. -/
theorem diamApproxColoring_isKRainbowConnected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hbr : IsBridgeless G) (hn : 0 < n) :
    G.IsKRainbowConnected (G.diam * (G.diam + 2)) := by
  have hspec := diamApproxColoring_spec hA hbr hn
  let res := diamApproxColoring A hn
  have hc' := hspec.2.2.2.1 hspec.2.1
  have hle : res.2.1 ≤ G.diam * (G.diam + 2) := hspec.1
  have hk : G.IsKRainbowConnected res.2.1 := by simpa using hc'.isKRainbowConnected
  exact hk.mono hle

end ApproximationAlgorithms

/-! ### 4. Concrete Witness on `cycleGraph 5` -/

section Witnesses

private lemma isBridgeless_cycleGraph_five : IsBridgeless (cycleGraph 5) := by
  refine ⟨connected_cycleGraph_add_one (n := 4), fun e hb ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : (cycleGraph 5).Adj u v :=
    hb.reachable_iff_adj.mp ((connected_cycleGraph_add_one (n := 4)).preconnected u v)
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  have h23 : (cycleGraph 5).Adj 2 3 := by decide
  have h34 : (cycleGraph 5).Adj 3 4 := by decide
  have h40 : (cycleGraph 5).Adj 4 0 := by decide
  let c5 : (cycleGraph 5).Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h40 Walk.nil))))
  have hc5 : c5.IsCycle :=
    ⟨⟨⟨by simp [c5]⟩, fun h ↦ by simp [c5] at h⟩, by simp [c5]⟩
  have hmem : s(u, v) ∈ c5.edges := by
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | simp [c5]
  exact hb.notMem_edges_of_isCycle hc5 hmem

private lemma cycleGraph_five_rad_diam :
    (cycleGraph 5).radius.toNat = 2 ∧ (cycleGraph 5).diam = 2 := by
  have h2 : ∀ u : Fin 5, (cycleGraph 5).eccent u ≤ 2 := fun u ↦ by
    rw [eccent_le_iff]; intro v
    have hcases : u = v ∨ (cycleGraph 5).Adj u v ∨
        ∃ w, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by
      revert u v; decide
    rcases hcases with rfl | h1 | ⟨w, h1, h2⟩
    · simp
    · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by decide)
    · exact (Walk.cons h1 h2.toWalk).edist_le.trans (by simp)
  have h2_ge : ∀ u : Fin 5, (2 : ℕ∞) ≤ (cycleGraph 5).eccent u := fun u ↦ by
    have hex : ∃ v : Fin 5, u ≠ v ∧ ¬ (cycleGraph 5).Adj u v := by revert u; decide
    obtain ⟨v, hne, hnadj⟩ := hex
    have h0 : (cycleGraph 5).edist u v ≠ 0 := edist_eq_zero_iff.not.mpr hne
    have h1 : (cycleGraph 5).edist u v ≠ 1 := edist_eq_one_iff_adj.not.mpr hnadj
    have h2' : (2 : ℕ∞) ≤ (cycleGraph 5).edist u v := by
      rcases eq_or_ne ((cycleGraph 5).edist u v) ⊤ with htop | hnt
      · rw [htop]; exact le_top
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnt
        rw [← hk] at h0 h1 ⊢; norm_cast at h0 h1 ⊢; omega
    exact h2'.trans edist_le_eccent
  have hconn := isBridgeless_cycleGraph_five.connected
  have hdiam_le : (cycleGraph 5).diam ≤ 2 :=
    ENat.toNat_le_of_le_natCast (ediam_le_iff.mpr fun u v ↦ (h2 u).trans' edist_le_eccent)
  have hdiam_ge : 2 ≤ (cycleGraph 5).diam := by
    have hd := (h2_ge 0).trans eccent_le_ediam
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)] at hd
    exact_mod_cast hd
  exact ⟨toNat_radius_cycleGraph (by decide), le_antisymm hdiam_le hdiam_ge⟩

/-- Concrete witness instantiating both `radApproxColoring` and `diamApproxColoring` on
`cycleFiveAdjList` (`cycleGraph 5`, `radius.toNat = 2`, `diam = 2`). -/
theorem bridgelessApprox_cycleGraph_five_witness :
    let rRes := radApproxColoring cycleFiveAdjList (by decide)
    let dRes := diamApproxColoring cycleFiveAdjList (by decide)
    (cycleGraph 5).radius.toNat = 2 ∧
    (cycleGraph 5).diam = 2 ∧
    rRes.2.1 = 8 ∧
    dRes.2.1 ≤ 8 ∧
    rRes.2.2 ≤ 250 ∧
    dRes.2.2 ≤ 120 ∧
    (cycleGraph 5).IsKRainbowConnected 8 := by
  obtain ⟨hrad, hdiam⟩ := cycleGraph_five_rad_diam
  have hradSpec := radApproxColoring_spec cycleFiveAdjList_represents isBridgeless_cycleGraph_five
    (by decide)
  have hdiamSpec := diamApproxColoring_spec cycleFiveAdjList_represents isBridgeless_cycleGraph_five
    (by decide)
  have hsum : ∑ v : Fin 5, (cycleFiveAdjList.adj v).length = 10 := by decide
  refine ⟨hrad, hdiam, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hradSpec.1, hrad]
  · exact hdiamSpec.1.trans (by rw [hdiam])
  · exact hradSpec.2.2.2.2.2.trans (by rw [hsum])
  · exact hdiamSpec.2.2.2.2.2.trans (by rw [hdiam, hsum])
  · have hkr := radApproxColoring_isKRainbowConnected cycleFiveAdjList_represents
      isBridgeless_cycleGraph_five (by decide)
    rwa [hrad] at hkr

end Witnesses

end Papers.arxiv_1011_0620
