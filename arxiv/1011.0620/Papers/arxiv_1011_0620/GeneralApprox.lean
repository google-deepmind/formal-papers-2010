module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran, Deepak
   Rajendraprasad, Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.BridgelessApprox

/-!
# General Connected Graph Bounds, Approximation Algorithms, and Benchmarks

This module formalizes Section 3.2 and the introductory graph-family
benchmarks of Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and
Radius* (`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`):

1. **General connected graph upper bounds (Section 3.2)**:
   - Proves `G.rainbowConnectionNumber ≤ G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G ≤
     max G.radius.toNat (bridgeCount G) * (G.radius.toNat + 3)` and the diameter counterpart
     `G.rainbowConnectionNumber ≤ G.diam * (G.diam + 2) + bridgeCount G ≤
     max G.diam (bridgeCount G) * (G.diam + 3)`.
2. **Computable $(r + 3)$-factor $O(nm)$ and $(d + 3)$-factor $O(dm)$ algorithms
   (`genRadApproxColoring`, `genDiamApproxColoring`)**:
   - Contracts all bridges via `contractBridgesAlg`, runs `radApproxColoring` or
     `diamApproxColoring` on the bridgeless quotient, assigns fresh bridge colors via
     `assignBridgeIndices`, and lifts the table via `liftedColorNat` / `liftedEdgeLabeling`.
   - Proves full rainbow-connected correctness, the `(G.radius.toNat + 3)` / `(G.diam + 3)`
     approximation ratios, unconditional step bounds, and multiplicative $O(nm)$ / $O(dm)$ bounds
     for `2 ≤ n`.
3. **Introductory benchmark identities and spanning-tree bound**:
   - Proves `(starGraph (0 : Fin (n + 1))).radius.toNat = 1` for `1 ≤ n` (pairing with
     `rainbowConnectionNumber_starGraph_fin`), `T.rainbowConnectionNumber = T.edgeSet.ncard =
     Nat.card V - 1` for finite trees, `(pathGraph n).rainbowConnectionNumber = n - 1`, and the
     spanning-tree bound `G.rainbowConnectionNumber ≤ Nat.card V - 1`.
4. **Concrete witnesses**:
   - Evaluates `genRadApproxColoring` and `genDiamApproxColoring` on `triangleBridgeGraphAdjList`
     (`radius.toNat = 2`, `diam = 3`, `bridgeCount = 1`), `pathGraphAdjList 4`, and
     `cycleFiveAdjList`.

## Main declarations

- `Connected.rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount`,
  `Connected.toNat_rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount`,
  `Connected.rainbowConnectionNumber_le_max_mul_rad_add_three`,
  `Connected.rad_mul_add_two_add_bridgeCount_le_rad_add_three_mul`
- `Connected.rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount`,
  `Connected.toNat_rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount`,
  `Connected.rainbowConnectionNumber_le_max_mul_diam_add_three`,
  `Connected.diam_mul_add_two_add_bridgeCount_le_diam_add_three_mul`
- `contractBridgesAlg_bridges_length_eq`
- `genRadApproxColoring`, `genRadApproxColoring_def`, `genRadApproxColoring_spec`,
  `genRadApproxColoring_isKRainbowConnected`
- `genDiamApproxColoring`, `genDiamApproxColoring_def`, `genDiamApproxColoring_spec`,
  `genDiamApproxColoring_isKRainbowConnected`
- `rad_starGraph_fin`, `IsTree.rainbowConnectionNumber_eq_ncard_edgeSet`,
  `IsTree.rainbowConnectionNumber_eq_card_sub_one`, `rainbowConnectionNumber_pathGraph`,
  `Connected.rainbowConnectionNumber_le_natCard_sub_one`,
  `Connected.rainbowConnectionNumber_le_card_sub_one`
- `triangleBridgeGraphAdjList`, `triangleBridgeGraphAdjList_def`,
  `triangleBridgeGraphAdjList_represents`, `generalApprox_triangleBridgeGraph_witness`,
  `generalApprox_pathGraph_four_witness`, `generalApprox_cycleGraph_five_witness`,
  `intro_starGraph_four_witness`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`Introduction`): `rad_starGraph_fin`,
  `IsTree.rainbowConnectionNumber_eq_ncard_edgeSet`, `rainbowConnectionNumber_pathGraph`, and
  `Connected.rainbowConnectionNumber_le_card_sub_one`.
- Section 3.2: general connected upper bounds, `genRadApproxColoring`,
  `genRadApproxColoring_spec`, `genDiamApproxColoring`, and `genDiamApproxColoring_spec`.
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. General Connected Graph Upper Bounds -/

section GeneralUpperBounds

variable {V : Type*} {G : SimpleGraph V}

/-- General connected radius-and-bridge bound (Section 3.2):
`G.rainbowConnectionNumber ≤ G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G`. -/
theorem Connected.rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount [Fintype V]
    (hG : G.Connected) :
    G.rainbowConnectionNumber ≤
      ((G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G : ℕ) : ℕ∞) := by
  have hbr : IsBridgeless (contractBridges G) := isBridgeless_contractBridges hG
  have hrad : (contractBridges G).radius.toNat ≤ G.radius.toNat := rad_contractBridges_le hG
  have hmul : (contractBridges G).radius.toNat * ((contractBridges G).radius.toNat + 2) ≤
      G.radius.toNat * (G.radius.toNat + 2) :=
    Nat.mul_le_mul hrad (Nat.add_le_add_right hrad 2)
  calc
    G.rainbowConnectionNumber
        ≤ (contractBridges G).rainbowConnectionNumber + bridgeCount G :=
          rainbowConnectionNumber_le_contractBridges_add_bridgeCount G
    _ ≤ (((contractBridges G).radius.toNat *
            ((contractBridges G).radius.toNat + 2) : ℕ) : ℕ∞) + bridgeCount G :=
          add_le_add hbr.rainbowConnectionNumber_le_rad_mul_add_two le_rfl
    _ ≤ ((G.radius.toNat * (G.radius.toNat + 2) : ℕ) : ℕ∞) + bridgeCount G :=
          add_le_add (Nat.cast_le.mpr hmul) le_rfl
    _ = ((G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G : ℕ) : ℕ∞) := by
          push_cast; rfl

/-- Natural-number form of the general connected radius-and-bridge bound. -/
theorem Connected.toNat_rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount [Fintype V]
    (hG : G.Connected) :
    G.rainbowConnectionNumber.toNat ≤ G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G := by
  have hle := Connected.rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount hG
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  rwa [← ENat.natCast_toNat hne, Nat.cast_le] at hle

/-- General connected upper bound in terms of `max G.radius.toNat (bridgeCount G)`:
`G.rainbowConnectionNumber ≤ max G.radius.toNat (bridgeCount G) * (G.radius.toNat + 3)`. -/
theorem Connected.rainbowConnectionNumber_le_max_mul_rad_add_three [Fintype V]
    (hG : G.Connected) :
    G.rainbowConnectionNumber ≤
      ((max G.radius.toNat (bridgeCount G) * (G.radius.toNat + 3) : ℕ) : ℕ∞) :=
  (Connected.rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount hG).trans
    (Nat.cast_le.mpr
      (mul_add_two_add_le_max_mul_add_three G.radius.toNat (bridgeCount G)))

/-- Approximation-factor bound: `G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G ≤
(G.radius.toNat + 3) * G.rainbowConnectionNumber.toNat`. -/
theorem Connected.rad_mul_add_two_add_bridgeCount_le_rad_add_three_mul [Fintype V]
    (hG : G.Connected) :
    G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G ≤
      (G.radius.toNat + 3) * G.rainbowConnectionNumber.toNat := by
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have hlb_enat := max_rad_bridgeCount_le_rainbowConnectionNumber hG
  have hlb : max G.radius.toNat (bridgeCount G) ≤ G.rainbowConnectionNumber.toNat := by
    rwa [← ENat.natCast_toNat hne, Nat.cast_le] at hlb_enat
  calc
    G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G
        ≤ max G.radius.toNat (bridgeCount G) * (G.radius.toNat + 3) :=
          mul_add_two_add_le_max_mul_add_three G.radius.toNat (bridgeCount G)
    _ = (G.radius.toNat + 3) * max G.radius.toNat (bridgeCount G) := Nat.mul_comm _ _
    _ ≤ (G.radius.toNat + 3) * G.rainbowConnectionNumber.toNat := Nat.mul_le_mul_left _ hlb

/-- General connected diameter-and-bridge bound (Section 3.2):
`G.rainbowConnectionNumber ≤ G.diam * (G.diam + 2) + bridgeCount G`. -/
theorem Connected.rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount [Fintype V]
    (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ ((G.diam * (G.diam + 2) + bridgeCount G : ℕ) : ℕ∞) := by
  have hle : G.radius.toNat ≤ G.diam := toNat_radius_le_diam hG
  have hmul : G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G ≤
      G.diam * (G.diam + 2) + bridgeCount G :=
    Nat.add_le_add_right (Nat.mul_le_mul hle (Nat.add_le_add_right hle 2)) _
  exact (Connected.rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount hG).trans
    (Nat.cast_le.mpr hmul)

/-- Natural-number form of the general connected diameter-and-bridge bound. -/
theorem Connected.toNat_rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount [Fintype V]
    (hG : G.Connected) :
    G.rainbowConnectionNumber.toNat ≤ G.diam * (G.diam + 2) + bridgeCount G := by
  have hle := Connected.rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount hG
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  rwa [← ENat.natCast_toNat hne, Nat.cast_le] at hle

/-- General connected upper bound in terms of `max G.diam (bridgeCount G)`:
`G.rainbowConnectionNumber ≤ max G.diam (bridgeCount G) * (G.diam + 3)`. -/
theorem Connected.rainbowConnectionNumber_le_max_mul_diam_add_three [Fintype V]
    (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ ((max G.diam (bridgeCount G) * (G.diam + 3) : ℕ) : ℕ∞) :=
  (Connected.rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount hG).trans
    (Nat.cast_le.mpr (mul_add_two_add_le_max_mul_add_three G.diam (bridgeCount G)))

/-- Approximation-factor bound: `G.diam * (G.diam + 2) + bridgeCount G ≤
(G.diam + 3) * G.rainbowConnectionNumber.toNat`. -/
theorem Connected.diam_mul_add_two_add_bridgeCount_le_diam_add_three_mul [Fintype V]
    (hG : G.Connected) :
    G.diam * (G.diam + 2) + bridgeCount G ≤ (G.diam + 3) * G.rainbowConnectionNumber.toNat := by
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have hlb_enat := max_diam_bridgeCount_le_rainbowConnectionNumber hG
  have hlb : max G.diam (bridgeCount G) ≤ G.rainbowConnectionNumber.toNat := by
    rwa [← ENat.natCast_toNat hne, Nat.cast_le] at hlb_enat
  calc
    G.diam * (G.diam + 2) + bridgeCount G
        ≤ max G.diam (bridgeCount G) * (G.diam + 3) :=
          mul_add_two_add_le_max_mul_add_three G.diam (bridgeCount G)
    _ = (G.diam + 3) * max G.diam (bridgeCount G) := Nat.mul_comm _ _
    _ ≤ (G.diam + 3) * G.rainbowConnectionNumber.toNat := Nat.mul_le_mul_left _ hlb

end GeneralUpperBounds

/-! ### 2. Computable $(r + 3)$-Factor $O(nm)$ and $(d + 3)$-Factor $O(dm)$ Algorithms -/

section GeneralApproxAlgorithms

/-- The number of bridges returned by `contractBridgesAlg A` equals `bridgeCount G`. -/
theorem contractBridgesAlg_bridges_length_eq {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) :
    (contractBridgesAlg A).bridges.length = bridgeCount G := by
  have hbr_eq : (contractBridgesAlg A).bridges = (tarjanBridges A).1 := by
    rw [contractBridgesAlg_def]; dsimp only; rw [tarjanBridges_def, tarjanState_def]
  have hnd : (contractBridgesAlg A).bridges.Nodup := hbr_eq ▸ tarjanBridges_nodup hA
  have hfin : Finset.univ.filter (· ∈ (contractBridgesAlg A).bridges) =
      (contractBridgesAlg A).bridges.toFinset := by ext x; simp
  rw [bridgeCount_eq_card_filter G (· ∈ (contractBridgesAlg A).bridges) fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
    rw [hbr_eq, mem_tarjanBridges_iff hA, mem_edgeSet]; exact and_comm]
  rw [hfin, List.toFinset_card_of_nodup hnd]

private lemma sum_adj_length_ge_two_le {n : ℕ} {A : AdjListGraph n}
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

private lemma one_le_diam_of_connected_two_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) : 1 ≤ G.diam := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  have h1 : (1 : ℕ∞) ≤ G.ediam :=
    (Order.one_le_iff_pos.mpr (edist_pos_of_ne h01)).trans edist_le_ediam
  rw [← natCast_diam_eq_ediam_iff.mpr hne] at h1
  exact_mod_cast h1

/-- Computable $(r + 3)$-factor $O(nm)$-time rainbow-coloring algorithm for general connected
graphs (Section 3.2), returning `(colTable, colorBudget, totalSteps)`. -/
@[expose]
def genRadApproxColoring {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    (Fin n → Fin n → ℕ) × ℕ × ℕ :=
  let res := contractBridgesAlg A
  let rRes := radApproxColoring res.graph (contractBridgesAlg_one_le_numBlocks A hn)
  let bi := assignBridgeIndices res.tin res.bridges
  (fun u v ↦ liftedColorNat res bi.1 rRes.2.1 rRes.1 u v,
    rRes.2.1 + res.bridges.length,
    liftedColoringSteps A + rRes.2.2)

/-- Definitional expansion of `genRadApproxColoring`. -/
lemma genRadApproxColoring_def {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    genRadApproxColoring A hn =
      let res := contractBridgesAlg A
      let rRes := radApproxColoring res.graph (contractBridgesAlg_one_le_numBlocks A hn)
      let bi := assignBridgeIndices res.tin res.bridges
      (fun u v ↦ liftedColorNat res bi.1 rRes.2.1 rRes.1 u v,
        rRes.2.1 + res.bridges.length,
        liftedColoringSteps A + rRes.2.2) := rfl

/-- Full correctness, $(r + 3)$-approximation ratio, and $O(nm)$ step complexity specification for
`genRadApproxColoring` (Section 3.2). -/
theorem genRadApproxColoring_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (hn : 0 < n) :
    let res := genRadApproxColoring A hn
    let M := ∑ v : Fin n, (A.adj v).length
    res.2.1 ≤ G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G ∧
    (∀ u v, G.Adj u v → res.1 u v < res.2.1) ∧
    (∀ u v, res.1 u v = res.1 v u) ∧
    (∀ hlt : (∀ u v, G.Adj u v → res.1 u v < res.2.1),
      G.IsRainbowConnectedColoring (inducedSymEdgeLabeling G res.2.1 res.1 hlt)) ∧
    res.2.1 ≤ (G.radius.toNat + 3) * G.rainbowConnectionNumber.toNat ∧
    res.2.2 ≤ 5 * n * M + 5 * n + 4 * M ∧
    (2 ≤ n → res.2.2 ≤ 10 * n * M) := by
  rw [genRadApproxColoring_def]
  dsimp only
  set algRes := contractBridgesAlg A
  set G' := contractedSimpleGraph algRes.compOf G
  set rRes := radApproxColoring algRes.graph (contractBridgesAlg_one_le_numBlocks A hn)
  set bi := assignBridgeIndices algRes.tin algRes.bridges
  set M := ∑ v : Fin n, (A.adj v).length
  have hrep' : algRes.graph.Represents G' := contractBridgesAlg_represents hA
  have hbr' : IsBridgeless G' := contractBridgesAlg_isBridgeless hG hA
  have hrspec := radApproxColoring_spec hrep' hbr' (contractBridgesAlg_one_le_numBlocks A hn)
  dsimp only at hrspec
  have hrad_le : G'.radius.toNat ≤ G.radius.toNat := contractBridgesAlg_rad_le hG hA
  have hbr_len : algRes.bridges.length = bridgeCount G :=
    contractBridgesAlg_bridges_length_eq hA
  have hcol_le : rRes.2.1 + algRes.bridges.length ≤
      G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G := by
    rw [hrspec.1, hbr_len]
    exact Nat.add_le_add_right (Nat.mul_le_mul hrad_le (Nat.add_le_add_right hrad_le 2)) _
  have hratio : rRes.2.1 + algRes.bridges.length ≤
      (G.radius.toNat + 3) * G.rainbowConnectionNumber.toNat :=
    hcol_le.trans (Connected.rad_mul_add_two_add_bridgeCount_le_rad_add_three_mul hG)
  have hlt' : ∀ c₁ c₂, G'.Adj c₁ c₂ → rRes.1 c₁ c₂ < rRes.2.1 := fun c₁ c₂ hc ↦ by
    rw [hrspec.1]; exact hrspec.2.1 c₁ c₂ hc
  have hrc' : G'.IsRainbowConnectedColoring (inducedSymEdgeLabeling G' rRes.2.1 rRes.1 hlt') := by
    have hdim : G'.radius.toNat * (G'.radius.toNat + 2) = rRes.2.1 := hrspec.1.symm
    have hbase_lt : ∀ c₁ c₂, G'.Adj c₁ c₂ →
        rRes.1 c₁ c₂ < G'.radius.toNat * (G'.radius.toNat + 2) :=
      hrspec.2.1
    have hcomp : inducedSymEdgeLabeling G' rRes.2.1 rRes.1 hlt' =
        (inducedSymEdgeLabeling G'
          (G'.radius.toNat * (G'.radius.toNat + 2)) rRes.1 hbase_lt).compRight
          (Fin.cast hdim) := by
      funext ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      apply Fin.ext; rfl
    rw [hcomp]
    exact (hrspec.2.2.2.1 hbase_lt).compRight_of_injective (Fin.cast_injective hdim)
  have hlt_lifted : ∀ u v, G.Adj u v →
      liftedColorNat algRes bi.1 rRes.2.1 rRes.1 u v < rRes.2.1 + algRes.bridges.length := by
    intro u v huv
    rw [hbr_len, ← liftedEdgeLabeling_apply hA rRes.2.1 rRes.1 hlt' huv]
    exact (liftedEdgeLabeling hA rRes.2.1 rRes.1 hlt' ⟨s(u, v), huv⟩).2
  have hsymm : ∀ u v,
      liftedColorNat algRes bi.1 rRes.2.1 rRes.1 u v =
      liftedColorNat algRes bi.1 rRes.2.1 rRes.1 v u := fun u v ↦
    liftedColorNat_symm algRes bi.1 rRes.2.1 rRes.1 u v
  have hrc_lifted : ∀ hlt : (∀ u v, G.Adj u v →
        liftedColorNat algRes bi.1 rRes.2.1 rRes.1 u v < rRes.2.1 + algRes.bridges.length),
      G.IsRainbowConnectedColoring (inducedSymEdgeLabeling G (rRes.2.1 + algRes.bridges.length)
        (fun u v ↦ liftedColorNat algRes bi.1 rRes.2.1 rRes.1 u v) hlt) := by
    intro hlt
    have hcast : rRes.2.1 + bridgeCount G = rRes.2.1 + algRes.bridges.length := by rw [hbr_len]
    have hcomp : inducedSymEdgeLabeling G (rRes.2.1 + algRes.bridges.length)
          (fun u v ↦ liftedColorNat algRes bi.1 rRes.2.1 rRes.1 u v) hlt =
        (liftedEdgeLabeling hA rRes.2.1 rRes.1 hlt').compRight (Fin.cast hcast) := by
      funext ⟨s, hs⟩
      induction s using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := hs
      apply Fin.ext
      rw [EdgeLabeling.compRight_apply, Fin.val_cast, inducedSymEdgeLabeling_apply _ _ _ hlt huv,
        liftedEdgeLabeling_apply hA rRes.2.1 rRes.1 hlt' huv]
      split_ifs
      · rfl
      · exact liftedColorNat_symm algRes bi.1 rRes.2.1 rRes.1 v u
    rw [hcomp]
    exact (liftedEdgeLabeling_isRainbowConnectedColoring hA rRes.2.1 rRes.1 hlt'
      hrc').compRight_of_injective (Fin.cast_injective hcast)
  have hstp_lift : liftedColoringSteps A ≤ 5 * n + 4 * M := liftedColoring_steps_le hA
  have hnb_le : algRes.numBlocks ≤ n := contractBridgesAlg_numBlocks_le A
  have hsum_le : ∑ c : Fin algRes.numBlocks, (algRes.graph.adj c).length ≤ M :=
    contractBridgesAlg_sum_adj_le A
  have hr_stp : rRes.2.2 ≤ 5 * n * M := by
    calc
      rRes.2.2 ≤ 5 * algRes.numBlocks * ∑ c, (algRes.graph.adj c).length := hrspec.2.2.2.2.2
      _ ≤ 5 * n * M := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hnb_le) hsum_le
  have hstp_uncond : liftedColoringSteps A + rRes.2.2 ≤ 5 * n * M + 5 * n + 4 * M := by omega
  refine ⟨hcol_le, hlt_lifted, hsymm, hrc_lifted, hratio, hstp_uncond, fun hn2 ↦ ?_⟩
  have hnM : n ≤ M := sum_adj_length_ge_two_le hA hG hn2
  nlinarith

/-- Witness corollary: `genRadApproxColoring` constructively certifies
`G.IsKRainbowConnected (G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G)`. -/
theorem genRadApproxColoring_isKRainbowConnected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hG : G.Connected) (hn : 0 < n) :
    G.IsKRainbowConnected (G.radius.toNat * (G.radius.toNat + 2) + bridgeCount G) := by
  have hspec := genRadApproxColoring_spec hA hG hn
  have hrc := hspec.2.2.2.1 hspec.2.1
  have hk : G.IsKRainbowConnected (genRadApproxColoring A hn).2.1 := by
    simpa using hrc.isKRainbowConnected
  exact hk.mono hspec.1

/-- Computable $(d + 3)$-factor $O(dm)$-time rainbow-coloring algorithm for general connected
graphs (Section 3.2), returning `(colTable, colorBudget, totalSteps)`. -/
@[expose]
def genDiamApproxColoring {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    (Fin n → Fin n → ℕ) × ℕ × ℕ :=
  let res := contractBridgesAlg A
  let dRes := diamApproxColoring res.graph (contractBridgesAlg_one_le_numBlocks A hn)
  let bi := assignBridgeIndices res.tin res.bridges
  (fun u v ↦ liftedColorNat res bi.1 dRes.2.1 dRes.1 u v,
    dRes.2.1 + res.bridges.length,
    liftedColoringSteps A + dRes.2.2)

/-- Definitional expansion of `genDiamApproxColoring`. -/
lemma genDiamApproxColoring_def {n : ℕ} (A : AdjListGraph n) (hn : 0 < n) :
    genDiamApproxColoring A hn =
      let res := contractBridgesAlg A
      let dRes := diamApproxColoring res.graph (contractBridgesAlg_one_le_numBlocks A hn)
      let bi := assignBridgeIndices res.tin res.bridges
      (fun u v ↦ liftedColorNat res bi.1 dRes.2.1 dRes.1 u v,
        dRes.2.1 + res.bridges.length,
        liftedColoringSteps A + dRes.2.2) := rfl

/-- Full correctness, $(d + 3)$-approximation ratio, and $O(dm)$ step complexity specification for
`genDiamApproxColoring` (Section 3.2). -/
theorem genDiamApproxColoring_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (hn : 0 < n) :
    let res := genDiamApproxColoring A hn
    let M := ∑ v : Fin n, (A.adj v).length
    res.2.1 ≤ G.diam * (G.diam + 2) + bridgeCount G ∧
    (∀ u v, G.Adj u v → res.1 u v < res.2.1) ∧
    (∀ u v, res.1 u v = res.1 v u) ∧
    (∀ hlt : (∀ u v, G.Adj u v → res.1 u v < res.2.1),
      G.IsRainbowConnectedColoring (inducedSymEdgeLabeling G res.2.1 res.1 hlt)) ∧
    res.2.1 ≤ (G.diam + 3) * G.rainbowConnectionNumber.toNat ∧
    res.2.2 ≤ 6 * G.diam * M + 5 * n + 4 * M ∧
    (2 ≤ n → res.2.2 ≤ 15 * G.diam * M) := by
  rw [genDiamApproxColoring_def]
  dsimp only
  set algRes := contractBridgesAlg A
  set G' := contractedSimpleGraph algRes.compOf G
  set dRes := diamApproxColoring algRes.graph (contractBridgesAlg_one_le_numBlocks A hn)
  set bi := assignBridgeIndices algRes.tin algRes.bridges
  set M := ∑ v : Fin n, (A.adj v).length
  have hrep' : algRes.graph.Represents G' := contractBridgesAlg_represents hA
  have hbr' : IsBridgeless G' := contractBridgesAlg_isBridgeless hG hA
  have hdspec := diamApproxColoring_spec hrep' hbr' (contractBridgesAlg_one_le_numBlocks A hn)
  dsimp only at hdspec
  have hdiam_le : G'.diam ≤ G.diam := contractBridgesAlg_diam_le hG hA
  have hbr_len : algRes.bridges.length = bridgeCount G :=
    contractBridgesAlg_bridges_length_eq hA
  have hcol_le : dRes.2.1 + algRes.bridges.length ≤ G.diam * (G.diam + 2) + bridgeCount G := by
    rw [hbr_len]
    have h1 : dRes.2.1 ≤ G'.diam * (G'.diam + 2) := hdspec.1
    have h2 : G'.diam * (G'.diam + 2) ≤ G.diam * (G.diam + 2) :=
      Nat.mul_le_mul hdiam_le (Nat.add_le_add_right hdiam_le 2)
    omega
  have hratio : dRes.2.1 + algRes.bridges.length ≤
      (G.diam + 3) * G.rainbowConnectionNumber.toNat :=
    hcol_le.trans (Connected.diam_mul_add_two_add_bridgeCount_le_diam_add_three_mul hG)
  have hlt_lifted : ∀ u v, G.Adj u v →
      liftedColorNat algRes bi.1 dRes.2.1 dRes.1 u v < dRes.2.1 + algRes.bridges.length := by
    intro u v huv
    rw [hbr_len, ← liftedEdgeLabeling_apply hA dRes.2.1 dRes.1 hdspec.2.1 huv]
    exact (liftedEdgeLabeling hA dRes.2.1 dRes.1 hdspec.2.1 ⟨s(u, v), huv⟩).2
  have hsymm : ∀ u v,
      liftedColorNat algRes bi.1 dRes.2.1 dRes.1 u v =
      liftedColorNat algRes bi.1 dRes.2.1 dRes.1 v u := fun u v ↦
    liftedColorNat_symm algRes bi.1 dRes.2.1 dRes.1 u v
  have hrc_lifted : ∀ hlt : (∀ u v, G.Adj u v →
        liftedColorNat algRes bi.1 dRes.2.1 dRes.1 u v < dRes.2.1 + algRes.bridges.length),
      G.IsRainbowConnectedColoring (inducedSymEdgeLabeling G (dRes.2.1 + algRes.bridges.length)
        (fun u v ↦ liftedColorNat algRes bi.1 dRes.2.1 dRes.1 u v) hlt) := by
    intro hlt
    have hcast : dRes.2.1 + bridgeCount G = dRes.2.1 + algRes.bridges.length := by rw [hbr_len]
    have hcomp : inducedSymEdgeLabeling G (dRes.2.1 + algRes.bridges.length)
          (fun u v ↦ liftedColorNat algRes bi.1 dRes.2.1 dRes.1 u v) hlt =
        (liftedEdgeLabeling hA dRes.2.1 dRes.1 hdspec.2.1).compRight (Fin.cast hcast) := by
      funext ⟨s, hs⟩
      induction s using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := hs
      apply Fin.ext
      rw [EdgeLabeling.compRight_apply, Fin.val_cast, inducedSymEdgeLabeling_apply _ _ _ hlt huv,
        liftedEdgeLabeling_apply hA dRes.2.1 dRes.1 hdspec.2.1 huv]
      split_ifs
      · rfl
      · exact liftedColorNat_symm algRes bi.1 dRes.2.1 dRes.1 v u
    rw [hcomp]
    exact (liftedEdgeLabeling_isRainbowConnectedColoring hA dRes.2.1 dRes.1 hdspec.2.1
      (hdspec.2.2.2.1 hdspec.2.1)).compRight_of_injective (Fin.cast_injective hcast)
  have hstp_lift : liftedColoringSteps A ≤ 5 * n + 4 * M := liftedColoring_steps_le hA
  have hsum_le : ∑ c : Fin algRes.numBlocks, (algRes.graph.adj c).length ≤ M :=
    contractBridgesAlg_sum_adj_le A
  have hd_stp : dRes.2.2 ≤ 6 * G.diam * M := by
    calc
      dRes.2.2 ≤ 6 * G'.diam * ∑ c, (algRes.graph.adj c).length := hdspec.2.2.2.2.2
      _ ≤ 6 * G.diam * M := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hdiam_le) hsum_le
  have hstp_uncond : liftedColoringSteps A + dRes.2.2 ≤ 6 * G.diam * M + 5 * n + 4 * M := by
    omega
  refine ⟨hcol_le, hlt_lifted, hsymm, hrc_lifted, hratio, hstp_uncond, fun hn2 ↦ ?_⟩
  have hnM : n ≤ M := sum_adj_length_ge_two_le hA hG hn2
  have hdiam_pos : 1 ≤ G.diam := one_le_diam_of_connected_two_le hG hn2
  nlinarith

/-- Witness corollary: `genDiamApproxColoring` constructively certifies
`G.IsKRainbowConnected (G.diam * (G.diam + 2) + bridgeCount G)`. -/
theorem genDiamApproxColoring_isKRainbowConnected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hG : G.Connected) (hn : 0 < n) :
    G.IsKRainbowConnected (G.diam * (G.diam + 2) + bridgeCount G) := by
  have hspec := genDiamApproxColoring_spec hA hG hn
  have hrc := hspec.2.2.2.1 hspec.2.1
  have hk : G.IsKRainbowConnected (genDiamApproxColoring A hn).2.1 := by
    simpa using hrc.isKRainbowConnected
  exact hk.mono hspec.1

end GeneralApproxAlgorithms

/-! ### 3. Introductory Benchmark Identities and Spanning-Tree Bound -/

section IntroductoryBenchmarks

/-- Specialization to `starGraph (0 : Fin (n + 1))` for `1 ≤ n`: `K_{1, n}` has radius `1`. -/
theorem rad_starGraph_fin {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (0 : Fin (n + 1))).radius.toNat = 1 :=
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  (isStar_starGraph (0 : Fin (n + 1))).toNat_radius_eq_one

/-- For every finite tree `T`, `T.rainbowConnectionNumber = T.edgeSet.ncard`. -/
theorem IsTree.rainbowConnectionNumber_eq_ncard_edgeSet {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) :
    T.rainbowConnectionNumber = (T.edgeSet.ncard : ℕ∞) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm hT.connected.rainbowConnectionNumber_le_ncard_edgeSet ?_
  have hbc : bridgeCount T = T.edgeSet.ncard := by
    rw [bridgeCount_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Set.ncard_def]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isAcyclic_iff_forall_isBridge.mp hT.isAcyclic h⟩⟩
  simpa [hbc] using bridgeCount_le_rainbowConnectionNumber hT.connected

/-- For every finite tree `T`, `T.rainbowConnectionNumber = Nat.card V - 1`. -/
theorem IsTree.rainbowConnectionNumber_eq_card_sub_one {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) :
    T.rainbowConnectionNumber = ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  have hcard := hT.ncard_edgeSet_add_one
  rw [IsTree.rainbowConnectionNumber_eq_ncard_edgeSet hT]
  have heq : T.edgeSet.ncard = Nat.card V - 1 := by omega
  rw [heq]

/-- For every `n : ℕ`, `(pathGraph n).rainbowConnectionNumber = n - 1`. -/
theorem rainbowConnectionNumber_pathGraph (n : ℕ) :
    (pathGraph n).rainbowConnectionNumber = ((n - 1 : ℕ) : ℕ∞) := by
  cases n with
  | zero =>
    have : Subsingleton (Fin 0) := inferInstance
    simp [rainbowConnectionNumber_eq_zero_of_subsingleton]
  | succ k =>
    have htree : (pathGraph (k + 1)).IsTree := isTree_pathGraph_add_one k
    simpa [Nat.card_eq_fintype_card] using IsTree.rainbowConnectionNumber_eq_card_sub_one htree

/-- Spanning-tree upper bound: for every finite connected graph `G`,
`G.rainbowConnectionNumber ≤ Nat.card V - 1`. -/
theorem Connected.rainbowConnectionNumber_le_natCard_sub_one {V : Type*} {G : SimpleGraph V}
    [Finite V] (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (rainbowConnectionNumber_anti hTG).trans
    (IsTree.rainbowConnectionNumber_eq_card_sub_one hT).le

/-- `Fintype` form of the spanning-tree upper bound:
`G.rainbowConnectionNumber ≤ Fintype.card V - 1`. -/
theorem Connected.rainbowConnectionNumber_le_card_sub_one {V : Type*} {G : SimpleGraph V}
    [Fintype V] (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  simpa [Nat.card_eq_fintype_card] using Connected.rainbowConnectionNumber_le_natCard_sub_one hG

end IntroductoryBenchmarks

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Computable adjacency-list representation of `triangleBridgeGraph` (two triangles joined by a
single bridge `s(2, 3)`). -/
@[expose] def triangleBridgeGraphAdjList : AdjListGraph 6 where
  adj
    | 0 => [1, 2]
    | 1 => [0, 2]
    | 2 => [0, 1, 3]
    | 3 => [2, 4, 5]
    | 4 => [3, 5]
    | 5 => [3, 4]

/-- Definitional expansion of `triangleBridgeGraphAdjList`. -/
lemma triangleBridgeGraphAdjList_def :
    triangleBridgeGraphAdjList =
      ⟨fun v ↦ match v with
        | 0 => [1, 2]
        | 1 => [0, 2]
        | 2 => [0, 1, 3]
        | 3 => [2, 4, 5]
        | 4 => [3, 5]
        | 5 => [3, 4]⟩ := rfl

private local instance instDecidableRelTriangleBridgeGraphAdjWitness :
    DecidableRel triangleBridgeGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ triangleBridgeGraph_adj

/-- `triangleBridgeGraphAdjList` represents `triangleBridgeGraph`. -/
theorem triangleBridgeGraphAdjList_represents :
    triangleBridgeGraphAdjList.Represents triangleBridgeGraph := by
  intro u; constructor
  · fin_cases u <;> decide
  · intro v; fin_cases u <;> fin_cases v <;> decide

/-- Concrete witness instantiating both `genRadApproxColoring_spec` and
`genDiamApproxColoring_spec` on `triangleBridgeGraph`
(`radius.toNat = 2`, `diam = 3`, `bridgeCount = 1`). -/
theorem generalApprox_triangleBridgeGraph_witness :
    let rRes := genRadApproxColoring triangleBridgeGraphAdjList (by decide)
    let dRes := genDiamApproxColoring triangleBridgeGraphAdjList (by decide)
    rRes.2.1 ≤ 9 ∧
    dRes.2.1 ≤ 16 ∧
    rRes.2.2 ≤ 840 ∧
    dRes.2.2 ≤ 2520 ∧
    triangleBridgeGraph.IsKRainbowConnected 9 := by
  obtain ⟨hrad, hdiam, hbc, _, _, _, _, _⟩ := triangleBridgeGraph_metric_and_rainbow_witness
  have hrep := triangleBridgeGraphAdjList_represents
  have hr := genRadApproxColoring_spec hrep connected_triangleBridgeGraph (by decide)
  have hd := genDiamApproxColoring_spec hrep connected_triangleBridgeGraph (by decide)
  have hsum : ∑ v : Fin 6, (triangleBridgeGraphAdjList.adj v).length = 14 := by decide
  have hkr := genRadApproxColoring_isKRainbowConnected hrep connected_triangleBridgeGraph
    (by decide)
  rw [hrad, hbc] at hkr
  refine ⟨?_, ?_, ?_, ?_, hkr⟩
  · exact hr.1.trans (by rw [hrad, hbc])
  · exact hd.1.trans (by rw [hdiam, hbc])
  · exact (hr.2.2.2.2.2.2 (by decide)).trans (by rw [hsum])
  · exact (hd.2.2.2.2.2.2 (by decide)).trans (by rw [hdiam, hsum]; decide)

/-- Concrete tree witness instantiating `genRadApproxColoring_spec` and
`genDiamApproxColoring_spec` on `pathGraphAdjList 4` (`bridgeCount = 3`, optimal budget `3`). -/
theorem generalApprox_pathGraph_four_witness :
    let rRes := genRadApproxColoring (pathGraphAdjList 4) (by decide)
    let dRes := genDiamApproxColoring (pathGraphAdjList 4) (by decide)
    (pathGraph 4).rainbowConnectionNumber = 3 ∧
    rRes.2.1 ≤ 11 ∧
    dRes.2.1 ≤ 18 ∧
    (pathGraph 4).IsKRainbowConnected rRes.2.1 ∧
    (pathGraph 4).IsKRainbowConnected dRes.2.1 := by
  have hrep := represents_pathGraphAdjList 4
  have hconn := connected_pathGraph_add_one 3
  have hhr := genRadApproxColoring_spec hrep hconn (by decide)
  have hhd := genDiamApproxColoring_spec hrep hconn (by decide)
  have hrad_le : (pathGraph 4).radius.toNat ≤ 2 := (toNat_radius_pathGraph (n := 4) (by decide)).le
  have hdiam_le : (pathGraph 4).diam ≤ 3 := by
    have hed : (pathGraph 4).ediam ≤ 3 := by
      rw [ediam_le_iff]; intro u v
      obtain ⟨p, hp⟩ := (hconn u v).exists_isPath
      have hcard : p.support.length ≤ 4 := by simpa using hp.support_nodup.length_le_card
      rw [Walk.length_support] at hcard
      have hlen : p.length ≤ 3 := by omega
      exact p.edist_le.trans (by exact_mod_cast hlen)
    exact ENat.toNat_le_of_le_natCast hed
  refine ⟨rainbowConnectionNumber_pathGraph 4, ?_, ?_, ?_, ?_⟩
  · have := hhr.1; rw [bridgeCount_pathGraph_four] at this
    calc (genRadApproxColoring (pathGraphAdjList 4) (by decide)).2.1
        ≤ (pathGraph 4).radius.toNat * ((pathGraph 4).radius.toNat + 2) + 3 := this
      _ ≤ 2 * (2 + 2) + 3 := Nat.add_le_add_right (Nat.mul_le_mul hrad_le (by omega)) 3
  · have := hhd.1; rw [bridgeCount_pathGraph_four] at this
    calc (genDiamApproxColoring (pathGraphAdjList 4) (by decide)).2.1
        ≤ (pathGraph 4).diam * ((pathGraph 4).diam + 2) + 3 := this
      _ ≤ 3 * (3 + 2) + 3 := Nat.add_le_add_right (Nat.mul_le_mul hdiam_le (by omega)) 3
  · simpa using (hhr.2.2.2.1 hhr.2.1).isKRainbowConnected
  · simpa using (hhd.2.2.2.1 hhd.2.1).isKRainbowConnected

/-- Concrete bridgeless witness instantiating `genRadApproxColoring_spec` and
`genDiamApproxColoring_spec` on `cycleFiveAdjList` (`cycleGraph 5`). -/
theorem generalApprox_cycleGraph_five_witness :
    let rRes := genRadApproxColoring cycleFiveAdjList (by decide)
    let dRes := genDiamApproxColoring cycleFiveAdjList (by decide)
    (cycleGraph 5).IsKRainbowConnected rRes.2.1 ∧
    (cycleGraph 5).IsKRainbowConnected dRes.2.1 ∧
    rRes.2.2 ≤ 500 ∧
    dRes.2.2 ≤ 300 := by
  have hbr : IsBridgeless (cycleGraph 5) := by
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
    have hc5 : c5.IsCycle := ⟨⟨⟨by simp [c5]⟩, fun h ↦ by simp [c5] at h⟩, by simp [c5]⟩
    have hmem : s(u, v) ∈ c5.edges := by
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | simp [c5]
    exact hb.notMem_edges_of_isCycle hc5 hmem
  have hdiam_le : (cycleGraph 5).diam ≤ 2 := by
    have hed : (cycleGraph 5).ediam ≤ 2 := by
      rw [ediam_le_iff]; intro u v
      have hcases : u = v ∨ (cycleGraph 5).Adj u v ∨
          ∃ w, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by revert u v; decide
      rcases hcases with rfl | h1 | ⟨w, h1, h2⟩
      · simp
      · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by decide)
      · exact (Walk.cons h1 h2.toWalk).edist_le.trans (by simp)
    exact ENat.toNat_le_of_le_natCast hed
  have hrep := cycleFiveAdjList_represents
  have hr := genRadApproxColoring_spec hrep hbr.connected (by decide)
  have hd := genDiamApproxColoring_spec hrep hbr.connected (by decide)
  have hsum : ∑ v : Fin 5, (cycleFiveAdjList.adj v).length = 10 := by decide
  refine ⟨by simpa using (hr.2.2.2.1 hr.2.1).isKRainbowConnected,
    by simpa using (hd.2.2.2.1 hd.2.1).isKRainbowConnected,
    (hr.2.2.2.2.2.2 (by decide)).trans (by rw [hsum]), ?_⟩
  have := (hd.2.2.2.2.2.2 (by decide)).trans (by rw [hsum])
  nlinarith

/-- Concrete star-graph witness matching the introduction example `K_{1,3}`: radius `1` and
rainbow connection number `3`. -/
theorem intro_starGraph_four_witness :
    (starGraph (0 : Fin 4)).radius.toNat = 1 ∧
      (starGraph (0 : Fin 4)).rainbowConnectionNumber = 3 :=
  ⟨rad_starGraph_fin (by decide), rainbowConnectionNumber_starGraph_fin_four⟩

end Witnesses

end Papers.arxiv_1011_0620
