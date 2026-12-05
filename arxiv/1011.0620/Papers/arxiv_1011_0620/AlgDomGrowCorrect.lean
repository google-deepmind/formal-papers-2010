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

public import Papers.arxiv_1011_0620.AlgDomGrowSpec

import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Correctness of Algorithm 1

This module completes the formal verification of Algorithm 1 from
Section 3 of Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and
Radius* (`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`), on top of
`Papers.arxiv_1011_0620.AlgDomGrowSpec`:

1. **Neighborhood capture and step domination (`algDomGrow_stepNeighborSet_subset_dNext`,
   `algDomGrow_isConnectedStepDominating`)**:
   - Proves via `SimpleGraph.IsBridgeCut` that in any bridgeless graph `G`, every vertex in
     `G.stepNeighborSet 1 Dk` belongs to `(algDomGrow A Dk).dNext`, yielding a connected
     `(k - 1)`-step dominating set for `1 ≤ k`.
2. **Ear-length bound and $4$-case rainbow connectivity (`algDomGrow_isRainbowConnectedColoring`)**:
   - Bounds each evenly colored ear in `(algDomGrow A Dk).dNext \ Dk` by `2 * k + 1` using
     `algDomGrow_depth_eq_edist` and `G.IsStepDominatingSet`, and proves that
     `algDomGrowLabeling` is a rainbow-connected `Fin (c₀ + (2 * k + 1))`-coloring of
     `G.induce (algDomGrow A Dk).dNext`.
3. **Full combined table specification (`algDomGrow_full_spec`)**:
   - Combines `algDomGrow` and `algDomGrowCombineTable` in at most
     `4 * ∑ v, (A.adj v).length + 1` steps, matching `algDomGrowLabeling` on every edge of
     `G.induce dNext`.
4. **Concrete witness (`algDomGrow_cycleGraph_five_witness`)**:
   - Evaluates one growth step of Algorithm 1 from `{0}` on `C₅` (`dNext = Finset.univ`,
     `(cycleGraph 5).IsConnectedStepDominatingSet 1`, verified rainbow-connected `Fin 5`-coloring).

## Main declarations

- `algDomGrow_stepNeighborSet_subset_dNext`, `algDomGrow_isConnectedStepDominating`
- `algDomGrow_isRainbowConnectedColoring`, `algDomGrow_full_spec`
- `cycleFiveAdjList`, `cycleFiveAdjList_def`, `cycleFiveAdjList_represents`,
  `algDomGrow_cycleGraph_five_witness`

## Source correspondence

Corresponds to `main.tex` (Section 3.1.2 and Algorithm 1).
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Neighborhood Capture and Step Domination -/

section DominationCorrectness

/-- In a bridgeless graph `G`, Algorithm 1 captures the entire unit-distance neighborhood
`G.stepNeighborSet 1 Dk` inside `(algDomGrow A Dk).dNext`. -/
theorem algDomGrow_stepNeighborSet_subset_dNext {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hbr : IsBridgeless G)
    {Dk : Finset (Fin n)} (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) :
    G.stepNeighborSet 1 (Dk : Set (Fin n)) ⊆ ((algDomGrow A Dk).dNext : Set (Fin n)) := by
  intro v₁ hv1
  by_contra hv1_not_dNext
  have hv1_ed : G.edistToSet v₁ (Dk : Set (Fin n)) = 1 := mem_stepNeighborSet.mp hv1
  rw [stepNeighborSet_one, Set.mem_sdiff, mem_setNeighborSet] at hv1
  obtain ⟨⟨v₀, hv0_dk, hv10⟩, hv1_not_dk⟩ := hv1
  set res := algDomGrow A Dk
  have hvis : v₁ ∈ Dk ∨ (res.foot v₁).isSome :=
    algDomGrow_visited_of_adj hA Dk (.inl hv0_dk) hv10
  obtain ⟨⟨v₁', v₀'⟩, hfv1⟩ :=
    Option.isSome_iff_exists.mp (hvis.resolve_left hv1_not_dk)
  have hed : G.edistToSet v₁ (Dk : Set (Fin n)) = (res.depth v₁ : ℕ∞) :=
    algDomGrow_depth_eq_edist hA Dk (.inr (by rw [hfv1]; rfl))
  have hd1 : res.depth v₁ = 1 := by
    rw [hv1_ed] at hed
    exact_mod_cast hed.symm
  have hspec := algDomGrow_foot_spec hA Dk hfv1
  obtain rfl : v₁ = v₁' := hspec.2.2.2.2.2.2.2.2 hd1
  have hv0'_dk : v₀' ∈ Dk := hspec.2.1
  have hadj01 : G.Adj v₀' v₁ := hspec.2.2.2.1
  let S : Set (Fin n) := {z : Fin n | res.foot z = some (v₁, v₀')}
  have hv0'_not_S : v₀' ∉ S := fun h ↦ (algDomGrow_foot_spec hA Dk h).1 hv0'_dk
  have htr := algDomGrow_trace hA Dk
  have hnd : ((List.finRange n).filter (fun v ↦ decide (v ∈ Dk))).Nodup :=
    (List.nodup_finRange n).filter _
  have hmem : ∀ x, x ∈ (List.finRange n).filter (fun v ↦ decide (v ∈ Dk)) ↔
      decide (x ∈ Dk) = true := fun x ↦ by simp [List.mem_filter]
  have hcut : G.IsBridgeCut S v₁ v₀' := by
    refine ⟨hadj01.symm, hfv1, hv0'_not_S, fun w z hwz hwS hzS ↦ ?_⟩
    have hw_not_dk : w ∉ Dk := (algDomGrow_foot_spec hA Dk hwS).1
    have hz_vis : z ∈ Dk ∨ (res.foot z).isSome :=
      algDomGrow_visited_of_adj hA Dk (.inr (by rw [hwS]; rfl)) hwz
    have hne_foot_zw : res.foot z ≠ res.foot w := fun h ↦ hzS (h.trans hwS)
    by_cases hz_dk : z ∈ Dk
    · by_cases hpar_w : res.parent w = some z
      · have hps := htr.parent_spec hA hnd hmem hpar_w
        have hfz_none : res.foot z = none := (htr.dk_sideInfo hA hnd hmem (by simp [hz_dk])).1
        have hfw_eq := hps.2.2.2
        rw [hfz_none] at hfw_eq
        dsimp only at hfw_eq
        rw [hwS, Option.some.injEq] at hfw_eq
        exact Prod.mk.inj hfw_eq.symm
      · exfalso
        have hcap := (algDomGrow_meeting_captured hA Dk (.inl hz_dk) hwz.symm hw_not_dk
          hne_foot_zw.symm hpar_w).2 v₁ v₀' hwS
        exact hv1_not_dNext (algDomGrow_pec_dNext hA hDk_conn hcap)
    · exfalso
      have hpar_z : res.parent z ≠ some w := fun hpar_z ↦ by
        have hps := htr.parent_spec hA hnd hmem hpar_z
        have hfz_eq := hps.2.2.2
        rw [hwS] at hfz_eq
        exact hzS hfz_eq
      have hcap := (algDomGrow_meeting_captured hA Dk (.inr (by rw [hwS]; rfl)) hwz hz_dk
        hne_foot_zw hpar_z).1 hw_not_dk v₁ v₀' hwS
      exact hv1_not_dNext (algDomGrow_pec_dNext hA hDk_conn hcap)
  exact hbr.not_isBridge s(v₁, v₀') hcut.isBridge

/-- For any bridgeless graph `G` represented by `A` and any connected `k`-step dominating set
`Dk` (`1 ≤ k`), `(algDomGrow A Dk).dNext` is a connected `(k - 1)`-step dominating set containing
`Dk`. -/
theorem algDomGrow_isConnectedStepDominating {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hbr : IsBridgeless G)
    {k : ℕ} (hk : 1 ≤ k) {Dk : Finset (Fin n)}
    (hDk : G.IsConnectedStepDominatingSet k (Dk : Set (Fin n))) :
    G.IsConnectedStepDominatingSet (k - 1) ((algDomGrow A Dk).dNext : Set (Fin n)) :=
  ⟨algDomGrow_dNext_connected hA hDk.1,
    isStepDominatingSet_step_down hk hDk.2 (algDomGrow_dk_subset_dNext hA hDk.1)
      (algDomGrow_stepNeighborSet_subset_dNext hA hbr hDk.1)⟩

end DominationCorrectness

/-! ### 2. Ear-Length Budget and Rainbow Connectivity of `algDomGrowLabeling` -/

section RainbowCorrectness

private lemma encodeEarPoolColor_inj_of_budget {k : ℕ} {c₁ c₂ : ℕ ⊕ ℕ}
    (hc₁ : match c₁ with | Sum.inl a => a < k + 1 | Sum.inr b => b < k)
    (hc₂ : match c₂ with | Sum.inl a => a < k + 1 | Sum.inr b => b < k)
    (heq : encodeEarPoolColor k c₁ = encodeEarPoolColor k c₂) : c₁ = c₂ := by
  rw [encodeEarPoolColor_def, encodeEarPoolColor_def] at heq
  cases c₁ <;> cases c₂ <;> simp only [hc₁, hc₂, ↓reduceDIte] at heq
  · exact congrArg Sum.inl (Fin.mk.inj heq)
  · have := Fin.mk.inj heq; omega
  · have := Fin.mk.inj heq; omega
  · have := Fin.mk.inj heq; exact congrArg Sum.inr (by omega)

private lemma support_getVert_eq_idxOf {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support) (hxv : x ≠ v) :
    p.support.idxOf x < p.length ∧ p.getVert (p.support.idxOf x) = x := by
  have hidx_lt : p.support.idxOf x < p.support.length := List.idxOf_lt_length_iff.mpr hx
  have hle : p.support.idxOf x ≤ p.length := by rw [Walk.length_support] at hidx_lt; omega
  have hget : p.getVert (p.support.idxOf x) = x := by
    rw [p.getVert_eq_support_getElem hle]; exact List.getElem_idxOf hidx_lt
  refine ⟨?_, hget⟩
  rw [Walk.length_support] at hidx_lt
  by_contra! hge
  have heq : p.support.idxOf x = p.length := by omega
  rw [heq, Walk.getVert_length] at hget
  exact hxv hget.symm

private lemma isDEar_not_both_mem_of_two_le {V : Type*} {G : SimpleGraph V} {D : Set V}
    {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) (hlen : 2 ≤ p.length)
    {j : ℕ} (hj : j < p.length) :
    ¬ (p.getVert j ∈ D ∧ p.getVert (j + 1) ∈ D) := by
  rintro ⟨h0, h1⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact hp.notMem_of_getVert (by omega) (by omega) h1
  · exact hp.notMem_of_getVert (Nat.pos_of_ne_zero hj0) hj h0

private lemma list_map_finRange_eq {α : Type*} {n m : ℕ} (h : n = m) (f : ℕ → α) :
    (List.finRange n).map (fun l ↦ f l.1) = (List.finRange m).map (fun l ↦ f l.1) := by
  subst h; rfl

private lemma walk_edgeList_map_sym2 {V β : Type*} {G : SimpleGraph V} (f : Sym2 V → β) :
    ∀ {u v : V} (w : G.Walk u v),
      w.edgeList.map (fun e ↦ f e.1) =
        (List.finRange w.length).map (fun l ↦ f s(w.getVert l.1, w.getVert (l.1 + 1)))
  | _, _, .nil => rfl
  | _, _, .cons h q => by
    have ih := walk_edgeList_map_sym2 f q
    have hcons : ∀ i : ℕ, (Walk.cons h q).getVert (i + 1) = q.getVert i := fun _ ↦ rfl
    simp only [Walk.edgeList_cons, List.map_cons, Walk.length_cons, List.finRange_succ,
      List.map_map, Function.comp_def, Fin.val_zero, Walk.getVert_zero,
      Fin.val_succ, hcons]
    exact congrArg (_ :: ·) ih

private lemma walk_induce_edgeList_map {V β : Type*} {G : SimpleGraph V} (S : Set V)
    (f : Sym2 V → β) {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S) :
    (w.induce S hw).edgeList.map (fun e ↦ f (Sym2.map Subtype.val e.1)) =
      w.edgeList.map (fun e ↦ f e.1) := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.induce_cons, Walk.edgeList_cons, List.map_cons, Sym2.map_mk]
    exact congrArg (_ :: ·) (ih (fun z hz ↦ hw z (.tail _ hz)))

private lemma algDomGrow_ear_length_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {k : ℕ} {Dk : Finset (Fin n)}
    (hDk : G.IsConnectedStepDominatingSet k (Dk : Set (Fin n)))
    {u v : Fin n} {P : G.Walk u v} (hP_sub : ∀ x ∈ P.support, x ∈ (algDomGrow A Dk).dNext)
    {m : ℕ} (_hm : m < P.length)
    (hmlen : P.length =
      (algDomGrow A Dk).depth (P.getVert m) + 1 + (algDomGrow A Dk).depth (P.getVert (m + 1))) :
    P.length ≤ 2 * k + 1 := by
  have hdepth_le : ∀ x ∈ (algDomGrow A Dk).dNext, (algDomGrow A Dk).depth x ≤ k := fun x hx ↦ by
    have hvis := algDomGrow_dNext_visited hA hDk.1 hx
    have hed := algDomGrow_depth_eq_edist hA Dk hvis
    have hk := isStepDominatingSet_iff.mp hDk.2 x
    rw [hed] at hk
    exact_mod_cast hk
  have hm1 := hdepth_le (P.getVert m) (hP_sub _ (P.getVert_mem_support m))
  have hm2 := hdepth_le (P.getVert (m + 1)) (hP_sub _ (P.getVert_mem_support (m + 1)))
  omega

private lemma algDomGrowLabeling_map_isRainbow {n c₀ : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected)
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then baseCol u v else baseCol v u).isSome)
    {a b : Dk} {p₀ : (G.induce (Dk : Set (Fin n))).Walk a b}
    (hp₀ : p₀.IsRainbow (baseEdgeLabeling G Dk baseCol hbase)) :
    let res := algDomGrow A Dk
    let c' := algDomGrowLabeling G Dk baseCol k res.earCol
      (algDomGrow_earCol_symm hA hDk_conn) res.dNext
    let hsub : (Dk : Set (Fin n)) ⊆ (res.dNext : Set (Fin n)) :=
      algDomGrow_dk_subset_dNext hA hDk_conn
    (p₀.map (G.induceHomOfLE hsub).toHom).IsRainbow c' ∧
      ∀ col ∈ (p₀.map (G.induceHomOfLE hsub).toHom).edgeList.map (c' ·), col.1 < c₀ := by
  intro res c' hsub
  have heq : ∀ e₀ : (G.induce (Dk : Set (Fin n))).edgeSet,
      c' ((G.induceHomOfLE hsub).toHom.mapEdgeSet e₀) =
      (baseEdgeLabeling G Dk baseCol hbase e₀).castAdd (2 * k + 1) := by
    rintro ⟨e₀', he₀'⟩
    induction e₀' using Sym2.ind with | _ x y =>
    have hxy : G.Adj x.1 y.1 := he₀'
    have hc_eq : c' ((G.induceHomOfLE hsub).toHom.mapEdgeSet ⟨s(x, y), he₀'⟩) =
        algDomGrowCombinedEdge Dk baseCol k res.earCol x.1 y.1 :=
      algDomGrowLabeling_mk G Dk baseCol k res.earCol _ res.dNext (hsub x.2) (hsub y.2) hxy
    have hdk_eq := baseEdgeLabeling_mk hbase x.2 y.2 hxy
    apply Fin.ext
    rw [hc_eq, algDomGrowCombinedEdge_of_mem Dk baseCol k res.earCol x.2 y.2, ← hdk_eq]
  have hmap : (p₀.map (G.induceHomOfLE hsub).toHom).edgeList.map (c' ·) =
      (p₀.edgeList.map (baseEdgeLabeling G Dk baseCol hbase ·)).map
        (Fin.castAdd (2 * k + 1)) := by
    rw [Walk.edgeList_map, List.map_map, List.map_map]
    exact List.map_congr_left fun e₀ _ ↦ heq e₀
  have hinj : Function.Injective
      (Fin.castAdd (2 * k + 1) : Fin c₀ → Fin (c₀ + (2 * k + 1))) :=
    fun x y h ↦ Fin.ext (Fin.mk.inj h)
  refine ⟨?_, ?_⟩
  · rw [Walk.isRainbow_iff, hmap, List.nodup_map_iff hinj]
    exact Walk.isRainbow_iff.mp hp₀
  · intro col hcol
    rw [hmap, List.mem_map] at hcol
    obtain ⟨col₀, _, rfl⟩ := hcol
    exact col₀.2

private lemma algDomGrow_walk_ear_colors_eq {n c₀ : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected)
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    {u v : Fin n} {P : G.Walk u v} (hP_de : IsDEar G (Dk : Set (Fin n)) P)
    (hP_len2 : 2 ≤ P.length)
    (hP_col : ∀ j < P.length, (algDomGrow A Dk).earCol (P.getVert j) (P.getVert (j + 1)) =
      some (evenEarColor P.length j))
    {a b : Fin n} (w : G.Walk a b) (hw_sub : ∀ z ∈ w.support, z ∈ (algDomGrow A Dk).dNext)
    (f : ℕ → ℕ) (hf_lt : ∀ l < w.length, f l < P.length)
    (hf_edge : ∀ l < w.length,
      s(w.getVert l, w.getVert (l + 1)) = s(P.getVert (f l), P.getVert (f l + 1))) :
    let res := algDomGrow A Dk
    let c' := algDomGrowLabeling G Dk baseCol k res.earCol
      (algDomGrow_earCol_symm hA hDk_conn) res.dNext
    (w.induce (res.dNext : Set (Fin n)) hw_sub).edgeList.map (c' ·) =
      (List.finRange w.length).map (fun l ↦
        Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor P.length (f l.1)))) := by
  intro res c'
  have hfn : (w.induce (res.dNext : Set (Fin n)) hw_sub).edgeList.map (c' ·) =
      (w.induce (res.dNext : Set (Fin n)) hw_sub).edgeList.map (fun e ↦
        algDomGrowCombinedSym2 Dk baseCol k res.earCol
          (algDomGrow_earCol_symm hA hDk_conn) (Sym2.map Subtype.val e.1)) :=
    List.map_congr_left fun e _ ↦
      algDomGrowLabeling_apply G Dk baseCol k res.earCol (algDomGrow_earCol_symm hA hDk_conn)
        res.dNext e
  rw [hfn, walk_induce_edgeList_map (res.dNext : Set (Fin n))
    (algDomGrowCombinedSym2 Dk baseCol k res.earCol (algDomGrow_earCol_symm hA hDk_conn))
    w hw_sub]
  rw [walk_edgeList_map_sym2 _ w]
  refine List.map_congr_left fun l _ ↦ ?_
  have hll : l.1 < w.length := l.isLt
  have hfl : f l.1 < P.length := hf_lt l.1 hll
  have hnot_both := isDEar_not_both_mem_of_two_le hP_de hP_len2 hfl
  have hnot_both' : ¬ (P.getVert (f l.1) ∈ Dk ∧ P.getVert (f l.1 + 1) ∈ Dk) :=
    fun h ↦ hnot_both ⟨h.1, h.2⟩
  rw [hf_edge l.1 hll, algDomGrowCombinedSym2_mk,
    algDomGrowCombinedEdge_of_not_mem Dk baseCol k res.earCol hnot_both',
    hP_col (f l.1) hfl]

private lemma isRainbow_join_ear_dk_ear_fin {V : Type*} {G : SimpleGraph V} {D' : Set V}
    {c₀ m : ℕ} {c' : (G.induce D').EdgeLabeling (Fin (c₀ + m))}
    {x u₁ u₂ y : D'} (w₁ : (G.induce D').Walk x u₁) (w₀ : (G.induce D').Walk u₁ u₂)
    (w₂ : (G.induce D').Walk u₂ y)
    (hw₁ : w₁.IsRainbow c') (hw₀ : w₀.IsRainbow c') (hw₂ : w₂.IsRainbow c')
    (h1_ge : ∀ col ∈ w₁.edgeList.map (c' ·), c₀ ≤ col.1)
    (h0_lt : ∀ col ∈ w₀.edgeList.map (c' ·), col.1 < c₀)
    (h2_ge : ∀ col ∈ w₂.edgeList.map (c' ·), c₀ ≤ col.1)
    (h12_disj : (w₁.edgeList.map (c' ·)).Disjoint (w₂.edgeList.map (c' ·))) :
    ((w₁.append w₀).append w₂).IsRainbow c' := by
  have hdisj_ge_lt : ∀ {xs ys : List (Fin (c₀ + m))},
      (∀ col ∈ xs, c₀ ≤ col.1) → (∀ col ∈ ys, col.1 < c₀) → xs.Disjoint ys := by
    intro xs ys hx hy
    rw [List.disjoint_left]
    intro col hcx hcy
    have := hx col hcx
    have := hy col hcy
    omega
  have hw10 : (w₁.append w₀).IsRainbow c' :=
    (Walk.isRainbow_append w₁ w₀ c').mpr ⟨hw₁, hw₀, hdisj_ge_lt h1_ge h0_lt⟩
  refine (Walk.isRainbow_append (w₁.append w₀) w₂ c').mpr ⟨hw10, hw₂, ?_⟩
  rw [Walk.edgeList_append, List.map_append, List.disjoint_append_left]
  exact ⟨h12_disj, (hdisj_ge_lt h2_ge h0_lt).symm⟩

/-- Correctness of `algDomGrowLabeling`: if `baseCol` induces a rainbow-connected coloring of
`G.induce Dk` and `Dk` is a connected `k`-step dominating set, then `algDomGrowLabeling` is a
rainbow-connected `Fin (c₀ + (2 * k + 1))`-coloring of `G.induce (algDomGrow A Dk).dNext`. -/
theorem algDomGrow_isRainbowConnectedColoring {n c₀ : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {k : ℕ} {Dk : Finset (Fin n)}
    (hDk : G.IsConnectedStepDominatingSet k (Dk : Set (Fin n)))
    (baseCol : Fin n → Fin n → Option (Fin c₀))
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then baseCol u v else baseCol v u).isSome)
    (hc₀ : (G.induce (Dk : Set (Fin n))).IsRainbowConnectedColoring
      (baseEdgeLabeling G Dk baseCol hbase)) :
    let res := algDomGrow A Dk
    (G.induce (res.dNext : Set (Fin n))).IsRainbowConnectedColoring
      (algDomGrowLabeling G Dk baseCol k res.earCol
        (algDomGrow_earCol_symm hA hDk.1) res.dNext) := by
  intro res
  set c' := algDomGrowLabeling G Dk baseCol k res.earCol
    (algDomGrow_earCol_symm hA hDk.1) res.dNext
  have hsub : (Dk : Set (Fin n)) ⊆ (res.dNext : Set (Fin n)) :=
    algDomGrow_dk_subset_dNext hA hDk.1
  have henc_even_inj : ∀ {p : ℕ} (hp : p ≤ 2 * k + 1) {l₁ l₂ : ℕ} (hl₁ : l₁ < p) (hl₂ : l₂ < p),
      encodeEarPoolColor k (evenEarColor p l₁) = encodeEarPoolColor k (evenEarColor p l₂) →
      l₁ = l₂ := by
    intro p hp l₁ l₂ hl₁ hl₂ heq
    have hb₁ := evenEarColor_mem_budget hp hl₁
    have hb₂ := evenEarColor_mem_budget hp hl₂
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega] at hb₁ hb₂
    exact evenEarColor_injective p hl₁ hl₂ (encodeEarPoolColor_inj_of_budget hb₁ hb₂ heq)
  have h_dk_to_dk : ∀ a b : Dk, ∃ (w : (G.induce (res.dNext : Set (Fin n))).Walk
      ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩),
      w.IsRainbow c' ∧ ∀ col ∈ w.edgeList.map (c' ·), col.1 < c₀ := by
    intro a b
    obtain ⟨p₀, hp₀⟩ := (isRainbowConnectedColoring_iff_forall.mp hc₀) a b
    exact ⟨p₀.map (G.induceHomOfLE hsub).toHom,
      algDomGrowLabeling_map_isRainbow hA hDk.1 baseCol k hbase hp₀⟩
  have h_ear_split : ∀ {z : Fin n}, z ∈ res.dNext → z ∉ Dk →
      ∃ (u v : Fin n) (P : G.Walk u v) (i : ℕ),
        IsDEar G (Dk : Set (Fin n)) P ∧ 2 ≤ P.length ∧ P.length ≤ 2 * k + 1 ∧
        (∀ w ∈ P.support, w ∈ res.dNext) ∧
        (∀ j < P.length, res.earCol (P.getVert j) (P.getVert (j + 1)) =
          some (evenEarColor P.length j)) ∧
        0 < i ∧ i < P.length ∧ P.getVert i = z := by
    intro z hz hzDk
    obtain ⟨u, v, P, hP_de, hP_len2, hP_sub, hP_col, hzP, m, hm, hmlen⟩ :=
      algDomGrow_ear_cover hA hDk.1 hz hzDk
    have hP_len_le := algDomGrow_ear_length_le hA hDk hP_sub hm hmlen
    have hzv : z ≠ v := fun h ↦ hzDk (h ▸ hP_de.end_mem)
    have hidx := support_getVert_eq_idxOf P hzP hzv
    have hi_pos : 0 < P.support.idxOf z := by
      by_contra! hi0
      have hi_eq0 : P.support.idxOf z = 0 := by omega
      have hz0 := hidx.2
      rw [hi_eq0, Walk.getVert_zero] at hz0
      exact hzDk (hz0 ▸ hP_de.start_mem)
    exact ⟨u, v, P, P.support.idxOf z, hP_de, hP_len2, hP_len_le, hP_sub, hP_col,
      hi_pos, hidx.1, hidx.2⟩
  have h_pref_walk : ∀ {u v : Fin n} {P : G.Walk u v} {i : ℕ}
      (hP_de : IsDEar G (Dk : Set (Fin n)) P)
      (hP_len2 : 2 ≤ P.length) (hP_len_le : P.length ≤ 2 * k + 1)
      (hP_sub : ∀ w ∈ P.support, w ∈ res.dNext)
      (hP_col : ∀ j < P.length, res.earCol (P.getVert j) (P.getVert (j + 1)) =
        some (evenEarColor P.length j))
      (hi : i ≤ P.length),
      let w : (G.induce (res.dNext : Set (Fin n))).Walk ⟨u, hP_sub u P.start_mem_support⟩
          ⟨P.getVert i, hP_sub _ (P.getVert_mem_support i)⟩ :=
        (P.take i).induce (res.dNext : Set (Fin n))
          (fun z hz ↦ hP_sub z ((P.isSubwalk_take i).support_subset hz))
      w.IsRainbow c' ∧ w.edgeList.map (c' ·) = (List.finRange i).map (fun l ↦
        Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor P.length l.1))) := by
    intro u v P i hP_de hP_len2 hP_len_le hP_sub hP_col hi
    have hlen_take : (P.take i).length = i := by rw [Walk.take_length]; omega
    have heq := (algDomGrow_walk_ear_colors_eq hA hDk.1 baseCol k hP_de hP_len2 hP_col
      (P.take i) (fun z hz ↦ hP_sub z ((P.isSubwalk_take i).support_subset hz)) id
      (fun l hl ↦ by rw [hlen_take] at hl; exact hl.trans_le hi)
      (fun l hl ↦ by
        rw [hlen_take] at hl
        simp only [id, Walk.take_getVert, min_eq_right hl.le,
          min_eq_right (Nat.succ_le_of_lt hl)])).trans
      (list_map_finRange_eq hlen_take (fun l ↦
        Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor P.length l))))
    refine ⟨?_, heq⟩
    rw [Walk.isRainbow_iff, heq, List.nodup_map_iff_inj_on (List.nodup_finRange i)]
    intro l₁ _ l₂ _ hcol
    have hval := congrArg Fin.val hcol
    simp only [Fin.val_natAdd] at hval
    have hfin : encodeEarPoolColor k (evenEarColor P.length l₁.1) =
        encodeEarPoolColor k (evenEarColor P.length l₂.1) := Fin.ext (by omega)
    exact Fin.ext (henc_even_inj hP_len_le (l₁.isLt.trans_le hi) (l₂.isLt.trans_le hi) hfin)
  have h_suff_walk : ∀ {u v : Fin n} {P : G.Walk u v} {i : ℕ}
      (hP_de : IsDEar G (Dk : Set (Fin n)) P)
      (hP_len2 : 2 ≤ P.length) (hP_len_le : P.length ≤ 2 * k + 1)
      (hP_sub : ∀ w ∈ P.support, w ∈ res.dNext)
      (hP_col : ∀ j < P.length, res.earCol (P.getVert j) (P.getVert (j + 1)) =
        some (evenEarColor P.length j))
      (hi : i ≤ P.length),
      let w : (G.induce (res.dNext : Set (Fin n))).Walk
          ⟨P.getVert i, hP_sub _ (P.getVert_mem_support i)⟩
          ⟨v, hP_sub v P.end_mem_support⟩ :=
        (P.drop i).induce (res.dNext : Set (Fin n))
          (fun z hz ↦ hP_sub z ((P.isSubwalk_drop i).support_subset hz))
      w.IsRainbow c' ∧ w.edgeList.map (c' ·) = (List.finRange (P.length - i)).map (fun l ↦
        Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor P.length (i + l.1)))) := by
    intro u v P i hP_de hP_len2 hP_len_le hP_sub hP_col hi
    have hlen_drop : (P.drop i).length = P.length - i := Walk.drop_length P i
    have heq := (algDomGrow_walk_ear_colors_eq hA hDk.1 baseCol k hP_de hP_len2 hP_col
      (P.drop i) (fun z hz ↦ hP_sub z ((P.isSubwalk_drop i).support_subset hz)) (fun l ↦ i + l)
      (fun l hl ↦ by rw [hlen_drop] at hl; omega)
      (fun l _ ↦ by
        rw [Walk.drop_getVert, Walk.drop_getVert,
          show i + l + 1 = i + (l + 1) by omega])).trans
      (list_map_finRange_eq hlen_drop (fun l ↦
        Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor P.length (i + l)))))
    refine ⟨?_, heq⟩
    rw [Walk.isRainbow_iff, heq, List.nodup_map_iff_inj_on (List.nodup_finRange (P.length - i))]
    intro l₁ _ l₂ _ hcol
    have hval := congrArg Fin.val hcol
    simp only [Fin.val_natAdd] at hval
    have hfin : encodeEarPoolColor k (evenEarColor P.length (i + l₁.1)) =
        encodeEarPoolColor k (evenEarColor P.length (i + l₂.1)) := Fin.ext (by omega)
    exact Fin.ext (by
      have heqi := henc_even_inj hP_len_le (by omega) (by omega) hfin
      omega)
  have h_notDk_to_Dk : ∀ {x : Fin n} (hx : x ∈ res.dNext) (hxDk : x ∉ Dk) {y : Dk},
      ∃ w : (G.induce (res.dNext : Set (Fin n))).Walk ⟨x, hx⟩ ⟨y.1, hsub y.2⟩,
        w.IsRainbow c' := by
    intro x hx hxDk y
    obtain ⟨u, v, P, i, hP_de, hP_len2, hP_len_le, hP_sub, hP_col, _, hi_lt, hxi⟩ :=
      h_ear_split hx hxDk
    obtain ⟨hw_suff, hcols⟩ :=
      h_suff_walk hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt.le
    obtain ⟨w_dk, hw_dk, hdk_lt⟩ := h_dk_to_dk ⟨v, hP_de.end_mem⟩ y
    let w_suff := (P.drop i).induce (res.dNext : Set (Fin n))
      (fun z hz ↦ hP_sub z ((P.isSubwalk_drop i).support_subset hz))
    let w_suff' : (G.induce (res.dNext : Set (Fin n))).Walk ⟨x, hx⟩ ⟨v, hsub hP_de.end_mem⟩ :=
      w_suff.copy (by simp [hxi]) rfl
    have hw_suff' : w_suff'.IsRainbow c' := by simpa [w_suff'] using hw_suff
    have hdisj : (w_suff'.edgeList.map (c' ·)).Disjoint (w_dk.edgeList.map (c' ·)) := by
      rw [List.disjoint_left]
      intro col hcol1 hcol2
      have hcol1' : col ∈ w_suff.edgeList.map (c' ·) := by simpa [w_suff'] using hcol1
      rw [hcols] at hcol1'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcol1'
      have hlt := hdk_lt _ hcol2
      simp only [Fin.val_natAdd] at hlt
      omega
    exact ⟨w_suff'.append w_dk,
      (Walk.isRainbow_append w_suff' w_dk c').mpr ⟨hw_suff', hw_dk, hdisj⟩⟩
  have h_combo : ∀ {x y : Fin n} (hx : x ∈ res.dNext) (hy : y ∈ res.dNext)
      {u₁ v₁ : Fin n} {P : G.Walk u₁ v₁} {i : ℕ}
      (hP_de : IsDEar G (Dk : Set (Fin n)) P) (hP_len2 : 2 ≤ P.length)
      (hP_len_le : P.length ≤ 2 * k + 1) (hP_sub : ∀ w ∈ P.support, w ∈ res.dNext)
      (hP_col : ∀ j < P.length, res.earCol (P.getVert j) (P.getVert (j + 1)) =
        some (evenEarColor P.length j))
      (hi_lt : i < P.length) (hxi : P.getVert i = x)
      {u₂ v₂ : Fin n} {Q : G.Walk u₂ v₂} {j : ℕ}
      (hQ_de : IsDEar G (Dk : Set (Fin n)) Q) (hQ_len2 : 2 ≤ Q.length)
      (hQ_len_le : Q.length ≤ 2 * k + 1) (hQ_sub : ∀ w ∈ Q.support, w ∈ res.dNext)
      (hQ_col : ∀ l < Q.length, res.earCol (Q.getVert l) (Q.getVert (l + 1)) =
        some (evenEarColor Q.length l))
      (hj_lt : j < Q.length) (hyj : Q.getVert j = y),
      ((i ≤ P.length / 2 ∧ Q.length / 2 < j) ∨
        (i ≤ P.length / 2 ∧ j ≤ Q.length / 2 ∧ i ≤ j) ∨
        (P.length / 2 < i ∧ Q.length / 2 < j ∧ Q.length - j ≤ P.length - i)) →
      ∃ w : (G.induce (res.dNext : Set (Fin n))).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.IsRainbow c' := by
    intro x y hx hy u₁ v₁ P i hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi
      u₂ v₂ Q j hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj hcond
    obtain ⟨hw_pref, hcols1⟩ := h_pref_walk hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt.le
    obtain ⟨hw_suff, hcols2⟩ := h_suff_walk hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt.le
    obtain ⟨w₀, hw₀, h0_lt⟩ := h_dk_to_dk ⟨u₁, hP_de.start_mem⟩ ⟨v₂, hQ_de.end_mem⟩
    let w1_raw := (P.take i).induce (res.dNext : Set (Fin n))
      (fun z hz ↦ hP_sub z ((P.isSubwalk_take i).support_subset hz))
    let w₁ : (G.induce (res.dNext : Set (Fin n))).Walk ⟨x, hx⟩ ⟨u₁, hsub hP_de.start_mem⟩ :=
      w1_raw.reverse.copy (by simp [hxi]) rfl
    let w2_raw := (Q.drop j).induce (res.dNext : Set (Fin n))
      (fun z hz ↦ hQ_sub z ((Q.isSubwalk_drop j).support_subset hz))
    let w₂ : (G.induce (res.dNext : Set (Fin n))).Walk ⟨v₂, hsub hQ_de.end_mem⟩ ⟨y, hy⟩ :=
      w2_raw.reverse.copy rfl (by simp [hyj])
    have hw₁ : w₁.IsRainbow c' := by simpa [w₁] using hw_pref.reverse
    have hw₂ : w₂.IsRainbow c' := by simpa [w₂] using hw_suff.reverse
    have h1_mem : ∀ col ∈ w₁.edgeList.map (c' ·), ∃ l₁ : Fin i,
        col = Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor P.length l₁.1)) := by
      intro col hcol
      have hcol' : col ∈ (w1_raw.edgeList.map (c' ·)).reverse := by
        simpa [w₁, Walk.edgeList_reverse, List.map_reverse] using hcol
      rw [List.mem_reverse, hcols1] at hcol'
      obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp hcol'
      exact ⟨l₁, rfl⟩
    have h2_mem : ∀ col ∈ w₂.edgeList.map (c' ·), ∃ l₂ : Fin (Q.length - j),
        col = Fin.natAdd c₀ (encodeEarPoolColor k (evenEarColor Q.length (j + l₂.1))) := by
      intro col hcol
      have hcol' : col ∈ (w2_raw.edgeList.map (c' ·)).reverse := by
        simpa [w₂, Walk.edgeList_reverse, List.map_reverse] using hcol
      rw [List.mem_reverse, hcols2] at hcol'
      obtain ⟨l₂, _, rfl⟩ := List.mem_map.mp hcol'
      exact ⟨l₂, rfl⟩
    have h12_disj : (w₁.edgeList.map (c' ·)).Disjoint (w₂.edgeList.map (c' ·)) := by
      rw [List.disjoint_left]
      intro col hcol1 hcol2
      obtain ⟨l₁, rfl⟩ := h1_mem col hcol1
      obtain ⟨l₂, heq⟩ := h2_mem _ hcol2
      have hb₁ := evenEarColor_mem_budget hP_len_le (l₁.isLt.trans hi_lt)
      have hb₂ := evenEarColor_mem_budget hQ_len_le (by omega : j + l₂.1 < Q.length)
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega] at hb₁ hb₂
      have hval := congrArg Fin.val heq
      simp only [Fin.val_natAdd] at hval
      have hfin : encodeEarPoolColor k (evenEarColor P.length l₁.1) =
          encodeEarPoolColor k (evenEarColor Q.length (j + l₂.1)) := Fin.ext (by omega)
      have hcol_eq := encodeEarPoolColor_inj_of_budget hb₁ hb₂ hfin
      rcases hcond with ⟨hi_half, hj_half⟩ | ⟨hi_half, _, hij⟩ | ⟨hi_half, hj_half, hdiff⟩
      · rw [evenEarColor_lt (by omega : l₁.1 < (P.length + 1) / 2),
          evenEarColor_ge (by omega : (Q.length + 1) / 2 ≤ j + l₂.1)] at hcol_eq
        simp at hcol_eq
      · rw [evenEarColor_lt (by omega : l₁.1 < (P.length + 1) / 2)] at hcol_eq
        by_cases hq_in : j + l₂.1 < (Q.length + 1) / 2
        · rw [evenEarColor_lt hq_in, Sum.inl.injEq] at hcol_eq; omega
        · rw [evenEarColor_ge (by omega)] at hcol_eq; simp at hcol_eq
      · rw [evenEarColor_ge (by omega : (Q.length + 1) / 2 ≤ j + l₂.1)] at hcol_eq
        by_cases hp_in : l₁.1 < (P.length + 1) / 2
        · rw [evenEarColor_lt hp_in] at hcol_eq; simp at hcol_eq
        · rw [evenEarColor_ge (by omega), Sum.inr.injEq] at hcol_eq; omega
    exact ⟨(w₁.append w₀).append w₂, isRainbow_join_ear_dk_ear_fin w₁ w₀ w₂ hw₁ hw₀ hw₂
      (fun col hcol ↦ let ⟨_, h⟩ := h1_mem col hcol; by rw [h, Fin.val_natAdd]; omega) h0_lt
      (fun col hcol ↦ let ⟨_, h⟩ := h2_mem col hcol; by rw [h, Fin.val_natAdd]; omega) h12_disj⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩ _
  by_cases hxDk : x ∈ Dk <;> by_cases hyDk : y ∈ Dk
  · obtain ⟨w, hw, _⟩ := h_dk_to_dk ⟨x, hxDk⟩ ⟨y, hyDk⟩; exact ⟨w, hw⟩
  · obtain ⟨w, hw⟩ := h_notDk_to_Dk hy hyDk (y := ⟨x, hxDk⟩); exact ⟨w.reverse, hw.reverse⟩
  · exact h_notDk_to_Dk hx hxDk (y := ⟨y, hyDk⟩)
  · obtain ⟨u₁, v₁, P, i, hP_de, hP_len2, hP_len_le, hP_sub, hP_col, _, hi_lt, hxi⟩ :=
      h_ear_split hx hxDk
    obtain ⟨u₂, v₂, Q, j, hQ_de, hQ_len2, hQ_len_le, hQ_sub, hQ_col, _, hj_lt, hyj⟩ :=
      h_ear_split hy hyDk
    rcases le_or_gt i (P.length / 2) with hi_le | hi_gt <;>
      rcases le_or_gt j (Q.length / 2) with hj_le | hj_gt
    · rcases le_or_gt i j with hij | hji
      · exact h_combo hx hy hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi
          hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj (.inr (.inl ⟨hi_le, hj_le, hij⟩))
      · obtain ⟨w, hw⟩ := h_combo hy hx hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj
          hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi (.inr (.inl ⟨hj_le, hi_le, hji.le⟩))
        exact ⟨w.reverse, hw.reverse⟩
    · exact h_combo hx hy hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi
        hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj (.inl ⟨hi_le, hj_gt⟩)
    · obtain ⟨w, hw⟩ := h_combo hy hx hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj
        hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi (.inl ⟨hj_le, hi_gt⟩)
      exact ⟨w.reverse, hw.reverse⟩
    · rcases le_or_gt (Q.length - j) (P.length - i) with hdiff | hdiff
      · exact h_combo hx hy hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi
          hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj (.inr (.inr ⟨hi_gt, hj_gt, hdiff⟩))
      · obtain ⟨w, hw⟩ := h_combo hy hx hQ_de hQ_len2 hQ_len_le hQ_sub hQ_col hj_lt hyj
          hP_de hP_len2 hP_len_le hP_sub hP_col hi_lt hxi (.inr (.inr ⟨hj_gt, hi_gt, hdiff.le⟩))
        exact ⟨w.reverse, hw.reverse⟩

end RainbowCorrectness

/-! ### 3. Combined Algorithm 1 Specification and Concrete Witness -/

section CombinedSpec

/-- Combined correctness and $O(m)$ complexity specification of one step of Algorithm 1
(`algDomGrow` + `algDomGrowCombineTable`). -/
theorem algDomGrow_full_spec {n c₀ : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hbr : IsBridgeless G) {k : ℕ} (hk : 1 ≤ k) {Dk : Finset (Fin n)}
    (hDk : G.IsConnectedStepDominatingSet k (Dk : Set (Fin n)))
    (baseCol : Fin n → Fin n → Option (Fin c₀))
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then baseCol u v else baseCol v u).isSome)
    (hc₀ : (G.induce (Dk : Set (Fin n))).IsRainbowConnectedColoring
      (baseEdgeLabeling G Dk baseCol hbase)) :
    let res := algDomGrow A Dk
    let comb := algDomGrowCombineTable A Dk baseCol k res.earCol
    (Dk : Set (Fin n)) ⊆ (res.dNext : Set (Fin n)) ∧
    G.IsConnectedStepDominatingSet (k - 1) (res.dNext : Set (Fin n)) ∧
    (G.induce (res.dNext : Set (Fin n))).IsRainbowConnectedColoring
      (algDomGrowLabeling G Dk baseCol k res.earCol
        (algDomGrow_earCol_symm hA hDk.1) res.dNext) ∧
    (∀ u v : Fin n, (hu : u ∈ res.dNext) → (hv : v ∈ res.dNext) → (huv : G.Adj u v) →
      comb.1 u v = algDomGrowLabeling G Dk baseCol k res.earCol
        (algDomGrow_earCol_symm hA hDk.1) res.dNext ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩) ∧
    res.steps + comb.2 ≤ 4 * ∑ v : Fin n, (A.adj v).length + 1 := by
  intro res comb
  have hcomb := algDomGrow_combineTable_spec hA Dk baseCol k res.earCol
    (algDomGrow_earCol_symm hA hDk.1)
  have hsteps := algDomGrow_steps_le_of_connected hbr.connected hA Dk
  refine ⟨algDomGrow_dk_subset_dNext hA hDk.1,
    algDomGrow_isConnectedStepDominating hA hbr hk hDk,
    algDomGrow_isRainbowConnectedColoring hA hDk baseCol hbase hc₀,
    fun u v hu hv huv ↦ ?_, by dsimp only [res, comb] at *; omega⟩
  rw [algDomGrowLabeling_mk G Dk baseCol k res.earCol _ res.dNext hu hv huv]
  exact hcomb.1 u v huv

private lemma algDomGrow_full_coloring_of_dNext_univ {n c₀ : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hbr : IsBridgeless G)
    {k : ℕ} (hk : 1 ≤ k) {Dk : Finset (Fin n)}
    (hDk : G.IsConnectedStepDominatingSet k (Dk : Set (Fin n)))
    (baseCol : Fin n → Fin n → Option (Fin c₀))
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then baseCol u v else baseCol v u).isSome)
    (hc₀ : (G.induce (Dk : Set (Fin n))).IsRainbowConnectedColoring
      (baseEdgeLabeling G Dk baseCol hbase))
    (hd_univ : (algDomGrow A Dk).dNext = Finset.univ) :
    let res := algDomGrow A Dk
    let comb := algDomGrowCombineTable A Dk baseCol k res.earCol
    res.dNext = Finset.univ ∧
    G.IsConnectedStepDominatingSet (k - 1) (res.dNext : Set (Fin n)) ∧
    res.steps + comb.2 ≤ 4 * ∑ v : Fin n, (A.adj v).length + 1 ∧
    G.IsRainbowConnectedColoring
      (EdgeLabeling.ofSym2 G (fun e ↦
        Sym2.lift ⟨fun u v ↦ if u ≤ v then comb.1 u v else comb.1 v u, fun u v ↦ by
          rcases lt_trichotomy u v with h | rfl | h
          · simp [h.le, not_le_of_gt h]
          · simp
          · simp [h.le, not_le_of_gt h]⟩ e)) := by
  intro res comb
  have hfull := algDomGrow_full_spec hA hbr hk hDk baseCol hbase hc₀
  refine ⟨hd_univ, hfull.2.1, hfull.2.2.2.2, fun x y hne ↦ ?_⟩
  have hx : x ∈ res.dNext := hd_univ ▸ Finset.mem_univ x
  have hy : y ∈ res.dNext := hd_univ ▸ Finset.mem_univ y
  obtain ⟨p, hp⟩ := hfull.2.2.1 (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (fun h ↦ hne (congrArg Subtype.val h))
  let cG : G.EdgeLabeling (Fin (c₀ + (2 * k + 1))) := EdgeLabeling.ofSym2 G (fun e ↦
    Sym2.lift ⟨fun u v ↦ if u ≤ v then comb.1 u v else comb.1 v u, fun u v ↦ by
      rcases lt_trichotomy u v with h | rfl | h
      · simp [h.le, not_le_of_gt h]
      · simp
      · simp [h.le, not_le_of_gt h]⟩ e)
  have hcongr : ∀ e : (G.induce (res.dNext : Set (Fin n))).edgeSet,
      cG ((Embedding.induce (res.dNext : Set (Fin n))).toHom.mapEdgeSet e) =
      algDomGrowLabeling G Dk baseCol k res.earCol
        (algDomGrow_earCol_symm hA hDk.1) res.dNext e := by
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    have huv : G.Adj u.1 v.1 := he'
    change Sym2.lift _ s(u.1, v.1) = _
    dsimp only [Sym2.lift_mk]
    split_ifs with hle
    · exact hfull.2.2.2.1 u.1 v.1 u.2 v.2 huv
    · rw [hfull.2.2.2.1 v.1 u.1 v.2 u.2 huv.symm]
      congr 1; exact Subtype.ext Sym2.eq_swap
  have hpb : algDomGrowLabeling G Dk baseCol k res.earCol
      (algDomGrow_earCol_symm hA hDk.1) res.dNext =
      cG.pullback (Embedding.induce (res.dNext : Set (Fin n))).toHom :=
    funext fun e ↦ (hcongr e).symm
  rw [hpb] at hp
  exact ⟨p.map (Embedding.induce (res.dNext : Set (Fin n))).toHom, Walk.IsRainbow.map hp⟩

/-- Computable adjacency-list representation of `cycleGraph 5`. -/
@[expose] def cycleFiveAdjList : AdjListGraph 5 where
  adj i := [⟨(i.1 + 1) % 5, by omega⟩, ⟨(i.1 + 4) % 5, by omega⟩]

/-- Definitional expansion of `cycleFiveAdjList`. -/
lemma cycleFiveAdjList_def :
    cycleFiveAdjList =
      ⟨fun i ↦ [⟨(i.1 + 1) % 5, by omega⟩, ⟨(i.1 + 4) % 5, by omega⟩]⟩ := rfl

/-- `cycleFiveAdjList` represents `cycleGraph 5`. -/
theorem cycleFiveAdjList_represents : cycleFiveAdjList.Represents (cycleGraph 5) := by
  intro u; constructor
  · fin_cases u <;> decide
  · intro v; fin_cases u <;> fin_cases v <;> decide

/-- Concrete non-vacuity witness for `algDomGrow_full_spec` on `cycleGraph 5` from `Dk = {0}`
(`k = 2`), verifying neighborhood capture, `1`-step domination, full rainbow connectivity of
`algDomGrowCombineTable`, and the $O(m)$ step bound. -/
theorem algDomGrow_cycleGraph_five_witness :
    let A := cycleFiveAdjList
    let Dk : Finset (Fin 5) := {0}
    let baseCol : Fin 5 → Fin 5 → Option (Fin 0) := fun _ _ ↦ none
    let res := algDomGrow A Dk
    let comb := algDomGrowCombineTable A Dk baseCol 2 res.earCol
    A.Represents (cycleGraph 5) ∧
    res.dNext = Finset.univ ∧
    (cycleGraph 5).IsConnectedStepDominatingSet 1 (res.dNext : Set (Fin 5)) ∧
    res.steps + comb.2 ≤ 4 * ∑ v : Fin 5, (A.adj v).length + 1 ∧
    (cycleGraph 5).IsRainbowConnectedColoring
      (EdgeLabeling.ofSym2 (cycleGraph 5) (fun e ↦
        Sym2.lift ⟨fun u v ↦ if u ≤ v then comb.1 u v else comb.1 v u, fun u v ↦ by
          rcases lt_trichotomy u v with h | rfl | h
          · simp [h.le, not_le_of_gt h]
          · simp
          · simp [h.le, not_le_of_gt h]⟩ e)) := by
  have hrep := cycleFiveAdjList_represents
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
    have hc5 : c5.IsCycle :=
      ⟨⟨⟨by simp [c5]⟩, fun h ↦ by simp [c5] at h⟩, by simp [c5]⟩
    have hmem : s(u, v) ∈ c5.edges := by
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | simp [c5]
    exact hb.notMem_edges_of_isCycle hc5 hmem
  have hDk := cycleGraph_five_domination_growth_witness.1
  have hDk' : (cycleGraph 5).IsConnectedStepDominatingSet 2
      (({0} : Finset (Fin 5)) : Set (Fin 5)) := by simpa using hDk
  have hbase : ∀ u v : Fin 5, u ∈ ({0} : Finset (Fin 5)) → v ∈ ({0} : Finset (Fin 5)) →
      (cycleGraph 5).Adj u v → (if u ≤ v then (none : Option (Fin 0)) else none).isSome := by
    intro u v hu hv huv
    simp only [Finset.mem_singleton] at hu hv
    subst hu hv
    exact (huv.ne rfl).elim
  have hc₀ : ((cycleGraph 5).induce
      (({0} : Finset (Fin 5)) : Set (Fin 5))).IsRainbowConnectedColoring
      (baseEdgeLabeling (cycleGraph 5) {0} (fun _ _ ↦ none) hbase) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact (hne (Subtype.ext (hu.trans hv.symm))).elim
  have hd_univ : (algDomGrow cycleFiveAdjList {0}).dNext = Finset.univ := by decide
  exact ⟨hrep, algDomGrow_full_coloring_of_dNext_univ hrep hbr (by decide) hDk'
    (fun _ _ ↦ none) hbase hc₀ hd_univ⟩

end CombinedSpec

end Papers.arxiv_1011_0620
