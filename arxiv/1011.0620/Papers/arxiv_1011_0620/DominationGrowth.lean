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

public import Papers.arxiv_1011_0620.EarColoring

import Mathlib.Data.Finset.Card

/-!
# Domination Growth Lemma for Rainbow Connection

This module formalizes Lemma 3 from Section 2 of Basavaraju, Chandran,
Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius* (`arXiv:1011.0620`, inside
`namespace Papers.arxiv_1011_0620`), on top of `Papers.arxiv_1011_0620.EarColoring`:

1. **Rainbow connection growth coloring (`IsBridgeless.exists_domination_growth_coloring`)**:
   - Consumes `exists_maximal_evenlyColored_extension` to combine a coloring `c₀` of `G.induce Dk`
     with the two-pool `evenEarColor` coloring on `D' \ Dk`, proving rainbow connectivity of
     `G.induce D'` via the $4$-case ear-joining argument using at most `min (2 * k + 1) (iso G)`
     new colors.
2. **Numerical rainbow connection growth bound (`IsBridgeless.exists_domination_growth`)**:
   - Proves that for any connected $k$-step dominating set $D^k$ ($k \ge 1$) in a finite
     bridgeless graph $G$, there exists a connected $(k - 1)$-step dominating set $D^{k-1}$ with
     `D^k ⊆ D^{k-1}` and
     `(G.induce D^{k-1}).rainbowConnectionNumber ≤`
     `(G.induce D^k).rainbowConnectionNumber + min (2 * k + 1) (iso G)`.
3. **Concrete non-vacuity witness (`cycleGraph_five_domination_growth_witness`)**:
   - Verifies one growth step from `{0}` on `cycleGraph 5`.

## Main declarations

- `IsBridgeless.exists_domination_growth_coloring`
- `IsBridgeless.exists_domination_growth`
- `cycleGraph_five_domination_growth_witness`

## Source correspondence

Corresponds to `main.tex` (Lemma 3):
- Constructive evenly-colored ear invariant and $4$-case rainbow connectivity proof:
  `IsBridgeless.exists_domination_growth_coloring`.
- Numerical rainbow connection number growth inequality: `IsBridgeless.exists_domination_growth`.
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Subgraph Coloring and Edge-List Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma support_getVert_eq_idxOf [DecidableEq V] {u v : V} (p : G.Walk u v)
    {x : V} (hx : x ∈ p.support) (hxv : x ≠ v) :
    p.support.idxOf x < p.length ∧ p.getVert (p.support.idxOf x) = x := by
  have hget : p.getVert (p.support.idxOf x) = x := by
    have hidx_lt : p.support.idxOf x < p.support.length := List.idxOf_lt_length_iff.mpr hx
    have hle : p.support.idxOf x ≤ p.length := by rw [Walk.length_support] at hidx_lt; omega
    rw [p.getVert_eq_support_getElem hle]
    exact List.getElem_idxOf hidx_lt
  have hlt : p.support.idxOf x < p.length := by
    have hidx_lt : p.support.idxOf x < p.support.length := List.idxOf_lt_length_iff.mpr hx
    rw [Walk.length_support] at hidx_lt
    by_contra! hge
    have heq : p.support.idxOf x = p.length := by omega
    rw [heq, Walk.getVert_length] at hget
    exact hxv hget.symm
  exact ⟨hlt, hget⟩

private lemma list_map_finRange_eq {α : Type*} {n m : ℕ} (h : n = m) (f : ℕ → α) :
    (List.finRange n).map (fun l ↦ f l.1) = (List.finRange m).map (fun l ↦ f l.1) := by
  subst h; rfl

private lemma walk_edgeList_map_sym2 {β : Type*} (f : Sym2 V → β) :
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

private lemma walk_induce_edgeList_map {β : Type*} (S : Set V)
    (f : Sym2 V → β) {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S) :
    (w.induce S hw).edgeList.map (fun e ↦ f (Sym2.map Subtype.val e.1)) =
      w.edgeList.map (fun e ↦ f e.1) := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.induce_cons, Walk.edgeList_cons, List.map_cons, Sym2.map_mk]
    exact congrArg (_ :: ·) (ih (fun z hz ↦ hw z (.tail _ hz)))

private lemma walk_map_induceHomOfLE_edgeList {β : Type*} {A B : Set V}
    (hAB : A ⊆ B) (f : Sym2 V → β) {u v : A} (w : (G.induce A).Walk u v) :
    (w.map (G.induceHomOfLE hAB).toHom).edgeList.map (fun e ↦ f (Sym2.map Subtype.val e.1)) =
      w.edgeList.map (fun e ↦ f (Sym2.map Subtype.val e.1)) := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.map_cons, Walk.edgeList_cons, List.map_cons]
    exact congrArg (_ :: ·) ih

private lemma isDEar_not_both_mem_of_two_le {D : Set V}
    {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) (hlen : 2 ≤ p.length)
    {j : ℕ} (hj : j < p.length) :
    ¬ (p.getVert j ∈ D ∧ p.getVert (j + 1) ∈ D) := by
  rintro ⟨h0, h1⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact hp.notMem_of_getVert (by omega) (by omega) h1
  · exact hp.notMem_of_getVert (Nat.pos_of_ne_zero hj0) hj h0

private def encNewColor (m : ℕ) (hm : 0 < m) : ℕ ⊕ ℕ → Fin m
  | Sum.inl a => if ha : a < (m + 1) / 2 then ⟨a, by omega⟩ else ⟨0, hm⟩
  | Sum.inr b => if hb : b < m / 2 then ⟨(m + 1) / 2 + b, by omega⟩ else ⟨0, hm⟩

private lemma encNewColor_inj_of_budget {m : ℕ} (hm : 0 < m) {c₁ c₂ : ℕ ⊕ ℕ}
    (hc₁ : match c₁ with | Sum.inl a => a < (m + 1) / 2 | Sum.inr b => b < m / 2)
    (hc₂ : match c₂ with | Sum.inl a => a < (m + 1) / 2 | Sum.inr b => b < m / 2)
    (heq : encNewColor m hm c₁ = encNewColor m hm c₂) : c₁ = c₂ := by
  cases c₁ with
  | inl a₁ =>
    cases c₂ with
    | inl a₂ =>
      simp only [encNewColor, hc₁, hc₂] at heq
      exact congrArg Sum.inl (Fin.mk.inj heq)
    | inr b₂ =>
      simp only [encNewColor, hc₁, hc₂] at heq
      have h := Fin.mk.inj heq
      omega
  | inr b₁ =>
    cases c₂ with
    | inl a₂ =>
      simp only [encNewColor, hc₁, hc₂] at heq
      have h := Fin.mk.inj heq
      omega
    | inr b₂ =>
      simp only [encNewColor, hc₁, hc₂] at heq
      have h := Fin.mk.inj heq
      exact congrArg Sum.inr (by omega)

private noncomputable def mapToDkEdge (G : SimpleGraph V) (Dk : Set V) :
    Sym2 V → Option (G.induce Dk).edgeSet := by
  classical
  exact fun e ↦ if he : ∃ e₀ : (G.induce Dk).edgeSet, Sym2.map Subtype.val e₀.1 = e then
    some he.choose
  else none

private lemma mapToDkEdge_induce {Dk : Set V}
    (e : (G.induce Dk).edgeSet) :
    mapToDkEdge G Dk (Sym2.map Subtype.val e.1) = some e := by
  classical
  have he : ∃ e₀ : (G.induce Dk).edgeSet, Sym2.map Subtype.val e₀.1 = Sym2.map Subtype.val e.1 :=
    ⟨e, rfl⟩
  dsimp only [mapToDkEdge]
  split_ifs
  exact congrArg some (Subtype.ext (Sym2.map.injective Subtype.val_injective he.choose_spec))

private lemma mapToDkEdge_none_of_not_both {Dk : Set V}
    {x y : V} (hnot : ¬ (x ∈ Dk ∧ y ∈ Dk)) :
    mapToDkEdge G Dk s(x, y) = none := by
  classical
  have hneg : ¬ ∃ e₀ : (G.induce Dk).edgeSet, Sym2.map Subtype.val e₀.1 = s(x, y) := by
    rintro ⟨⟨e', _⟩, he'⟩
    induction e' using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he'
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot ⟨u.2, v.2⟩
      · exact hnot ⟨v.2, u.2⟩
  dsimp only [mapToDkEdge]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hneg

private noncomputable def combinedSym2Color {α : Type*} {Dk : Set V}
    (c₀ : (G.induce Dk).EdgeLabeling α) (c_ear : Sym2 V → Option (ℕ ⊕ ℕ))
    (m : ℕ) (hm : 0 < m) (e₀ : Sym2 V) : α ⊕ Fin m :=
  match mapToDkEdge G Dk e₀ with
  | some e_dk => Sum.inl (c₀ e_dk)
  | none =>
    match c_ear e₀ with
    | some col => Sum.inr (encNewColor m hm col)
    | none => Sum.inr ⟨0, hm⟩

private lemma walk_map_isRainbow_combined {α : Type*} {Dk D' : Set V}
    (hsub : Dk ⊆ D') {c₀ : (G.induce Dk).EdgeLabeling α}
    (c_ear : Sym2 V → Option (ℕ ⊕ ℕ)) (m : ℕ) (hm : 0 < m)
    {a b : Dk} {p₀ : (G.induce Dk).Walk a b} (hp₀ : p₀.IsRainbow c₀) :
    let c' := EdgeLabeling.ofSym2 (G.induce D')
      (combinedSym2Color c₀ c_ear m hm ∘ Sym2.map Subtype.val)
    (p₀.map (G.induceHomOfLE hsub).toHom).IsRainbow c' := by
  intro c'
  rw [Walk.isRainbow_iff]
  have hmap : (p₀.map (G.induceHomOfLE hsub).toHom).edgeList.map (c' ·) =
      (p₀.edgeList.map (c₀ ·)).map Sum.inl := by
    simp only [c', EdgeLabeling.ofSym2_apply, Function.comp_def]
    rw [walk_map_induceHomOfLE_edgeList hsub (combinedSym2Color c₀ c_ear m hm), List.map_map]
    refine List.map_congr_left fun e_dk _ ↦ ?_
    simp only [Function.comp_def, combinedSym2Color, mapToDkEdge_induce]
  rw [hmap, List.nodup_map_iff Sum.inl_injective]
  exact Walk.isRainbow_iff.mp hp₀

private lemma walk_ear_colors_eq {α : Type*} {Dk D' : Set V}
    {c₀ : (G.induce Dk).EdgeLabeling α} {c_ear : Sym2 V → Option (ℕ ⊕ ℕ)}
    {m : ℕ} (hm : 0 < m) {u v : V} {p : G.Walk u v}
    (hp_even : IsEvenlyColoredDEar G Dk c_ear p) (hp_len2 : 2 ≤ p.length)
    {a b : V} (w : G.Walk a b) (hw_sub : ∀ z ∈ w.support, z ∈ D')
    (f : ℕ → ℕ) (hf_lt : ∀ l < w.length, f l < p.length)
    (hf_edge : ∀ l < w.length,
      s(w.getVert l, w.getVert (l + 1)) = s(p.getVert (f l), p.getVert (f l + 1))) :
    let c' := EdgeLabeling.ofSym2 (G.induce D')
      (combinedSym2Color c₀ c_ear m hm ∘ Sym2.map Subtype.val)
    (w.induce D' hw_sub).edgeList.map (c' ·) =
      (List.finRange w.length).map
        (fun l ↦ Sum.inr (encNewColor m hm (evenEarColor p.length (f l.1)))) := by
  intro c'
  simp only [c', EdgeLabeling.ofSym2_apply, Function.comp_def]
  rw [walk_induce_edgeList_map D' (combinedSym2Color c₀ c_ear m hm) w hw_sub,
    walk_edgeList_map_sym2 (combinedSym2Color c₀ c_ear m hm) w]
  refine List.map_congr_left fun l _ ↦ ?_
  have hll : l.1 < w.length := l.isLt
  have hfl : f l.1 < p.length := hf_lt l.1 hll
  rw [hf_edge l.1 hll]
  have hnot_both := isDEar_not_both_mem_of_two_le hp_even.1.isDEar hp_len2 hfl
  simp only [combinedSym2Color, mapToDkEdge_none_of_not_both hnot_both,
    hp_even.2 (f l.1) hfl]

private lemma isRainbow_join_ear_dk_ear {α : Type*} {D' : Set V}
    {m : ℕ} {c' : (G.induce D').EdgeLabeling (α ⊕ Fin m)}
    {x u₁ u₂ y : D'} (w₁ : (G.induce D').Walk x u₁) (w₀ : (G.induce D').Walk u₁ u₂)
    (w₂ : (G.induce D').Walk u₂ y)
    (hw₁ : w₁.IsRainbow c') (hw₀ : w₀.IsRainbow c') (hw₂ : w₂.IsRainbow c')
    (h1_inr : ∀ col ∈ w₁.edgeList.map (c' ·), ∃ b, col = Sum.inr b)
    (h0_inl : ∀ col ∈ w₀.edgeList.map (c' ·), ∃ a, col = Sum.inl a)
    (h2_inr : ∀ col ∈ w₂.edgeList.map (c' ·), ∃ b, col = Sum.inr b)
    (h12_disj : (w₁.edgeList.map (c' ·)).Disjoint (w₂.edgeList.map (c' ·))) :
    ((w₁.append w₀).append w₂).IsRainbow c' := by
  have hdisj_inr_inl : ∀ {xs ys : List (α ⊕ Fin m)},
      (∀ col ∈ xs, ∃ b, col = Sum.inr b) → (∀ col ∈ ys, ∃ a, col = Sum.inl a) →
      xs.Disjoint ys := by
    intro xs ys hx hy
    rw [List.disjoint_left]
    intro col hcx hcy
    obtain ⟨b, rfl⟩ := hx col hcx
    obtain ⟨a, heq⟩ := hy (Sum.inr b) hcy
    simp at heq
  have hw10 : (w₁.append w₀).IsRainbow c' :=
    (Walk.isRainbow_append w₁ w₀ c').mpr ⟨hw₁, hw₀, hdisj_inr_inl h1_inr h0_inl⟩
  refine (Walk.isRainbow_append (w₁.append w₀) w₂ c').mpr ⟨hw10, hw₂, ?_⟩
  rw [Walk.edgeList_append, List.map_append, List.disjoint_append_left]
  exact ⟨h12_disj, (hdisj_inr_inl h2_inr h0_inl).symm⟩

end Helpers

/-! ### 2. Domination Growth Coloring and Lemma (Lemma 3) -/

section DominationGrowth

/-- Constructive domination-growth coloring step on a finite bridgeless graph `G`:
given a connected `k`-step dominating set `Dk` (`k ≥ 1`) and a rainbow-connected `α`-coloring
`c₀` of `G.induce Dk`, produces a connected `(k - 1)`-step dominating set `D' ⊇ Dk` together
with a rainbow-connected `(α ⊕ Fin (min (2 * k + 1) (iso G)))`-coloring of `G.induce D'`. -/
theorem IsBridgeless.exists_domination_growth_coloring {V α : Type*} {G : SimpleGraph V}
    [Finite V] (hbr : IsBridgeless G) {k : ℕ} (hk : 1 ≤ k) {Dk : Set V}
    (hDk : G.IsConnectedStepDominatingSet k Dk) {c₀ : (G.induce Dk).EdgeLabeling α}
    (hc₀ : (G.induce Dk).IsRainbowConnectedColoring c₀) :
    ∃ (D' : Set V) (c' : (G.induce D').EdgeLabeling (α ⊕ Fin (min (2 * k + 1) (iso G)))),
      Dk ⊆ D' ∧ G.IsConnectedStepDominatingSet (k - 1) D' ∧
        (G.induce D').IsRainbowConnectedColoring c' := by
  classical
  by_cases hV : Subsingleton V
  · let c' : (G.induce Dk).EdgeLabeling (α ⊕ Fin (min (2 * k + 1) (iso G))) :=
      c₀.compRight Sum.inl
    refine ⟨Dk, c', le_rfl, ⟨hDk.1, isStepDominatingSet_step_down hk hDk.2 le_rfl ?_⟩,
      hc₀.compRight_of_injective Sum.inl_injective⟩
    intro x _
    obtain ⟨y, hy⟩ := hDk.nonempty
    exact (Subsingleton.elim x y).symm ▸ hy
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    have hm_pos : 0 < min (2 * k + 1) (iso G) := lt_of_lt_of_le (by decide)
      (le_min (by omega) hbr.three_le_iso)
    obtain ⟨D', cEar, hD'_sub, hN_sub, hD'_conn, heven, hbudget⟩ :=
      exists_maximal_evenlyColored_extension hbr hDk
    let m := min (2 * k + 1) (iso G)
    have hD'_step : G.IsStepDominatingSet (k - 1) D' :=
      isStepDominatingSet_step_down hk hDk.2 hD'_sub hN_sub
    let c' : (G.induce D').EdgeLabeling (α ⊕ Fin m) :=
      EdgeLabeling.ofSym2 (G.induce D')
        (combinedSym2Color c₀ cEar m hm_pos ∘ Sym2.map Subtype.val)
    have hbudget_ear : ∀ ⦃u v : V⦄ ⦃p : G.Walk u v⦄, IsEvenlyColoredDEar G Dk cEar p →
        ∀ l < p.length,
          match evenEarColor p.length l with
          | Sum.inl a => a < (m + 1) / 2
          | Sum.inr b => b < m / 2 := fun _ _ p hp l hl ↦ evenEarColor_mem_budget
      (le_min (hp.1.length_le_two_mul_add_one_of_isStepDominating hDk.2)
        (hp.1.length_le_iso_of_isBridgeless hbr)) hl
    have henc_even_inj : ∀ ⦃u v : V⦄ ⦃p : G.Walk u v⦄, IsEvenlyColoredDEar G Dk cEar p →
        ∀ l₁ l₂, l₁ < p.length → l₂ < p.length →
          encNewColor m hm_pos (evenEarColor p.length l₁) =
            encNewColor m hm_pos (evenEarColor p.length l₂) → l₁ = l₂ :=
      fun _ _ p hp l₁ l₂ hl₁ hl₂ heq ↦ evenEarColor_injective p.length hl₁ hl₂
        (encNewColor_inj_of_budget hm_pos (hbudget_ear hp l₁ hl₁) (hbudget_ear hp l₂ hl₂) heq)
    have h_dk_to_dk : ∀ (a b : Dk), ∃ (w : (G.induce D').Walk ⟨a.1, hD'_sub a.2⟩
        ⟨b.1, hD'_sub b.2⟩),
        w.IsRainbow c' ∧ ∀ col ∈ w.edgeList.map (c' ·), ∃ x, col = Sum.inl x := by
      intro a b
      obtain ⟨p₀, hp₀⟩ := (isRainbowConnectedColoring_iff_forall.mp hc₀) a b
      refine ⟨p₀.map (G.induceHomOfLE hD'_sub).toHom,
        walk_map_isRainbow_combined hD'_sub cEar m hm_pos hp₀, fun col hcol ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcol
      obtain ⟨e₀, _, heq⟩ := List.mem_map.mp (Walk.edgeList_map _ p₀ ▸ he)
      have hsym : Sym2.map Subtype.val e.1 = Sym2.map Subtype.val e₀.1 := by
        rw [← heq]
        cases e₀ with
        | mk e₀' he₀' =>
          induction e₀' using Sym2.ind with
          | _ x y => rfl
      simp only [c', EdgeLabeling.ofSym2_apply, Function.comp_def, hsym, combinedSym2Color,
        mapToDkEdge_induce]
      exact ⟨_, rfl⟩
    have h_ear_split : ∀ {z : V}, z ∈ D' → z ∉ Dk →
        ∃ (u v : V) (p : G.Walk u v) (i : ℕ),
          IsEvenlyColoredDEar G Dk cEar p ∧ (∀ w ∈ p.support, w ∈ D') ∧
            0 < i ∧ i < p.length ∧ 2 ≤ p.length ∧ p.getVert i = z := by
      intro z hz hzDk
      obtain ⟨u, v, p, hp_even, hzp, hp_sub⟩ := heven z hz hzDk
      have hp_de := hp_even.1.isDEar
      have hzv : z ≠ v := fun h ↦ hzDk (h ▸ hp_de.end_mem)
      have hidx := support_getVert_eq_idxOf p hzp hzv
      have hi_pos : 0 < p.support.idxOf z := by
        by_contra! hi0
        have hi_eq0 : p.support.idxOf z = 0 := by omega
        have hz0 := hidx.2
        rw [hi_eq0, Walk.getVert_zero] at hz0
        exact hzDk (hz0 ▸ hp_de.start_mem)
      exact ⟨u, v, p, p.support.idxOf z, hp_even, hp_sub, hi_pos, hidx.1, by omega, hidx.2⟩
    have h_pref_walk : ∀ {u v : V} {p : G.Walk u v} {i : ℕ}
        (hp_even : IsEvenlyColoredDEar G Dk cEar p)
        (hp_sub : ∀ w ∈ p.support, w ∈ D') (hp_len2 : 2 ≤ p.length) (hi : i ≤ p.length),
        let w : (G.induce D').Walk ⟨u, hp_sub u p.start_mem_support⟩
            ⟨p.getVert i, hp_sub _ (p.getVert_mem_support i)⟩ :=
          (p.take i).induce D' (fun z hz ↦ hp_sub z ((p.isSubwalk_take i).support_subset hz))
        w.IsRainbow c' ∧ w.edgeList.map (c' ·) = (List.finRange i).map
          (fun l ↦ Sum.inr (encNewColor m hm_pos (evenEarColor p.length l.1))) := by
      intro u v p i hp_even hp_sub hp_len2 hi
      have hlen_take : (p.take i).length = i := by rw [Walk.take_length]; omega
      have heq := (walk_ear_colors_eq (c₀ := c₀) (c_ear := cEar) hm_pos hp_even
        hp_len2 (p.take i) (fun z hz ↦ hp_sub z ((p.isSubwalk_take i).support_subset hz)) id
        (fun l hl ↦ by rw [hlen_take] at hl; exact hl.trans_le hi)
        (fun l hl ↦ by
          rw [hlen_take] at hl
          simp only [id, Walk.take_getVert, min_eq_right hl.le,
            min_eq_right (Nat.succ_le_of_lt hl)])).trans
        (list_map_finRange_eq hlen_take
          (fun l ↦ Sum.inr (encNewColor m hm_pos (evenEarColor p.length l))))
      refine ⟨?_, heq⟩
      rw [Walk.isRainbow_iff, heq, List.nodup_map_iff_inj_on (List.nodup_finRange i)]
      intro l₁ _ l₂ _ hcol
      exact Fin.ext (henc_even_inj hp_even l₁.1 l₂.1 (l₁.isLt.trans_le hi) (l₂.isLt.trans_le hi)
        (Sum.inr.inj hcol))
    have h_suff_walk : ∀ {u v : V} {p : G.Walk u v} {i : ℕ}
        (hp_even : IsEvenlyColoredDEar G Dk cEar p)
        (hp_sub : ∀ w ∈ p.support, w ∈ D') (hp_len2 : 2 ≤ p.length) (hi : i ≤ p.length),
        let w : (G.induce D').Walk ⟨p.getVert i, hp_sub _ (p.getVert_mem_support i)⟩
            ⟨v, hp_sub v p.end_mem_support⟩ :=
          (p.drop i).induce D' (fun z hz ↦ hp_sub z ((p.isSubwalk_drop i).support_subset hz))
        w.IsRainbow c' ∧ w.edgeList.map (c' ·) = (List.finRange (p.length - i)).map
          (fun l ↦ Sum.inr (encNewColor m hm_pos (evenEarColor p.length (i + l.1)))) := by
      intro u v p i hp_even hp_sub hp_len2 hi
      have hlen_drop : (p.drop i).length = p.length - i := Walk.drop_length p i
      have heq := (walk_ear_colors_eq (c₀ := c₀) (c_ear := cEar) hm_pos hp_even
        hp_len2 (p.drop i) (fun z hz ↦ hp_sub z ((p.isSubwalk_drop i).support_subset hz))
        (fun l ↦ i + l) (fun l hl ↦ by rw [hlen_drop] at hl; omega)
        (fun l hl ↦ by
          rw [Walk.drop_getVert, Walk.drop_getVert,
            show i + l + 1 = i + (l + 1) by omega])).trans
        (list_map_finRange_eq hlen_drop
          (fun l ↦ Sum.inr (encNewColor m hm_pos (evenEarColor p.length (i + l)))))
      refine ⟨?_, heq⟩
      rw [Walk.isRainbow_iff, heq, List.nodup_map_iff_inj_on (List.nodup_finRange (p.length - i))]
      intro l₁ _ l₂ _ hcol
      exact Fin.ext (by
        have heqi := henc_even_inj hp_even (i + l₁.1) (i + l₂.1) (by omega) (by omega)
          (Sum.inr.inj hcol)
        omega)
    have h_notDk_to_Dk : ∀ {x : V} (hx : x ∈ D') (hxDk : x ∉ Dk) {y : Dk},
        ∃ w : (G.induce D').Walk ⟨x, hx⟩ ⟨y.1, hD'_sub y.2⟩, w.IsRainbow c' := by
      intro x hx hxDk y
      obtain ⟨u, v, p, i, hp_even, hp_sub, _, hi_lt, hp_len2, hxi⟩ := h_ear_split hx hxDk
      obtain ⟨hw_suff, hcols⟩ := h_suff_walk hp_even hp_sub hp_len2 hi_lt.le
      obtain ⟨w_dk, hw_dk, hdk_inl⟩ := h_dk_to_dk ⟨v, hp_even.1.isDEar.end_mem⟩ y
      let w_suff :=
        (p.drop i).induce D' (fun z hz ↦ hp_sub z ((p.isSubwalk_drop i).support_subset hz))
      let w_suff' : (G.induce D').Walk ⟨x, hx⟩ ⟨v, hD'_sub hp_even.1.isDEar.end_mem⟩ :=
        w_suff.copy (by simp [hxi]) rfl
      have hw_suff' : w_suff'.IsRainbow c' := by simpa [w_suff'] using hw_suff
      have hdisj : (w_suff'.edgeList.map (c' ·)).Disjoint (w_dk.edgeList.map (c' ·)) := by
        rw [List.disjoint_left]
        intro col hcol1 hcol2
        have hcol1' : col ∈ w_suff.edgeList.map (c' ·) := by simpa [w_suff'] using hcol1
        rw [hcols] at hcol1'
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcol1'
        obtain ⟨_, ha⟩ := hdk_inl _ hcol2
        simp at ha
      exact ⟨w_suff'.append w_dk, (Walk.isRainbow_append w_suff' w_dk c').mpr
        ⟨hw_suff', hw_dk, hdisj⟩⟩
    have h_combo_A : ∀ {x y : V} (hx : x ∈ D') (hy : y ∈ D')
        {u₁ v₁ : V} {p : G.Walk u₁ v₁} {i : ℕ}
        (hp_even : IsEvenlyColoredDEar G Dk cEar p)
        (hp_sub : ∀ w ∈ p.support, w ∈ D') (hp_len2 : 2 ≤ p.length)
        (hi_lt : i < p.length) (hxi : p.getVert i = x)
        {u₂ v₂ : V} {q : G.Walk u₂ v₂} {j : ℕ}
        (hq_even : IsEvenlyColoredDEar G Dk cEar q)
        (hq_sub : ∀ w ∈ q.support, w ∈ D') (hq_len2 : 2 ≤ q.length)
        (hj_lt : j < q.length) (hyj : q.getVert j = y),
        ((i ≤ p.length / 2 ∧ q.length / 2 < j) ∨
          (i ≤ p.length / 2 ∧ j ≤ q.length / 2 ∧ i ≤ j) ∨
          (p.length / 2 < i ∧ q.length / 2 < j ∧ q.length - j ≤ p.length - i)) →
        ∃ w : (G.induce D').Walk ⟨x, hx⟩ ⟨y, hy⟩, w.IsRainbow c' := by
      intro x y hx hy u₁ v₁ p i hp_even hp_sub hp_len2 hi_lt hxi
        u₂ v₂ q j hq_even hq_sub hq_len2 hj_lt hyj hcond
      obtain ⟨hw_pref, hcols1⟩ := h_pref_walk hp_even hp_sub hp_len2 hi_lt.le
      obtain ⟨hw_suff, hcols2⟩ := h_suff_walk hq_even hq_sub hq_len2 hj_lt.le
      obtain ⟨w₀, hw₀, h0_inl⟩ :=
        h_dk_to_dk ⟨u₁, hp_even.1.isDEar.start_mem⟩ ⟨v₂, hq_even.1.isDEar.end_mem⟩
      let w1_raw :=
        (p.take i).induce D' (fun z hz ↦ hp_sub z ((p.isSubwalk_take i).support_subset hz))
      let w₁ : (G.induce D').Walk ⟨x, hx⟩ ⟨u₁, hD'_sub hp_even.1.isDEar.start_mem⟩ :=
        w1_raw.reverse.copy (by simp [hxi]) rfl
      let w2_raw :=
        (q.drop j).induce D' (fun z hz ↦ hq_sub z ((q.isSubwalk_drop j).support_subset hz))
      let w₂ : (G.induce D').Walk ⟨v₂, hD'_sub hq_even.1.isDEar.end_mem⟩ ⟨y, hy⟩ :=
        w2_raw.reverse.copy rfl (by simp [hyj])
      have hw₁ : w₁.IsRainbow c' := by simpa [w₁] using hw_pref.reverse
      have hw₂ : w₂.IsRainbow c' := by simpa [w₂] using hw_suff.reverse
      have h1_mem : ∀ col ∈ w₁.edgeList.map (c' ·), ∃ l₁ : Fin i,
          col = Sum.inr (encNewColor m hm_pos (evenEarColor p.length l₁.1)) := by
        intro col hcol
        have hcol' : col ∈ (w1_raw.edgeList.map (c' ·)).reverse := by
          simpa [w₁, Walk.edgeList_reverse, List.map_reverse] using hcol
        rw [List.mem_reverse, hcols1] at hcol'
        obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp hcol'
        exact ⟨l₁, rfl⟩
      have h2_mem : ∀ col ∈ w₂.edgeList.map (c' ·), ∃ l₂ : Fin (q.length - j),
          col = Sum.inr (encNewColor m hm_pos (evenEarColor q.length (j + l₂.1))) := by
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
        obtain ⟨l₂, heq⟩ := h2_mem (Sum.inr (encNewColor m hm_pos (evenEarColor p.length l₁.1)))
          hcol2
        have hcol_eq := encNewColor_inj_of_budget hm_pos
          (hbudget_ear hp_even l₁.1 (l₁.isLt.trans hi_lt))
          (hbudget_ear hq_even (j + l₂.1) (by omega)) (Sum.inr.inj heq)
        rcases hcond with ⟨hi_half, hj_half⟩ | ⟨hi_half, _, hij⟩ | ⟨hi_half, hj_half, hdiff⟩
        · rw [evenEarColor_lt (by omega : l₁.1 < (p.length + 1) / 2),
            evenEarColor_ge (by omega : (q.length + 1) / 2 ≤ j + l₂.1)] at hcol_eq
          simp at hcol_eq
        · rw [evenEarColor_lt (by omega : l₁.1 < (p.length + 1) / 2)] at hcol_eq
          by_cases hq_in : j + l₂.1 < (q.length + 1) / 2
          · rw [evenEarColor_lt hq_in, Sum.inl.injEq] at hcol_eq; omega
          · rw [evenEarColor_ge (by omega)] at hcol_eq; simp at hcol_eq
        · rw [evenEarColor_ge (by omega : (q.length + 1) / 2 ≤ j + l₂.1)] at hcol_eq
          by_cases hp_in : l₁.1 < (p.length + 1) / 2
          · rw [evenEarColor_lt hp_in] at hcol_eq; simp at hcol_eq
          · rw [evenEarColor_ge (by omega), Sum.inr.injEq] at hcol_eq; omega
      exact ⟨(w₁.append w₀).append w₂, isRainbow_join_ear_dk_ear w₁ w₀ w₂ hw₁ hw₀ hw₂
        (fun col hcol ↦ let ⟨_, h⟩ := h1_mem col hcol; ⟨_, h⟩) h0_inl
        (fun col hcol ↦ let ⟨_, h⟩ := h2_mem col hcol; ⟨_, h⟩) h12_disj⟩
    refine ⟨D', c', hD'_sub, ⟨hD'_conn, hD'_step⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ _ ↦ ?_⟩
    by_cases hxDk : x ∈ Dk <;> by_cases hyDk : y ∈ Dk
    · obtain ⟨w, hw, _⟩ := h_dk_to_dk ⟨x, hxDk⟩ ⟨y, hyDk⟩
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := h_notDk_to_Dk hy hyDk (y := ⟨x, hxDk⟩)
      exact ⟨w.reverse, hw.reverse⟩
    · exact h_notDk_to_Dk hx hxDk (y := ⟨y, hyDk⟩)
    · obtain ⟨u₁, v₁, p, i, hp_even, hp_sub, _, hi_lt, hp_len2, hxi⟩ := h_ear_split hx hxDk
      obtain ⟨u₂, v₂, q, j, hq_even, hq_sub, _, hj_lt, hq_len2, hyj⟩ := h_ear_split hy hyDk
      rcases le_or_gt i (p.length / 2) with hi_le | hi_gt <;>
        rcases le_or_gt j (q.length / 2) with hj_le | hj_gt
      · rcases le_or_gt i j with hij | hji
        · exact h_combo_A hx hy hp_even hp_sub hp_len2 hi_lt hxi
            hq_even hq_sub hq_len2 hj_lt hyj (.inr (.inl ⟨hi_le, hj_le, hij⟩))
        · obtain ⟨w, hw⟩ := h_combo_A hy hx hq_even hq_sub hq_len2 hj_lt hyj
            hp_even hp_sub hp_len2 hi_lt hxi (.inr (.inl ⟨hj_le, hi_le, hji.le⟩))
          exact ⟨w.reverse, hw.reverse⟩
      · exact h_combo_A hx hy hp_even hp_sub hp_len2 hi_lt hxi
          hq_even hq_sub hq_len2 hj_lt hyj (.inl ⟨hi_le, hj_gt⟩)
      · obtain ⟨w, hw⟩ := h_combo_A hy hx hq_even hq_sub hq_len2 hj_lt hyj
          hp_even hp_sub hp_len2 hi_lt hxi (.inl ⟨hj_le, hi_gt⟩)
        exact ⟨w.reverse, hw.reverse⟩
      · rcases le_or_gt (q.length - j) (p.length - i) with hdiff | hdiff
        · exact h_combo_A hx hy hp_even hp_sub hp_len2 hi_lt hxi
            hq_even hq_sub hq_len2 hj_lt hyj (.inr (.inr ⟨hi_gt, hj_gt, hdiff⟩))
        · obtain ⟨w, hw⟩ := h_combo_A hy hx hq_even hq_sub hq_len2 hj_lt hyj
            hp_even hp_sub hp_len2 hi_lt hxi (.inr (.inr ⟨hj_gt, hi_gt, hdiff.le⟩))
          exact ⟨w.reverse, hw.reverse⟩

/-- Domination growth lemma (Lemma 3): for every finite bridgeless graph `G`,
integer `k ≥ 1`, and connected `k`-step dominating set `Dk`, there exists a connected
`(k - 1)`-step dominating set `D'` with `Dk ⊆ D'` such that `(G.induce D').rainbowConnectionNumber
≤ (G.induce Dk).rainbowConnectionNumber + min (2 * k + 1) (iso G)`. -/
theorem IsBridgeless.exists_domination_growth {V : Type*} {G : SimpleGraph V} [Finite V]
    (hbr : IsBridgeless G) {k : ℕ} (hk : 1 ≤ k) {Dk : Set V}
    (hDk : G.IsConnectedStepDominatingSet k Dk) :
    ∃ D' : Set V, Dk ⊆ D' ∧ G.IsConnectedStepDominatingSet (k - 1) D' ∧
      (G.induce D').rainbowConnectionNumber ≤
        (G.induce Dk).rainbowConnectionNumber + ((min (2 * k + 1) (iso G) : ℕ) : ℕ∞) := by
  have hne_top : (G.induce Dk).rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hDk.1.preconnected
  let r₀ := (G.induce Dk).rainbowConnectionNumber.toNat
  obtain ⟨c₀, hc₀⟩ := isKRainbowConnected_iff.mp hDk.1.isKRainbowConnected_toNat
  obtain ⟨D', c', hsub, hD', hc'⟩ :=
    hbr.exists_domination_growth_coloring hk hDk hc₀
  refine ⟨D', hsub, hD', ?_⟩
  have hcard : Fintype.card (Fin r₀ ⊕ Fin (min (2 * k + 1) (iso G))) =
      r₀ + min (2 * k + 1) (iso G) := by simp
  have hrc : (G.induce D').rainbowConnectionNumber ≤
      ((r₀ + min (2 * k + 1) (iso G) : ℕ) : ℕ∞) :=
    (hcard ▸ hc'.isKRainbowConnected).rainbowConnectionNumber_le
  simpa [r₀, ENat.natCast_toNat hne_top] using hrc

/-- Concrete non-vacuity witness for `IsBridgeless.exists_domination_growth` on `C₅`:
starting from the connected `2`-step dominating singleton `{0}` (`rc = 0`), there exists a
connected `1`-step dominating superset `D'` (`{0} ⊆ D'`) with
`((cycleGraph 5).induce D').rainbowConnectionNumber ≤ min 5 (iso (cycleGraph 5))`. -/
theorem cycleGraph_five_domination_growth_witness :
    let G := cycleGraph 5
    G.IsConnectedStepDominatingSet 2 ({(0 : Fin 5)} : Set (Fin 5)) ∧
      ∃ D' : Set (Fin 5), {(0 : Fin 5)} ⊆ D' ∧ G.IsConnectedStepDominatingSet 1 D' ∧
        (G.induce D').rainbowConnectionNumber ≤
          ((G.induce ({(0 : Fin 5)} : Set (Fin 5))).rainbowConnectionNumber) +
            ((min (2 * 2 + 1) (iso G) : ℕ) : ℕ∞) := by
  intro G
  have hbr : IsBridgeless G := by
    refine ⟨connected_cycleGraph_add_one (n := 4), fun e hbr ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v :=
        hbr.reachable_iff_adj.mp ((connected_cycleGraph_add_one (n := 4)).preconnected u v)
      have h01 : G.Adj 0 1 := by decide
      have h12 : G.Adj 1 2 := by decide
      have h23 : G.Adj 2 3 := by decide
      have h34 : G.Adj 3 4 := by decide
      have h40 : G.Adj 4 0 := by decide
      let c5 : G.Walk 0 0 :=
        Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h40 Walk.nil))))
      have hc5 : c5.IsCycle := by
        refine ⟨⟨⟨by simp [c5]⟩, fun h ↦ by simp [c5] at h⟩, by simp [c5]⟩
      have he : s(u, v) ∈ c5.edges := by
        fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | simp [c5]
      exact hbr.notMem_edges_of_isCycle hc5 he
  have hecc : G.eccent (0 : Fin 5) ≤ 2 := by
    rw [eccent_le_iff]; intro v
    have h01 : G.Adj 0 1 := by decide
    have h12 : G.Adj 1 2 := by decide
    have h04 : G.Adj 0 4 := by decide
    have h43 : G.Adj 4 3 := by decide
    fin_cases v
    · exact (Walk.nil : G.Walk 0 0).edist_le.trans (by simp)
    · exact h01.toWalk.edist_le.trans (by simp)
    · exact (Walk.cons h01 h12.toWalk).edist_le.trans (by simp)
    · exact (Walk.cons h04 h43.toWalk).edist_le.trans (by simp)
    · exact h04.toWalk.edist_le.trans (by simp)
  have hDk := isConnectedStepDominatingSet_singleton_of_eccent_le hecc
  exact ⟨hDk, hbr.exists_domination_growth (by decide) hDk⟩

end DominationGrowth

end Papers.arxiv_1011_0620
