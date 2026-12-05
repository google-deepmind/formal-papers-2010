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

public import Papers.arxiv_1011_0620.IsometricCycleAndEar

/-!
# Evenly Colored $D$-Ears and Maximal Growth Extensions

This module formalizes the two-pool ear coloring scheme and the maximal evenly-colored
$D^k$-ear cover construction used in Lemma 3 of Basavaraju, Chandran, Rajendraprasad,
and Ramaswamy, *Rainbow Connection Number and Radius* (`arXiv:1011.0620`, inside
`namespace Papers.arxiv_1011_0620`), on top of `Papers.arxiv_1011_0620.IsometricCycleAndEar`:

1. **Evenly colored acceptable $D^k$-ears (`evenEarColor`, `IsEvenlyColoredDEar`)**:
   - Models the two disjoint fresh color pools $\mathcal{A} = \{0, 1, \dots\}$ and
     $\mathcal{B} = \{0, 1, \dots\}$ in `ℕ ⊕ ℕ` together with an evenly colored acceptable
     $D$-ear whose edges receive `Sum.inl 0, ..., Sum.inl (⌈p/2⌉ - 1), Sum.inr (⌊p/2⌋ - 1),
     ..., Sum.inr 0` in order.
2. **Maximal evenly-colored ear cover (`exists_maximal_evenlyColored_extension`)**:
   - Iteratively enlarges a connected $k$-step dominating set `Dk` by evenly colored acceptable
     $D^k$-ears until `G.stepNeighborSet 1 Dk ⊆ D'`, preserving connectedness and ensuring every
     vertex in `D' \ Dk` lies on an evenly colored acceptable $D^k$-ear within the color budget
     `min (2 * k + 1) (iso G)`.

## Main declarations

- `evenEarColor`, `evenEarColor_def`, `evenEarColor_lt`, `evenEarColor_ge`,
  `evenEarColor_mem_budget`, `evenEarColor_injective`
- `IsEvenlyColoredDEar`, `isEvenlyColoredDEar_def`, `isEvenlyColoredDEar_iff`
- `exists_maximal_evenlyColored_extension`

## Source correspondence

Corresponds to `main.tex` (first half of the proof of
Lemma 3).
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Evenly Colored Acceptable $D$-Ears -/

section EvenlyColoredEar

variable {V : Type*} {G : SimpleGraph V}

/-- The color assigned to the `j`-th edge (`j < p`) along an evenly colored ear of length `p` in
disjoint pools `ℕ ⊕ ℕ` (`Sum.inl` = pool `A`, `Sum.inr` = pool `B`): edges `0 ≤ j < (p + 1) / 2`
receive `Sum.inl j`, and edges `(p + 1) / 2 ≤ j < p` receive `Sum.inr (p - 1 - j)`. -/
def evenEarColor (p j : ℕ) : ℕ ⊕ ℕ :=
  if j < (p + 1) / 2 then Sum.inl j else Sum.inr (p - 1 - j)

/-- Definitional expansion of `evenEarColor`. -/
lemma evenEarColor_def (p j : ℕ) :
    evenEarColor p j = if j < (p + 1) / 2 then Sum.inl j else Sum.inr (p - 1 - j) := rfl

/-- Color value on the first half `j < (p + 1) / 2` of an evenly colored ear. -/
lemma evenEarColor_lt {p j : ℕ} (hj : j < (p + 1) / 2) :
    evenEarColor p j = Sum.inl j := by
  rw [evenEarColor_def, ite_eq_left_iff]
  exact fun h ↦ absurd hj h

/-- Color value on the second half `(p + 1) / 2 ≤ j` of an evenly colored ear. -/
lemma evenEarColor_ge {p j : ℕ} (hj : (p + 1) / 2 ≤ j) :
    evenEarColor p j = Sum.inr (p - 1 - j) := by
  rw [evenEarColor_def, ite_eq_right_iff]
  intro h
  omega

/-- Budget bound on `evenEarColor p j` when `p ≤ m` and `j < p`. -/
lemma evenEarColor_mem_budget {p j m : ℕ} (hpm : p ≤ m) (hjp : j < p) :
    match evenEarColor p j with
    | Sum.inl a => a < (m + 1) / 2
    | Sum.inr b => b < m / 2 := by
  rw [evenEarColor_def]
  split_ifs with h <;> omega

/-- Injectivity of `evenEarColor p` on edge indices `j < p`. -/
lemma evenEarColor_injective (p : ℕ) {j₁ j₂ : ℕ} (h₁ : j₁ < p) (h₂ : j₂ < p)
    (heq : evenEarColor p j₁ = evenEarColor p j₂) : j₁ = j₂ := by
  rw [evenEarColor_def, evenEarColor_def] at heq
  by_cases hj1 : j₁ < (p + 1) / 2 <;> by_cases hj2 : j₂ < (p + 1) / 2
  · simp only [hj1, hj2, ↓reduceIte, Sum.inl.injEq] at heq; exact heq
  · simp [hj1, hj2] at heq
  · simp [hj1, hj2] at heq
  · simp only [hj1, hj2, ↓reduceIte, Sum.inr.injEq] at heq
    omega

/-- An acceptable `D`-ear `p : G.Walk u v` is *evenly colored* under a partial edge coloring
`c : Sym2 V → Option (ℕ ⊕ ℕ)` if every edge `s(p.getVert j, p.getVert (j + 1))` receives color
`some (evenEarColor p.length j)`. -/
def IsEvenlyColoredDEar (G : SimpleGraph V) (D : Set V)
    (c : Sym2 V → Option (ℕ ⊕ ℕ)) {u v : V} (p : G.Walk u v) : Prop :=
  IsAcceptableDEar G D p ∧
    ∀ j : ℕ, j < p.length →
      c s(p.getVert j, p.getVert (j + 1)) = some (evenEarColor p.length j)

/-- Definitional expansion of `IsEvenlyColoredDEar`. -/
lemma isEvenlyColoredDEar_def (G : SimpleGraph V) (D : Set V)
    (c : Sym2 V → Option (ℕ ⊕ ℕ)) {u v : V} (p : G.Walk u v) :
    IsEvenlyColoredDEar G D c p =
      (IsAcceptableDEar G D p ∧
        ∀ j : ℕ, j < p.length →
          c s(p.getVert j, p.getVert (j + 1)) = some (evenEarColor p.length j)) := rfl

/-- Logical characterization of `IsEvenlyColoredDEar`. -/
@[simp, grind =]
theorem isEvenlyColoredDEar_iff {D : Set V} {c : Sym2 V → Option (ℕ ⊕ ℕ)} {u v : V}
    {p : G.Walk u v} :
    IsEvenlyColoredDEar G D c p ↔
      IsAcceptableDEar G D p ∧
        ∀ j : ℕ, j < p.length →
          c s(p.getVert j, p.getVert (j + 1)) = some (evenEarColor p.length j) := Iff.rfl

end EvenlyColoredEar

/-! ### 2. Ear Extension Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma support_takeUntil_getVert [DecidableEq V] {u v w : V} (p : G.Walk u v)
    (hw : w ∈ p.support) {i : ℕ} (hi : i ≤ (p.takeUntil w hw).length) :
    (p.takeUntil w hw).getVert i = p.getVert i := by
  have hpref : (p.takeUntil w hw).support <+: p.support := by
    have hspec := congrArg Walk.support (Walk.take_spec p hw)
    rw [Walk.support_append] at hspec
    rw [← hspec]
    exact List.prefix_append _ _
  have h1 : i < (p.takeUntil w hw).support.length := by rw [Walk.length_support]; omega
  rw [(p.takeUntil w hw).getVert_eq_support_getElem hi,
    p.getVert_eq_support_getElem (hi.trans (Walk.length_takeUntil_le_length p hw))]
  exact hpref.getElem h1

private lemma support_dropUntil_getVert [DecidableEq V] {u v w : V} (p : G.Walk u v)
    (hw : w ∈ p.support) {i : ℕ} :
    (p.dropUntil w hw).getVert i = p.getVert ((p.takeUntil w hw).length + i) := by
  have hspec := Walk.take_spec p hw
  have hgv := Walk.getVert_append (p.takeUntil w hw) (p.dropUntil w hw)
    ((p.takeUntil w hw).length + i)
  rw [hspec] at hgv
  rw [hgv, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  congr 1
  omega

private lemma edge_eq_getVert_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    {j : ℕ} (hj : j < p.length) :
    s((p.append q).getVert j, (p.append q).getVert (j + 1)) =
      s(p.getVert j, p.getVert (j + 1)) := by
  rw [Walk.getVert_append p q j, Walk.getVert_append p q (j + 1),
    ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hlast | hlt
  · have hlt_f : ¬ j + 1 < p.length := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt_f)]
    have hq0 : q.getVert (j + 1 - p.length) = v := by
      rw [show j + 1 - p.length = 0 by omega, Walk.getVert_zero]
    have hp_l : p.getVert (j + 1) = v := by
      rw [show j + 1 = p.length by exact hlast, Walk.getVert_length]
    rw [hq0, hp_l]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]

private lemma edge_eq_getVert_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    {j : ℕ} (hj : p.length ≤ j) :
    s((p.append q).getVert j, (p.append q).getVert (j + 1)) =
      s(q.getVert (j - p.length), q.getVert (j - p.length + 1)) := by
  rw [Walk.getVert_append p q j, Walk.getVert_append p q (j + 1),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  congr 2
  omega

private lemma isDEar_append_of_first_disjoint {D : Set V} {u x w : V}
    {l : G.Walk u x} {r : G.Walk x w}
    (hl_de_start : u ∈ D) (hl_not : ∀ z ∈ l.support.tail, z ∉ D)
    (hl_path : l.IsPath) (hl_len : 2 ≤ l.length)
    (hr_path : r.IsPath) (hr_not : ∀ z ∈ r.support.dropLast, z ∉ D)
    (hwD : w ∈ D) (hdisj : ∀ z ∈ l.support.tail, z ∈ r.support.dropLast → z = x) :
    IsDEar G D (l.append r) := by
  have hl_np : ¬ l.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hx_not : x ∉ D := hl_not x (l.end_mem_tail_support hl_np)
  have hr_np : ¬ r.Nil := by
    intro hnil
    cases r with
    | nil => exact hx_not hwD
    | cons _ _ => simp at hnil
  have hr_start_not_tail : x ∉ r.support.tail := by
    have hnd := hr_path.support_nodup
    rw [← Walk.cons_tail_support r, List.nodup_cons] at hnd
    exact hnd.1
  have hl_start_not_tail : u ∉ l.support.tail := by
    have hnd := hl_path.support_nodup
    rw [← Walk.cons_tail_support l, List.nodup_cons] at hnd
    exact hnd.1
  have hl_end_not_dl : x ∉ l.support.dropLast := by
    have h1 : l.support.dropLast ++ [x] = l.support := by simp
    have hnd' := hl_path.support_nodup
    rw [← h1, List.nodup_append] at hnd'
    intro hx_dl
    exact hnd'.2.2 x hx_dl x (List.mem_singleton_self x) rfl
  have htail_disj : l.support.tail.Disjoint r.support.tail := by
    rw [List.disjoint_left]
    intro z hzl hzr
    have hzr' : z ∈ r.support := List.mem_of_mem_tail hzr
    have hne_dl := Walk.support_ne_nil r
    by_cases hzw : z = w
    · exact absurd (hzw ▸ hwD) (hl_not z hzl)
    · have hdl_mem : z ∈ r.support.dropLast := by
        have hs := List.dropLast_concat_getLast hne_dl
        rw [r.getLast_support] at hs
        rw [← hs, List.mem_append, List.mem_singleton] at hzr'
        exact hzr'.resolve_right hzw
      have hz_eq : z = x := hdisj z hzl hdl_mem
      subst hz_eq
      exact hr_start_not_tail hzr
  have hdl_disj : l.support.dropLast.Disjoint r.support.dropLast := by
    rw [List.disjoint_left]
    intro z hzl hzr
    have hzl' : z ∈ l.support := List.mem_of_mem_dropLast hzl
    rcases l.mem_support_iff.mp hzl' with rfl | hzt
    · exact hr_not z hzr hl_de_start
    · have hz_eq : z = x := hdisj z hzt hzr
      subst hz_eq
      exact hl_end_not_dl hzl
  have htail_nodup : (l.append r).support.tail.Nodup := by
    rw [Walk.tail_support_append, List.nodup_append']
    exact ⟨hl_path.support_nodup.tail, hr_path.support_nodup.tail, htail_disj⟩
  have h1_pos : 0 < l.length := Walk.not_nil_iff_lt_length.mp hl_np
  have h2_pos : 0 < r.length := Walk.not_nil_iff_lt_length.mp hr_np
  have hint : ∀ z ∈ (l.append r).support, z ∈ D → z = u ∨ z = w := by
    intro z hz hzD
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with hzl | hzr
    · have hzm := l.mem_support_iff.mp hzl
      rcases hzm with rfl | hzt
      · exact .inl rfl
      · exact absurd hzD (hl_not z hzt)
    · have hzr' : z ∈ r.support := List.mem_of_mem_tail hzr
      have hne_dl := Walk.support_ne_nil r
      have hlast : r.support.getLast hne_dl = w := r.getLast_support
      by_cases hzw : z = w
      · exact .inr hzw
      · exfalso
        have hdl_mem : z ∈ r.support.dropLast := by
          have hs := List.dropLast_concat_getLast hne_dl
          rw [hlast] at hs
          rw [← hs, List.mem_append, List.mem_singleton] at hzr'
          exact hzr'.resolve_right hzw
        exact hr_not z hdl_mem hzD
  rw [isDEar_iff]
  refine ⟨hl_de_start, hwD, Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_append]; omega),
    hint, ?_⟩
  by_cases huw : u = w
  · refine .inl ⟨huw, ?_⟩
    subst huw
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, htail_nodup⟩
    · rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append']
      refine ⟨hl_path.isTrail.edges_nodup, hr_path.isTrail.edges_nodup, ?_⟩
      intro e hel her
      induction e using Sym2.ind with
      | _ a b =>
        rcases l.mk_mem_edges_iff_exists.mp hel with ⟨i, hi, hei⟩
        rcases r.mk_mem_edges_iff_exists.mp her with ⟨j, hj, hej⟩
        have htail_mem {k : ℕ} (hk0 : 0 < k) (hkl : k ≤ l.length) :
            l.getVert k ∈ l.support.tail := by
          have hs : u :: l.support.tail = l.support := Walk.cons_tail_support l
          have hmem : l.getVert k ∈ l.support := l.getVert_mem_support k
          rw [← hs, List.mem_cons] at hmem
          rcases hmem with heq | ht
          · exfalso
            have h0 : l.getVert 0 = l.getVert k := (l.getVert_zero).trans heq.symm
            have hkeq := hl_path.getVert_injOn (by simp) (by simp; omega) h0
            omega
          · exact ht
        have hr_dl {v' : V} (hv'_r : v' ∈ r.support) (hv'_notD : v' ∉ D) :
            v' ∈ r.support.dropLast := by
          have hs := List.dropLast_concat_getLast (Walk.support_ne_nil r)
          rw [r.getLast_support] at hs
          rw [← hs, List.mem_append, List.mem_singleton] at hv'_r
          exact hv'_r.resolve_right (fun heq ↦ hv'_notD (heq ▸ hwD))
        have hi1_tail : l.getVert (i + 1) ∈ l.support.tail := htail_mem (by omega) hi
        have hi1_r : l.getVert (i + 1) ∈ r.support := by
          have hm : l.getVert (i + 1) ∈ s(a, b) := hei ▸ Sym2.mem_mk_right _ _
          rw [← hej, Sym2.mem_iff] at hm
          rcases hm with h | h <;> rw [h] <;> exact r.getVert_mem_support _
        have hi1_eq : l.getVert (i + 1) = x :=
          hdisj _ hi1_tail (hr_dl hi1_r (hl_not _ hi1_tail))
        have hi1_len : i + 1 = l.length := by
          have h0 : l.getVert (i + 1) = l.getVert l.length := hi1_eq.trans l.getVert_length.symm
          exact hl_path.getVert_injOn (by simp; omega) (by simp) h0
        have hi0 : 0 < i := by omega
        have hi_tail : l.getVert i ∈ l.support.tail := htail_mem hi0 (by omega)
        have hi_r : l.getVert i ∈ r.support := by
          have hm : l.getVert i ∈ s(a, b) := hei ▸ Sym2.mem_mk_left _ _
          rw [← hej, Sym2.mem_iff] at hm
          rcases hm with h | h <;> rw [h] <;> exact r.getVert_mem_support _
        have hi_eq : l.getVert i = x := hdisj _ hi_tail (hr_dl hi_r (hl_not _ hi_tail))
        exact (l.adj_getVert_succ hi).ne (hi_eq.trans hi1_eq.symm)
    · intro heq
      have hlen0 := congrArg Walk.length heq
      rw [Walk.length_nil] at hlen0
      simp only [Walk.length_append] at hlen0
      omega
  · refine .inr ⟨huw, ?_⟩
    rw [Walk.isPath_def, ← Walk.cons_tail_support (l.append r), List.nodup_cons]
    refine ⟨fun hu_tail ↦ ?_, htail_nodup⟩
    rw [Walk.tail_support_append, List.mem_append] at hu_tail
    rcases hu_tail with hu_l | hu_r
    · exact hl_start_not_tail hu_l
    · have hu_r' : u ∈ r.support := List.mem_of_mem_tail hu_r
      have hne_dl := Walk.support_ne_nil r
      have hlast : r.support.getLast hne_dl = w := r.getLast_support
      have hu_dl : u ∈ r.support.dropLast := by
        have hs := List.dropLast_concat_getLast hne_dl
        rw [hlast] at hs
        rw [← hs, List.mem_append, List.mem_singleton] at hu_r'
        exact hu_r'.resolve_right huw
      exact hr_not u hu_dl hl_de_start

private lemma evenEarColor_prefix_match_takeUntil {p' l' i : ℕ} (hle : i ≤ l')
    (hi : i ≤ p' / 2) {j : ℕ} (hj : j < i) :
    evenEarColor (i + l') j = evenEarColor p' j := by
  have h1 : j < (i + l' + 1) / 2 := by omega
  have h2 : j < (p' + 1) / 2 := by omega
  rw [evenEarColor_lt h1, evenEarColor_lt h2]

private lemma evenEarColor_suffix_match_dropUntil {p' l' i : ℕ} (hli : p' - i ≤ l')
    (hi : (p' + 1) / 2 ≤ i) (hil : i ≤ p') {j : ℕ} (hj : j < p' - i) :
    evenEarColor (l' + (p' - i)) (l' + j) = evenEarColor p' (i + j) := by
  have h1 : (l' + (p' - i) + 1) / 2 ≤ l' + j := by omega
  have h2 : (p' + 1) / 2 ≤ i + j := by omega
  rw [evenEarColor_ge h1, evenEarColor_ge h2]
  congr 1
  omega

private lemma walk_take_isPath_of_dropLast {u v : V} {p : G.Walk u v}
    (hdl : p.support.dropLast.Nodup) {m : ℕ} (hm : m < p.length) :
    (p.take m).IsPath := by
  rw [Walk.isPath_def]
  have hsub : (p.take m).support <+: p.support.dropLast := by
    have hspec := congrArg Walk.support (p.append_take_drop_eq m)
    rw [Walk.support_append] at hspec
    have hdrop_len : 0 < (p.drop m).length := by rw [Walk.drop_length]; omega
    have hdrop_tail_ne : (p.drop m).support.tail ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_tail, Walk.length_support, Nat.add_sub_cancel]
      exact hdrop_len
    have hs_eq : p.support.dropLast ++ [v] = p.support := by simp
    have htail_eq : (p.drop m).support.tail =
        (p.drop m).support.tail.dropLast ++ [v] := by
      have hlast : (p.drop m).support.tail.getLast hdrop_tail_ne = v := by
        rw [List.getLast_tail]
        exact (p.drop m).getLast_support
      conv_lhs => rw [← List.dropLast_concat_getLast hdrop_tail_ne, hlast]
    rw [htail_eq, ← List.append_assoc, ← hs_eq] at hspec
    have happ := List.append_inj_left' hspec rfl
    rw [← happ]
    exact List.prefix_append _ _
  exact hdl.sublist hsub.sublist

private lemma isAcceptableDEar_of_shortestDEarAtFirst_replace_end {D : Set V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk u w} (hp : IsShortestDEarAtFirst G D p) (hq : IsDEar G D q)
    (hsnd : q.snd = p.snd) (hlen : q.length ≤ p.length) :
    IsAcceptableDEar G D q := by
  refine .inl ⟨hq, fun u' v' r hr he ↦ ?_⟩
  have hpe : s(u, p.snd) ∈ r.edges := hsnd ▸ he
  exact hlen.trans (hp.2 hr hpe)

private lemma isDEar_getVert_notMem_left_of_find {D S : Set V} (hDS : D ⊆ S) {u v : V}
    (p : G.Walk u v) (hl : ℕ) (hl_lt : hl < p.length) (hl_min : ∀ j < hl, p.getVert (j + 1) ∉ S) :
    ∀ z ∈ (p.take (hl + 1)).support.tail, z ∉ D ∨ z = p.getVert (hl + 1) := by
  intro z hz
  have hlen : (p.take (hl + 1)).length = hl + 1 := by rw [Walk.take_length]; omega
  have htail_len : (p.take (hl + 1)).support.tail.length = hl + 1 := by
    rw [List.length_tail, Walk.length_support, hlen, Nat.add_sub_cancel]
  obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
  rw [List.getElem_tail, ← (p.take (hl + 1)).getVert_eq_support_getElem (by omega),
    Walk.take_getVert, min_eq_right (by omega)] at hzk
  rcases Nat.lt_or_eq_of_le (show k ≤ hl by omega) with hlt | rfl
  · exact .inl fun hzD ↦ hl_min k hlt (hzk ▸ hDS hzD)
  · exact .inr hzk.symm

private lemma isDEar_takeUntil_tail_notMem [DecidableEq V] {D : Set V} {u' v' x : V}
    {p' : G.Walk u' v'} (hp' : IsDEar G D p') (hx : x ∈ p'.support) (hxD : x ∉ D) :
    ∀ z ∈ (p'.takeUntil x hx).support.tail, z ∉ D := by
  intro z hz hzD
  have hlen_t : (p'.takeUntil x hx).support.tail.length = (p'.takeUntil x hx).length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
  rw [List.getElem_tail, ← (p'.takeUntil x hx).getVert_eq_support_getElem (by omega),
    support_takeUntil_getVert p' hx (by omega)] at hzk
  have hdrop_pos : 0 < (p'.dropUntil x hx).length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne fun h ↦ hxD (h ▸ hp'.end_mem))
  have hspec_len : (p'.takeUntil x hx).length + (p'.dropUntil x hx).length = p'.length := by
    have h := congrArg Walk.length (Walk.take_spec p' hx)
    rwa [Walk.length_append] at h
  have hk_lt : k + 1 < p'.length := by omega
  exact hp'.notMem_of_getVert (Nat.succ_pos k) hk_lt (hzk ▸ hzD)

private lemma isDEar_dropUntil_dropLast_notMem [DecidableEq V] {D : Set V} {u' v' x : V}
    {p' : G.Walk u' v'} (hp' : IsDEar G D p') (hx : x ∈ p'.support) (hxD : x ∉ D) :
    ∀ z ∈ (p'.dropUntil x hx).support.dropLast, z ∉ D := by
  intro z hz hzD
  have hdrop_len : (p'.dropUntil x hx).support.dropLast.length = (p'.dropUntil x hx).length := by
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
  obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
  rw [List.getElem_dropLast, ← (p'.dropUntil x hx).getVert_eq_support_getElem (by omega),
    support_dropUntil_getVert p' hx] at hzk
  have hidx_pos : 0 < (p'.takeUntil x hx).length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne fun h ↦ hxD (h.symm ▸ hp'.start_mem))
  have hspec_len : (p'.takeUntil x hx).length + (p'.dropUntil x hx).length = p'.length := by
    have h := congrArg Walk.length (Walk.take_spec p' hx)
    rwa [Walk.length_append] at h
  have hk_pos : 0 < (p'.takeUntil x hx).length + k := by omega
  have hk_lt : (p'.takeUntil x hx).length + k < p'.length := by omega
  exact hp'.notMem_of_getVert hk_pos hk_lt (hzk ▸ hzD)

private noncomputable def patchColoring
    (c : Sym2 V → Option (ℕ ⊕ ℕ)) {u v : V} (p : G.Walk u v) (lo hi : ℕ) :
    Sym2 V → Option (ℕ ⊕ ℕ) := by
  classical
  exact fun e ↦
    if he : ∃ j, lo ≤ j ∧ j < hi ∧ s(p.getVert j, p.getVert (j + 1)) = e then
      some (evenEarColor p.length (Nat.find he))
    else c e

private lemma patchColoring_eq_of_notMem
    (c : Sym2 V → Option (ℕ ⊕ ℕ)) {u v : V} (p : G.Walk u v) (lo hi : ℕ) {e : Sym2 V}
    (he : ∀ j, lo ≤ j → j < hi → s(p.getVert j, p.getVert (j + 1)) ≠ e) :
    patchColoring c p lo hi e = c e := by
  classical
  have hneg : ¬ ∃ j, lo ≤ j ∧ j < hi ∧ s(p.getVert j, p.getVert (j + 1)) = e := by
    rintro ⟨j, hlo, hhi, hje⟩
    exact he j hlo hhi hje
  dsimp only [patchColoring]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hneg

private lemma patchColoring_eq_of_trail
    (c : Sym2 V → Option (ℕ ⊕ ℕ)) {u v : V} {p : G.Walk u v} (htr : p.IsTrail)
    {lo hi : ℕ} (hhi : hi ≤ p.length) {j : ℕ} (hjlo : lo ≤ j) (hjhi : j < hi) :
    patchColoring c p lo hi s(p.getVert j, p.getVert (j + 1)) =
      some (evenEarColor p.length j) := by
  classical
  have hex : ∃ i, lo ≤ i ∧ i < hi ∧
      s(p.getVert i, p.getVert (i + 1)) = s(p.getVert j, p.getVert (j + 1)) :=
    ⟨j, hjlo, hjhi, rfl⟩
  dsimp only [patchColoring]
  have hspec := Nat.find_spec hex
  have huniq : Nat.find hex = j := by
    have hlen_e : p.edges.length = p.length := p.length_edges
    have hi_lt : Nat.find hex < p.edges.length := by omega
    have hj_lt : j < p.edges.length := by omega
    have hget : p.edges[Nat.find hex]'hi_lt = p.edges[j]'hj_lt := by
      simp only [Walk.getElem_edges]
      exact hspec.2.2
    exact congrArg Fin.val
      (List.nodup_iff_injective_getElem.mp htr.edges_nodup (a₁ := ⟨Nat.find hex, hi_lt⟩)
        (a₂ := ⟨j, hj_lt⟩) hget)
  exact (dite_eq_left_iff.mpr fun h ↦ absurd hex h).trans
    (congrArg (some ∘ evenEarColor p.length) huniq)

end Helpers

/-! ### 3. Inductive Ear-Cover Construction -/

section EarCover

private structure EarGrowthCover {V : Type*} (G : SimpleGraph V) (k : ℕ) (Dk : Set V) where
  verts : Set V
  coloring : Sym2 V → Option (ℕ ⊕ ℕ)
  hsub : Dk ⊆ verts
  hconn : (G.induce verts).Connected
  heven : ∀ x ∈ verts, x ∉ Dk →
    ∃ (u v : V) (p : G.Walk u v),
      IsEvenlyColoredDEar G Dk coloring p ∧ x ∈ p.support ∧ ∀ z ∈ p.support, z ∈ verts
  hbudget : ∀ e : Sym2 V, ∀ col : ℕ ⊕ ℕ, coloring e = some col →
    match col with
    | Sum.inl a => a < (min (2 * k + 1) (iso G) + 1) / 2
    | Sum.inr b => b < min (2 * k + 1) (iso G) / 2

private lemma getVert_one_eq_snd {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.getVert 1 = p.snd := by
  cases p <;> rfl

private lemma earGrowthCover_step {V : Type*} {G : SimpleGraph V} [Finite V]
    (hbr : IsBridgeless G) {k : ℕ} {Dk : Set V} (hDk : G.IsStepDominatingSet k Dk)
    (st : EarGrowthCover G k Dk) {x₁ : V} (hx₁N : x₁ ∈ G.stepNeighborSet 1 Dk)
    (hx₁_not : x₁ ∉ st.verts) :
    ∃ st' : EarGrowthCover G k Dk,
      st.verts ⊂ st'.verts ∧ x₁ ∈ st'.verts := by
  classical
  rw [stepNeighborSet_one, Set.mem_sdiff, mem_setNeighborSet] at hx₁N
  obtain ⟨⟨x₀, hx₀, hadj⟩, hx₁_notD⟩ := hx₁N
  obtain ⟨v₀, q, hq_short, _, hqsnd⟩ := hbr.exists_isAcceptableDEar_of_adj hx₀ hx₁_notD hadj
  have hq_de := hq_short.1
  have hq_len2 : 2 ≤ q.length := by
    by_contra! hlt
    have h1 : q.length = 1 := by have := hq_de.length_pos; omega
    have hq1 : q.getVert 1 = v₀ := by rw [← h1, Walk.getVert_length]
    rw [getVert_one_eq_snd q, hqsnd] at hq1
    exact hx₁_notD (hq1 ▸ hq_de.end_mem)
  have hex_tail : ∃ k' : ℕ, k' < q.length ∧ q.getVert (k' + 1) ∈ st.verts := by
    refine ⟨q.length - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hq_de.length_pos, Walk.getVert_length]
    exact st.hsub hq_de.end_mem
  let m0 : ℕ := Nat.find hex_tail
  have hm0_spec : m0 < q.length ∧ q.getVert (m0 + 1) ∈ st.verts := Nat.find_spec hex_tail
  have hm0_min : ∀ j < m0, q.getVert (j + 1) ∉ st.verts := by
    intro j hj
    exact fun hmem ↦ Nat.find_min hex_tail hj ⟨hj.trans hm0_spec.1, hmem⟩
  have hm0_pos : 0 < m0 := by
    by_contra! hm0z
    have hm00 : m0 = 0 := by omega
    have hq1 := hm0_spec.2
    rw [hm00, zero_add, getVert_one_eq_snd q, hqsnd] at hq1
    exact hx₁_not hq1
  let l : G.Walk x₀ (q.getVert (m0 + 1)) := q.take (m0 + 1)
  have hl_len : l.length = m0 + 1 := by rw [Walk.take_length]; omega
  have hl_len2 : 2 ≤ l.length := by omega
  have hl_snd : l.snd = x₁ := by
    rw [← getVert_one_eq_snd l, Walk.take_getVert, min_eq_right (by omega),
      getVert_one_eq_snd q, hqsnd]
  have hl_not_verts : ∀ j : ℕ, 0 < j → j < l.length → l.getVert j ∉ st.verts := by
    intro j hj0 hjl
    rw [Walk.take_getVert, min_eq_right (by omega)]
    have hj' : j - 1 < m0 := by omega
    simpa [Nat.sub_add_cancel hj0] using hm0_min (j - 1) hj'
  have hl_not_tail : ∀ z ∈ l.support.tail, z ∉ Dk ∨ z = q.getVert (m0 + 1) :=
    isDEar_getVert_notMem_left_of_find st.hsub q m0 hm0_spec.1 hm0_min
  have hx₁_mem_l : x₁ ∈ l.support :=
    hl_snd ▸ getVert_one_eq_snd l ▸ l.getVert_mem_support 1
  let xl := q.getVert (m0 + 1)
  have hsub_walk_l : ∀ z ∈ l.support, z ∈ st.verts → z = x₀ ∨ z = xl := by
    intro z hz hzs
    obtain ⟨j, hzj, hjle⟩ := l.mem_support_iff_exists_getVert.mp hz
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Walk.getVert_zero] at hzj
      exact .inl hzj.symm
    · rcases eq_or_ne j l.length with rfl | hjl
      · rw [Walk.getVert_length] at hzj
        exact .inr hzj.symm
      · exfalso
        exact hl_not_verts j (Nat.pos_of_ne_zero hj0) (by omega) (hzj ▸ hzs)
  have hconn_union : (G.induce (st.verts ∪ {z | z ∈ l.support})).Connected := by
    let V' := st.verts ∪ {z | z ∈ l.support}
    have hV'_x₀ : x₀ ∈ V' := .inl (st.hsub hx₀)
    have : Nonempty V' := ⟨⟨x₀, hV'_x₀⟩⟩
    have hreach_x₀ : ∀ a : V', (G.induce V').Reachable a ⟨x₀, hV'_x₀⟩ := by
      rintro ⟨a, ha | ha⟩
      · obtain ⟨w⟩ := st.hconn ⟨a, ha⟩ ⟨x₀, st.hsub hx₀⟩
        exact ⟨w.map (G.induceHomOfLE Set.subset_union_left).toHom⟩
      · let lp : G.Walk a x₀ := (l.takeUntil a ha).reverse
        have hlp_sub : ∀ z ∈ lp.support, z ∈ V' := fun z hz ↦ .inr <| by
          rw [Walk.support_reverse, List.mem_reverse] at hz
          exact (l.isSubwalk_takeUntil ha).support_subset hz
        exact ⟨lp.induce V' hlp_sub⟩
    refine ⟨fun a b ↦ (hreach_x₀ a).trans (hreach_x₀ b).symm⟩
  have hext_state (u v : V) (p : G.Walk u v) (hp_acc : IsAcceptableDEar G Dk p)
      (hp_sub : ∀ z ∈ p.support, z ∈ st.verts ∪ {z | z ∈ l.support})
      (hl_sub_p : ∀ z ∈ l.support, z ∈ p.support)
      (lo hi : ℕ) (hhi_le : hi ≤ p.length)
      (h_patch_avoid : ∀ i, lo ≤ i → i < hi → p.getVert i ∉ st.verts ∨ p.getVert (i + 1) ∉ st.verts)
      (h_keep_match : ∀ j < p.length, j < lo ∨ hi ≤ j →
        st.coloring s(p.getVert j, p.getVert (j + 1)) = some (evenEarColor p.length j)) :
      ∃ st' : EarGrowthCover G k Dk, st.verts ⊂ st'.verts ∧ x₁ ∈ st'.verts := by
    let c' : Sym2 V → Option (ℕ ⊕ ℕ) := patchColoring st.coloring p lo hi
    have hp_de := hp_acc.isDEar
    have hp_tr := hp_de.2.2.2.1
    have hp_bound : p.length ≤ min (2 * k + 1) (iso G) :=
      le_min (hp_acc.length_le_two_mul_add_one_of_isStepDominating hDk)
        (hp_acc.length_le_iso_of_isBridgeless hbr)
    have hc'_even_p : IsEvenlyColoredDEar G Dk c' p := by
      refine ⟨hp_acc, fun j hj ↦ ?_⟩
      by_cases h_in : lo ≤ j ∧ j < hi
      · exact patchColoring_eq_of_trail st.coloring hp_tr hhi_le h_in.1 h_in.2
      · have hnot : ∀ i, lo ≤ i → i < hi →
            s(p.getVert i, p.getVert (i + 1)) ≠ s(p.getVert j, p.getVert (j + 1)) := by
          intro i hlo hhi heq
          have hi_lt : i < p.edges.length := by rw [p.length_edges]; omega
          have hj_lt : j < p.edges.length := by rw [p.length_edges]; exact hj
          have he1 : p.edges[i]'hi_lt = p.edges[j]'hj_lt := by
            simp only [Walk.getElem_edges]
            exact heq
          have hfin : i = j := congrArg Fin.val
            (List.nodup_iff_injective_getElem.mp hp_tr.edges_nodup
              (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) he1)
          subst hfin
          exact h_in ⟨hlo, hhi⟩
        change patchColoring st.coloring p lo hi s(p.getVert j, p.getVert (j + 1)) =
          some (evenEarColor p.length j)
        rw [patchColoring_eq_of_notMem st.coloring p lo hi hnot]
        exact h_keep_match j hj (by omega)
    have hc'_preserve : ∀ ⦃a b : V⦄ ⦃q' : G.Walk a b⦄, IsEvenlyColoredDEar G Dk st.coloring q' →
        (∀ z ∈ q'.support, z ∈ st.verts) → IsEvenlyColoredDEar G Dk c' q' := by
      intro a b q' hq' hq'_S
      refine ⟨hq'.1, fun j hj ↦ ?_⟩
      have hnot : ∀ i, lo ≤ i → i < hi →
          s(p.getVert i, p.getVert (i + 1)) ≠ s(q'.getVert j, q'.getVert (j + 1)) := by
        intro i hlo hhi heq
        have hj0 : q'.getVert j ∈ st.verts := hq'_S _ (q'.getVert_mem_support j)
        have hj1 : q'.getVert (j + 1) ∈ st.verts := hq'_S _ (q'.getVert_mem_support (j + 1))
        rcases h_patch_avoid i hlo hhi with hnot_i | hnot_i1
        · have hin : p.getVert i ∈ s(q'.getVert j, q'.getVert (j + 1)) :=
            heq ▸ Sym2.mem_mk_left _ _
          rw [Sym2.mem_iff] at hin
          exact hnot_i (hin.elim (fun h ↦ h ▸ hj0) (fun h ↦ h ▸ hj1))
        · have hin : p.getVert (i + 1) ∈ s(q'.getVert j, q'.getVert (j + 1)) :=
            heq ▸ Sym2.mem_mk_right _ _
          rw [Sym2.mem_iff] at hin
          exact hnot_i1 (hin.elim (fun h ↦ h ▸ hj0) (fun h ↦ h ▸ hj1))
      change patchColoring st.coloring p lo hi s(q'.getVert j, q'.getVert (j + 1)) =
        some (evenEarColor q'.length j)
      rw [patchColoring_eq_of_notMem st.coloring p lo hi hnot]
      exact hq'.2 j hj
    have hV'_sub : st.verts ⊂ st.verts ∪ {z | z ∈ l.support} := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, fun heq ↦ hx₁_not ?_⟩
      rw [heq]
      exact .inr hx₁_mem_l
    refine ⟨{
      verts := st.verts ∪ {z | z ∈ l.support}
      coloring := c'
      hsub := st.hsub.trans Set.subset_union_left
      hconn := hconn_union
      heven := fun z hz hzDk ↦ by
        rcases hz with hz_st | hz_l
        · obtain ⟨a, b, q', hq', hzq', hq'S⟩ := st.heven z hz_st hzDk
          exact ⟨a, b, q', hc'_preserve hq' hq'S, hzq', fun w hw ↦ .inl (hq'S w hw)⟩
        · exact ⟨u, v, p, hc'_even_p, hl_sub_p z hz_l, hp_sub⟩
      hbudget := fun e col hcol ↦ by
        dsimp only [c', patchColoring] at hcol
        split_ifs at hcol with hex
        · obtain ⟨rfl⟩ := Option.some.inj hcol
          have hspec := (Nat.find_spec hex).2.1
          exact evenEarColor_mem_budget hp_bound (hspec.trans_le hhi_le)
        · exact st.hbudget e col hcol
    }, hV'_sub, .inr hx₁_mem_l⟩
  by_cases hxl_Dk : xl ∈ Dk
  · have hq_end_eq : q.length = m0 + 1 := by
      by_contra! hne
      have hlt : m0 + 1 < q.length := by omega
      exact hq_de.notMem_of_getVert (by omega) hlt hxl_Dk
    have hsupp_eq : l.support = q.support := by
      change (q.take (m0 + 1)).support = q.support
      rw [Walk.support_take]
      exact List.take_of_length_le (by rw [Walk.length_support]; omega)
    refine hext_state x₀ v₀ q (.inl hq_short) (fun z hz ↦ .inr (hsupp_eq.symm ▸ hz))
      (fun z hz ↦ hsupp_eq ▸ hz) 0 q.length le_rfl (fun i _ hi ↦ ?_) (fun j hj h_out ↦ by omega)
    rcases eq_or_ne i 0 with rfl | hi0
    · refine .inr ?_
      have hgv : l.getVert 1 = q.getVert 1 := by
        change (q.take (m0 + 1)).getVert 1 = q.getVert 1
        rw [Walk.take_getVert, min_eq_right (by omega)]
      rw [← hgv]
      exact hl_not_verts 1 (by decide) (by omega)
    · refine .inl ?_
      have hi_lt_l : i < l.length := by omega
      have hgv : l.getVert i = q.getVert i := by
        change (q.take (m0 + 1)).getVert i = q.getVert i
        rw [Walk.take_getVert, min_eq_right (by omega)]
      rw [← hgv]
      exact hl_not_verts i (Nat.pos_of_ne_zero hi0) hi_lt_l
  · have hm0_lt : m0 + 1 < q.length := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hm0_spec.1) with hlt | heq
      · exact hlt
      · exfalso
        have heq' : m0 + 1 = q.length := heq
        have hxl_v₀ : xl = v₀ := by dsimp only [xl]; rw [heq', Walk.getVert_length]
        exact hxl_Dk (hxl_v₀ ▸ hq_de.end_mem)
    have hl_path : l.IsPath := walk_take_isPath_of_dropLast hq_de.2.2.2.2.2.1 hm0_lt
    have hl_not_tail_all : ∀ z ∈ l.support.tail, z ∉ Dk := by
      intro z hz hzD
      rcases hl_not_tail z hz with hno | rfl
      · exact hno hzD
      · exact hxl_Dk hzD
    obtain ⟨u', v', p', hp'_even, hxl_p', hp'_sub⟩ := st.heven xl hm0_spec.2 hxl_Dk
    have hp'_acc := hp'_even.1
    have hp'_de := hp'_acc.isDEar
    let r₁_rev := p'.takeUntil xl hxl_p'
    let r₁ := r₁_rev.reverse
    let r₂ := p'.dropUntil xl hxl_p'
    let idx := r₁_rev.length
    have hsplit_len : idx + r₂.length = p'.length := by
      have hspec := congrArg Walk.length (Walk.take_spec p' hxl_p')
      rwa [Walk.length_append] at hspec
    have hed_eq : G.edistToSet xl Dk = ((min idx (p'.length - idx) : ℕ) : ℕ∞) := by
      have hmin_eq_nat : min (p'.takeUntil xl hxl_p').length (p'.dropUntil xl hxl_p').length =
          min idx (p'.length - idx) := by
        change min idx r₂.length = min idx (p'.length - idx)
        rw [show r₂.length = p'.length - idx by omega]
      rw [hp'_acc.edistToSet_eq_min_takeUntil_dropUntil hxl_p', hmin_eq_nat]
    have hed_le_qdrop : G.edistToSet xl Dk ≤ (q.drop (m0 + 1)).length :=
      (edistToSet_le_of_mem hq_de.end_mem).trans (q.drop (m0 + 1)).edist_le
    have hed_le_lrev : G.edistToSet xl Dk ≤ l.reverse.length :=
      (edistToSet_le_of_mem hx₀).trans l.reverse.edist_le
    have hqdrop_len : (q.drop (m0 + 1)).length = q.length - (m0 + 1) :=
      Walk.drop_length q (m0 + 1)
    have hmin_le_q : min idx (p'.length - idx) ≤ q.length - l.length := by
      rw [hed_eq, hqdrop_len, Nat.cast_le] at hed_le_qdrop
      omega
    have hmin_le_l : min idx (p'.length - idx) ≤ l.length := by
      rw [hed_eq, Walk.length_reverse, Nat.cast_le] at hed_le_lrev
      exact hed_le_lrev
    have hidx_pos : 0 < idx :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne fun h ↦ hxl_Dk (h ▸ hp'_de.start_mem))
    have hr2_pos : 0 < r₂.length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne fun h ↦ hxl_Dk (h ▸ hp'_de.end_mem))
    have hidx_lt : idx < p'.length := by omega
    rcases le_or_gt ((p'.length + 1) / 2) idx with hge_half | hlt_half
    · have hmin_eq : min idx (p'.length - idx) = p'.length - idx := min_eq_right (by omega)
      have hr2_len : r₂.length = p'.length - idx := by omega
      rw [hmin_eq] at hmin_le_q hmin_le_l
      have hr2_le_q : r₂.length ≤ q.length - l.length := by omega
      have hr2_le_l : p'.length - idx ≤ l.length := hmin_le_l
      let p : G.Walk x₀ v' := l.append r₂
      have hp_de : IsDEar G Dk p := by
        have hr2_path : r₂.IsPath :=
          hp'_de.isPath_dropUntil_of_mem_support hxl_p' fun h ↦ hxl_Dk (h ▸ hp'_de.start_mem)
        have hr2_not : ∀ z ∈ r₂.support.dropLast, z ∉ Dk :=
          isDEar_dropUntil_dropLast_notMem hp'_de hxl_p' hxl_Dk
        refine isDEar_append_of_first_disjoint hx₀ hl_not_tail_all hl_path hl_len2
          hr2_path hr2_not hp'_de.end_mem fun z hzl hzr ↦ ?_
        have hzr' : z ∈ st.verts := hp'_sub z ((p'.isSubwalk_dropUntil hxl_p').support_subset
          (List.mem_of_mem_dropLast hzr))
        have hzl' : z ∈ l.support := List.mem_of_mem_tail hzl
        rcases hsub_walk_l z hzl' hzr' with rfl | rfl
        · have hnd := hl_path.support_nodup
          rw [← Walk.cons_tail_support l, List.nodup_cons] at hnd
          exact absurd hzl hnd.1
        · rfl
      have hp_snd : p.snd = q.snd := by
        rw [← getVert_one_eq_snd p, Walk.getVert_append, ite_eq_left_iff.mpr (by omega),
          getVert_one_eq_snd l, hl_snd, hqsnd]
      have hp_len : p.length ≤ q.length := by
        rw [Walk.length_append]; omega
      refine hext_state x₀ v' p
        (isAcceptableDEar_of_shortestDEarAtFirst_replace_end hq_short hp_de hp_snd hp_len)
        (fun z hz ↦ ?_) (fun z hz ↦ by rw [Walk.support_append, List.mem_append]; exact .inl hz)
        0 l.length (by rw [Walk.length_append]; omega) (fun i _ hi ↦ ?_) (fun j hj h_out ↦ ?_)
      · rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzl | hzr
        · exact .inr hzl
        · exact .inl (hp'_sub z ((p'.isSubwalk_dropUntil hxl_p').support_subset
            (List.mem_of_mem_tail hzr)))
      · rcases eq_or_ne i 0 with rfl | hi0
        · refine .inr ?_
          rw [Walk.getVert_append, ite_eq_left_iff.mpr (by omega)]
          exact hl_not_verts 1 (by decide) (by omega)
        · refine .inl ?_
          rw [Walk.getVert_append, ite_eq_left_iff.mpr (by omega)]
          exact hl_not_verts i (Nat.pos_of_ne_zero hi0) hi
      · have hj_ge : l.length ≤ j := by omega
        have hj_r2 : j - l.length < r₂.length := by rw [Walk.length_append] at hj; omega
        rw [edge_eq_getVert_append_right l r₂ hj_ge,
          support_dropUntil_getVert p' hxl_p', support_dropUntil_getVert p' hxl_p']
        have hmatch := hp'_even.2 (idx + (j - l.length)) (by omega)
        rw [show idx + (j - l.length) + 1 = idx + (j - l.length + 1) by omega] at hmatch
        rw [hmatch]
        congr 1
        have hp_len_eq : p.length = l.length + (p'.length - idx) := by
          rw [Walk.length_append, hr2_len]
        rw [hp_len_eq]
        have hcol := evenEarColor_suffix_match_dropUntil hr2_le_l hge_half hidx_lt.le
          (j := j - l.length) (by omega)
        rw [show l.length + (j - l.length) = j by omega] at hcol
        exact hcol.symm
    · have hlt_half' : idx ≤ p'.length / 2 := by omega
      have hmin_eq : min idx (p'.length - idx) = idx := min_eq_left (by omega)
      rw [hmin_eq] at hmin_le_q hmin_le_l
      have hidx_le_q : idx ≤ q.length - l.length := hmin_le_q
      have hidx_le_l : idx ≤ l.length := hmin_le_l
      let p_fwd : G.Walk x₀ u' := l.append r₁
      let p : G.Walk u' x₀ := r₁_rev.append l.reverse
      have hp_fwd_eq : p_fwd.reverse = p := by
        simp [p_fwd, p, r₁]
      have hp_fwd_de : IsDEar G Dk p_fwd := by
        have hr1_path : r₁.IsPath :=
          (hp'_de.isPath_takeUntil_of_mem_support hxl_p').reverse
        have hr1_not : ∀ z ∈ r₁.support.dropLast, z ∉ Dk := by
          intro z hz
          have hz' : z ∈ r₁_rev.support.tail := by
            simpa [r₁, Walk.support_reverse, List.dropLast_reverse] using hz
          exact isDEar_takeUntil_tail_notMem hp'_de hxl_p' hxl_Dk z hz'
        refine isDEar_append_of_first_disjoint hx₀ hl_not_tail_all hl_path hl_len2
          hr1_path hr1_not hp'_de.start_mem fun z hzl hzr ↦ ?_
        have hzr' : z ∈ st.verts := hp'_sub z <| by
          have hz_rev : z ∈ r₁_rev.support := by
            simpa [r₁, Walk.support_reverse] using List.mem_of_mem_dropLast hzr
          exact (p'.isSubwalk_takeUntil hxl_p').support_subset hz_rev
        have hzl' : z ∈ l.support := List.mem_of_mem_tail hzl
        rcases hsub_walk_l z hzl' hzr' with rfl | rfl
        · have hnd := hl_path.support_nodup
          rw [← Walk.cons_tail_support l, List.nodup_cons] at hnd
          exact absurd hzl hnd.1
        · rfl
      have hp_fwd_snd : p_fwd.snd = q.snd := by
        rw [← getVert_one_eq_snd p_fwd, Walk.getVert_append, ite_eq_left_iff.mpr (by omega),
          getVert_one_eq_snd l, hl_snd, hqsnd]
      have hp_fwd_len : p_fwd.length ≤ q.length := by
        rw [Walk.length_append, show r₁.length = idx by simp [r₁, idx]]; omega
      have hp_fwd_acc : IsAcceptableDEar G Dk p_fwd :=
        isAcceptableDEar_of_shortestDEarAtFirst_replace_end hq_short hp_fwd_de hp_fwd_snd hp_fwd_len
      have hp_acc : IsAcceptableDEar G Dk p := hp_fwd_eq ▸ hp_fwd_acc.reverse
      have hp_len_eq : p.length = idx + l.length := by
        rw [Walk.length_append, Walk.length_reverse]
      refine hext_state u' x₀ p hp_acc (fun z hz ↦ ?_) (fun z hz ↦ ?_) idx (idx + l.length)
        (by omega) (fun i hlo hhi ↦ ?_) (fun j hj h_out ↦ ?_)
      · rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.tail_reverse] at hz
        rcases hz with hzr | hzl
        · exact .inl (hp'_sub z ((p'.isSubwalk_takeUntil hxl_p').support_subset hzr))
        · exact .inr (List.mem_of_mem_dropLast (List.mem_reverse.mp hzl))
      · have hrev_supp : z ∈ l.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact hz
        rw [Walk.support_append, List.mem_append]
        rcases l.reverse.mem_support_iff.mp hrev_supp with rfl | hzt
        · exact .inl r₁_rev.end_mem_support
        · exact .inr hzt
      · have hge_idx : r₁_rev.length ≤ i := hlo
        rw [Walk.getVert_append, Walk.getVert_append,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        rcases eq_or_ne (i - r₁_rev.length) 0 with h0 | hpos
        · refine .inr ?_
          rw [show i + 1 - r₁_rev.length = 1 by omega, Walk.getVert_reverse]
          exact hl_not_verts (l.length - 1) (by omega) (by omega)
        · refine .inl ?_
          rw [Walk.getVert_reverse]
          exact hl_not_verts (l.length - (i - r₁_rev.length)) (by omega) (by omega)
      · have hj_lt : j < idx := by
          rcases h_out with h | h
          · exact h
          · exact absurd h (by omega)
        have hj_r1 : j < r₁_rev.length := hj_lt
        rw [edge_eq_getVert_append_left r₁_rev l.reverse hj_r1,
          support_takeUntil_getVert p' hxl_p' hj_r1.le,
          support_takeUntil_getVert p' hxl_p' (Nat.succ_le_of_lt hj_r1),
          hp'_even.2 j (hj_lt.trans hidx_lt), hp_len_eq]
        exact congrArg some (evenEarColor_prefix_match_takeUntil hidx_le_l hlt_half' hj_lt).symm

private lemma exists_maximal_earGrowthCover {V : Type*} {G : SimpleGraph V} [Finite V]
    (hbr : IsBridgeless G) {k : ℕ} {Dk : Set V} (hDk : G.IsConnectedStepDominatingSet k Dk) :
    ∃ st : EarGrowthCover G k Dk, G.stepNeighborSet 1 Dk ⊆ st.verts := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_fin : Finset (Finset V) :=
    Finset.univ.filter (fun s : Finset V ↦ ∃ st : EarGrowthCover G k Dk, (s : Set V) = st.verts)
  have hS_ne : S_fin.Nonempty := by
    refine ⟨Dk.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨{
      verts := Dk
      coloring := fun _ ↦ none
      hsub := le_rfl
      hconn := hDk.1
      heven := fun _ hx hnot ↦ absurd hx hnot
      hbudget := fun _ _ h ↦ by simp at h
    }, Set.coe_toFinset Dk⟩
  obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := Finset.exists_max_image S_fin Finset.card hS_ne
  obtain ⟨st, hst⟩ := (Finset.mem_filter.mp hs_max_mem).2
  refine ⟨st, fun x₁ hx₁ ↦ ?_⟩
  by_contra hx₁_not
  obtain ⟨st', hss, hx₁_st'⟩ := earGrowthCover_step hbr hDk.2 st hx₁ hx₁_not
  let s' := st'.verts.toFinset
  have hs'_mem : s' ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, st', Set.coe_toFinset _⟩
  have hcard_lt : s_max.card < s'.card := Finset.card_lt_card <| by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun a ha ↦ ?_, fun heq ↦ hx₁_not ?_⟩
    · rw [Set.mem_toFinset]
      exact hss.subset (hst ▸ Finset.mem_coe.mpr ha)
    · rw [← hst, heq]
      exact Set.mem_toFinset.mpr hx₁_st'
  exact absurd (hs_max_ge s' hs'_mem) hcard_lt.not_ge

/-- Maximal evenly-colored $D^k$-ear extension for Lemma 3: given a connected
`k`-step dominating set `Dk` in a finite bridgeless graph `G`, produces a superset `D' ⊇ Dk`
covering `G.stepNeighborSet 1 Dk` with connected induced subgraph `(G.induce D')` together with
a partial edge coloring `cEar` such that every vertex in `D' \ Dk` lies on an evenly colored
acceptable `Dk`-ear within the budget `min (2 * k + 1) (iso G)`. -/
theorem exists_maximal_evenlyColored_extension {V : Type*} {G : SimpleGraph V} [Finite V]
    (hbr : IsBridgeless G) {k : ℕ} {Dk : Set V} (hDk : G.IsConnectedStepDominatingSet k Dk) :
    ∃ (D' : Set V) (cEar : Sym2 V → Option (ℕ ⊕ ℕ)),
      Dk ⊆ D' ∧ G.stepNeighborSet 1 Dk ⊆ D' ∧ (G.induce D').Connected ∧
        (∀ x ∈ D', x ∉ Dk →
          ∃ (u v : V) (p : G.Walk u v),
            IsEvenlyColoredDEar G Dk cEar p ∧ x ∈ p.support ∧ ∀ z ∈ p.support, z ∈ D') ∧
        (∀ e : Sym2 V, ∀ col : ℕ ⊕ ℕ, cEar e = some col →
          match col with
          | Sum.inl a => a < (min (2 * k + 1) (iso G) + 1) / 2
          | Sum.inr b => b < min (2 * k + 1) (iso G) / 2) := by
  obtain ⟨st, hN⟩ := exists_maximal_earGrowthCover hbr hDk
  exact ⟨st.verts, st.coloring, st.hsub, hN, st.hconn, st.heven, st.hbudget⟩

end EarCover

end Papers.arxiv_1011_0620
