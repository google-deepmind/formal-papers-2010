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

public import Papers.arxiv_1001_4987.DFJ25Blowup
public import Papers.arxiv_1001_4987.DFJ25Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected `#IS` upper bound for the DFJ02 degree-25 bipartite blowup

This module establishes the exact-permutation and factor-of-4 seeded expectation upper bound
`dfj25Graph_expected_numIS_le` on the number of independent sets in `dfj25Graph K G0 w`.

## Main results

* `Papers.arxiv_1001_4987.dfj25Graph_expected_numIS_le`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity

/-! ### Exact and seeded expected `#IS` upper bound on `dfj25Graph` -/

/-- Exact-permutation independence predicate for a subset `(SL, SR)` under vertex permutations `πV`
and cross-edge permutations `πE`. -/
private def IsDFJIndep {N0 E0len K : ℕ} (E0 : Fin E0len → Fin N0 × Fin N0)
    (πV : Fin N0 → Equiv.Perm (Fin (180 * K)))
    (πE : Fin E0len → Equiv.Perm (Fin (10 * K)))
    (SL : Fin N0 → Finset (Fin (10 * K)))
    (SR : Fin N0 → Finset (Fin (9 * K))) : Prop :=
  (∀ (u : Fin N0) (p : Fin (180 * K)),
    (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
    (⟨(πV u p).val / 20, by have := (πV u p).2; omega⟩ : Fin (9 * K)) ∉ SR u) ∧
  (∀ (e : Fin E0len) (r : Fin (10 * K)), r ∈ SL (E0 e).1 → πE e r ∉ SL (E0 e).2)

private instance {N0 E0len K : ℕ} (E0 : Fin E0len → Fin N0 × Fin N0)
    (πV : Fin N0 → Equiv.Perm (Fin (180 * K)))
    (πE : Fin E0len → Equiv.Perm (Fin (10 * K)))
    (SL : Fin N0 → Finset (Fin (10 * K)))
    (SR : Fin N0 → Finset (Fin (9 * K))) :
    Decidable (IsDFJIndep E0 πV πE SL SR) := by
  unfold IsDFJIndep; infer_instance

private theorem dfj_numIS_eq_pair_count {K : ℕ} (hK : 1 ≤ K) (G0 : Graph) (w : List Bool) :
    let N0 := G0.vertices.length
    let E0 := simpleEdgePairs G0
    let tV := dfj25VBitWidth N0 K
    let tE := dfj25EBitWidth E0.length K
    let vBits := N0 * (180 * K) * tV
    let E0f : Fin E0.length → Fin N0 × Fin N0 := fun e =>
      let h := mem_simpleEdgePairs_iff.mp (List.getElem_mem e.2)
      (⟨E0[e.val].1, h.1⟩, ⟨E0[e.val].2, h.2.1⟩)
    let πV : Fin N0 → Equiv.Perm (Fin (180 * K)) := fun u =>
      decodedPerm (180 * K) tV (w.drop (u.val * (180 * K * tV)))
    let πE : Fin E0.length → Equiv.Perm (Fin (10 * K)) := fun e =>
      decodedPerm (10 * K) tE (w.drop (vBits + e.val * (10 * K * tE)))
    numIS (dfj25Graph K G0 w) =
      (Finset.univ.filter fun p : (Fin N0 → Finset (Fin (10 * K))) ×
          (Fin N0 → Finset (Fin (9 * K))) => IsDFJIndep E0f πV πE p.1 p.2).card := by
  classical
  intro N0 E0 tV tE vBits E0f πV πE
  rw [numIS_eq_card]
  let toSet (p : (Fin N0 → Finset (Fin (10 * K))) × (Fin N0 → Finset (Fin (9 * K)))) : Finset ℕ :=
    (Finset.univ : Finset (Fin N0)).biUnion fun u =>
      ((p.1 u).image fun r => dfj25Vid K u.val false r.val) ∪
      ((p.2 u).image fun s => dfj25Vid K u.val true s.val)
  let fromSet (S : Finset ℕ) :
      (Fin N0 → Finset (Fin (10 * K))) × (Fin N0 → Finset (Fin (9 * K))) :=
    (fun u => Finset.univ.filter fun r => dfj25Vid K u.val false r.val ∈ S,
     fun u => Finset.univ.filter fun s => dfj25Vid K u.val true s.val ∈ S)
  refine (Finset.card_bij (fun p _ => toSet p) (fun p hp => ?_) (fun p₁ _ p₂ _ heq => ?_)
    (fun S hS => ?_)).symm
  · have hind := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩
    · rw [List.mem_toFinset]
      change x ∈ List.range (N0 * (19 * K))
      rw [List.mem_range]
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hxu with hL | hR
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hL
        exact dfj25Vid_lt u.2 (by simp)
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hR
        exact dfj25Vid_lt u.2 (by simp)
    · intro a ha b hb _ hadj
      rw [Graph.toSimpleGraph_adj] at hadj
      suffices hno : ∀ x y : ℕ, (x, y) ∈ (dfj25Graph K G0 w).edges →
          x ∈ toSet p → y ∈ toSet p → False by
        rcases hadj.2 with h | h
        · exact hno a b h ha hb
        · exact hno b a h hb ha
      intro x y hxy hx hy
      have hmemL : ∀ (u : Fin N0) (r : Fin (10 * K)),
          dfj25Vid K u.val false r.val ∈ toSet p → r ∈ p.1 u := by
        intro u r hmr
        obtain ⟨u', _, hu'⟩ := Finset.mem_biUnion.mp hmr
        rcases Finset.mem_union.mp hu' with hL | hR
        · obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hL
          obtain ⟨hu_eq, _, hr_eq⟩ := dfj25Vid_inj hK (by simp) (by simp) heq
          have : u' = u := Fin.ext hu_eq; subst this
          have : r' = r := Fin.ext hr_eq; subst this; exact hr'
        · obtain ⟨s', _, heq⟩ := Finset.mem_image.mp hR
          cases (dfj25Vid_inj hK (by simp) (by simp) heq).2.1
      have hmemR : ∀ (u : Fin N0) (s : Fin (9 * K)),
          dfj25Vid K u.val true s.val ∈ toSet p → s ∈ p.2 u := by
        intro u s hms
        obtain ⟨u', _, hu'⟩ := Finset.mem_biUnion.mp hms
        rcases Finset.mem_union.mp hu' with hL | hR
        · obtain ⟨r', _, heq⟩ := Finset.mem_image.mp hL
          cases (dfj25Vid_inj hK (by simp) (by simp) heq).2.1
        · obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hR
          obtain ⟨hu_eq, _, hs_eq⟩ := dfj25Vid_inj hK (by simp) (by simp) heq
          have : u' = u := Fin.ext hu_eq; subst this
          have : s' = s := Fin.ext hs_eq; subst this; exact hs'
      rcases List.mem_append.mp hxy with hvE | heE
      · obtain ⟨u, hu_rng, hp'⟩ := List.mem_flatMap.mp hvE
        obtain ⟨q, hq_rng, heq⟩ := List.mem_map.mp hp'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hu_lt : u < N0 := List.mem_range.mp hu_rng
        have hq_lt : q < 180 * K := List.mem_range.mp hq_rng
        have hperm := lehmerPermList_getD_eq_decodedPerm (180 * K) tV
          (w.drop (u * (180 * K * tV))) ⟨q, hq_lt⟩
        rw [hperm] at hy
        exact hind.1 ⟨u, hu_lt⟩ ⟨q, hq_lt⟩
          (hmemL ⟨u, hu_lt⟩ ⟨q / 18, by omega⟩ hx)
          (hmemR ⟨u, hu_lt⟩ ⟨(πV ⟨u, hu_lt⟩ ⟨q, hq_lt⟩).val / 20,
            by have := (πV ⟨u, hu_lt⟩ ⟨q, hq_lt⟩).2; omega⟩ hy)
      · obtain ⟨⟨e, idx⟩, hzi, hr'⟩ := List.mem_flatMap.mp heE
        obtain ⟨hidx_lt, he_eq⟩ := mem_zipIdx_lt_and_get hzi
        change idx < E0.length at hidx_lt
        change E0[idx]'hidx_lt = e at he_eq
        obtain ⟨r, hr_rng, heq⟩ := List.mem_map.mp hr'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hr_lt : r < 10 * K := List.mem_range.mp hr_rng
        have hperm := lehmerPermList_getD_eq_decodedPerm (10 * K) tE
          (w.drop (vBits + idx * (10 * K * tE))) ⟨r, hr_lt⟩
        rw [hperm] at hy
        have h1 : (E0f ⟨idx, hidx_lt⟩).1.val = e.1 := congrArg Prod.fst he_eq
        have h2 : (E0f ⟨idx, hidx_lt⟩).2.val = e.2 := congrArg Prod.snd he_eq
        have hx' := hmemL (E0f ⟨idx, hidx_lt⟩).1 ⟨r, hr_lt⟩ (by simpa [h1] using hx)
        have hy' := hmemL (E0f ⟨idx, hidx_lt⟩).2 (πE ⟨idx, hidx_lt⟩ ⟨r, hr_lt⟩)
          (by simpa [h2, πE] using hy)
        exact hind.2 ⟨idx, hidx_lt⟩ ⟨r, hr_lt⟩ hx' hy'
  · have hinv : ∀ p, fromSet (toSet p) = p := fun ⟨SL, SR⟩ => by
      refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
      · ext r; simp only [fromSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hm
          obtain ⟨u', _, hu'⟩ := Finset.mem_biUnion.mp hm
          rcases Finset.mem_union.mp hu' with hL | hR
          · obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hL
            obtain ⟨hu_eq, _, hr_eq⟩ :=
              dfj25Vid_inj hK (by simp) (by simp) heq
            have : u' = u := Fin.ext hu_eq; subst this
            have : r' = r := Fin.ext hr_eq; subst this; exact hr'
          · obtain ⟨s', _, heq⟩ := Finset.mem_image.mp hR
            cases (dfj25Vid_inj hK (by simp) (by simp) heq).2.1
        · intro hr
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)⟩
      · ext s; simp only [fromSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hm
          obtain ⟨u', _, hu'⟩ := Finset.mem_biUnion.mp hm
          rcases Finset.mem_union.mp hu' with hL | hR
          · obtain ⟨r', _, heq⟩ := Finset.mem_image.mp hL
            cases (dfj25Vid_inj hK (by simp) (by simp) heq).2.1
          · obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hR
            obtain ⟨hu_eq, _, hs_eq⟩ :=
              dfj25Vid_inj hK (by simp) (by simp) heq
            have : u' = u := Fin.ext hu_eq; subst this
            have : s' = s := Fin.ext hs_eq; subst this; exact hs'
        · intro hs
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩
    rw [← hinv p₁, ← hinv p₂, heq]
  · obtain ⟨hSsub, hSind⟩ := Finset.mem_filter.mp hS
    have hSsub' := Finset.mem_powerset.mp hSsub
    refine ⟨fromSet S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
    · intro u q hL hR
      have hx : dfj25Vid K u.val false (q.val / 18) ∈ S := (Finset.mem_filter.mp hL).2
      have hy : dfj25Vid K u.val true ((πV u q).val / 20) ∈ S := (Finset.mem_filter.mp hR).2
      have hne : dfj25Vid K u.val false (q.val / 18) ≠
          dfj25Vid K u.val true ((πV u q).val / 20) := fun h => by
        cases (dfj25Vid_inj hK (by simp; have := q.2; omega)
          (by simp; have := (πV u q).2; omega) h).2.1
      have hedge : (dfj25Vid K u.val false (q.val / 18),
          dfj25Vid K u.val true ((πV u q).val / 20)) ∈ (dfj25Graph K G0 w).edges := by
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨u.val, List.mem_range.mpr u.2, ?_⟩)
        refine List.mem_map.mpr ⟨q.val, List.mem_range.mpr q.2, ?_⟩
        rw [lehmerPermList_getD_eq_decodedPerm (180 * K) tV _ q]
      exact hSind hx hy hne ((Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl hedge⟩)
    · intro e r h1 h2
      have hx : dfj25Vid K (E0f e).1.val false r.val ∈ S := (Finset.mem_filter.mp h1).2
      have hy : dfj25Vid K (E0f e).2.val false (πE e r).val ∈ S := (Finset.mem_filter.mp h2).2
      have hlt_e : (E0f e).1.val < (E0f e).2.val :=
        (mem_simpleEdgePairs_iff.mp (List.getElem_mem e.2)).2.2.1
      have hne : dfj25Vid K (E0f e).1.val false r.val ≠
          dfj25Vid K (E0f e).2.val false (πE e r).val := fun h => by
        have := (dfj25Vid_inj hK (by simp) (by simp) h).1
        omega
      have hedge : (dfj25Vid K (E0f e).1.val false r.val,
          dfj25Vid K (E0f e).2.val false (πE e r).val) ∈ (dfj25Graph K G0 w).edges := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(E0[e.val], e.val), ?_, ?_⟩)
        · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem e.2]
        · refine List.mem_map.mpr ⟨r.val, List.mem_range.mpr r.2, ?_⟩
          rw [lehmerPermList_getD_eq_decodedPerm (10 * K) tE _ r]
      exact hSind hx hy hne ((Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl hedge⟩)
    · ext x
      constructor
      · intro hx
        obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hx
        rcases Finset.mem_union.mp hu with hL | hR
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hL
          exact (Finset.mem_filter.mp hr).2
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hR
          exact (Finset.mem_filter.mp hs).2
      · intro hx
        have hlt : x < N0 * (19 * K) := List.mem_range.mp (List.mem_toFinset.mp (hSsub' hx))
        have hpos19 : 0 < 19 * K := by omega
        set u := x / (19 * K)
        set rem := x % (19 * K)
        have hu_lt : u < N0 := (Nat.div_lt_iff_lt_mul hpos19).mpr hlt
        have hrem_lt : rem < 19 * K := Nat.mod_lt _ hpos19
        have hx_d : x = u * (19 * K) + rem := by
          have := Nat.div_add_mod x (19 * K); rw [mul_comm] at this; exact this.symm
        refine Finset.mem_biUnion.mpr ⟨⟨u, hu_lt⟩, Finset.mem_univ _, ?_⟩
        by_cases hrem10 : rem < 10 * K
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨rem, hrem10⟩, ?_, ?_⟩)
          · simp only [fromSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dfj25Vid_false]; rwa [← hx_d]
          · rw [dfj25Vid_false]; exact hx_d.symm
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨rem - 10 * K, by omega⟩, ?_, ?_⟩)
          · simp only [fromSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dfj25Vid_true]
            have : u * (19 * K) + (10 * K + (rem - 10 * K)) = x := by omega
            rwa [this]
          · rw [dfj25Vid_true]; dsimp only; omega

/-- Inversion symmetry for permutation-disjointness counts. -/
private theorem perm_disjoint_card_symm {n : ℕ} (X Y : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ r ∈ X, σ r ∉ Y).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ r ∈ Y, σ r ∉ X).card := by
  refine Finset.card_bij (fun σ _ => σ⁻¹) (fun σ hσ => ?_)
    (fun σ₁ _ σ₂ _ h => inv_injective h) (fun σ hσ => ⟨σ⁻¹, ?_, inv_inv σ⟩)
  · rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, fun y hy hx => ?_⟩
    have := hσ.2 (σ⁻¹ y) hx
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this hy
  · rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, fun x hx hy => ?_⟩
    have := hσ.2 (σ⁻¹ x) hy
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this hx

/-- Single-vertex gadget probability bound summed over all right subsets `SR ⊆ Fin (9 * K)`. -/
private theorem sum_right_gadget_prob_le {K : ℕ} (hK : 1 ≤ K) (SL : Finset (Fin (10 * K))) :
    ∑ SR : Finset (Fin (9 * K)),
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
        ∀ p : Fin (180 * K),
          (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL →
          (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SR).card : ℝ) /
      ((180 * K).factorial : ℝ) ≤
      (1 + (1 - (SL.card : ℝ) / (10 * K)) ^ 20) ^ (9 * K) := by
  let a : ℝ := (SL.card : ℝ) / (10 * K)
  have hterm : ∀ SR : Finset (Fin (9 * K)),
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
        ∀ p : Fin (180 * K),
          (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL →
          (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SR).card : ℝ) /
      ((180 * K).factorial : ℝ) ≤ ((1 - a) ^ 20) ^ SR.card := by
    intro SR
    let X : Finset (Fin (180 * K)) := Finset.univ.filter fun p =>
      (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL
    let Y : Finset (Fin (180 * K)) := Finset.univ.filter fun q =>
      (⟨q.val / 20, by have := q.2; omega⟩ : Fin (9 * K)) ∈ SR
    have hXcard : X.card = 18 * SL.card := by
      have hbij : X.card = (SL ×ˢ (Finset.univ : Finset (Fin 18))).card := by
        refine Finset.card_bij (fun p _ => (⟨p.val / 18, by have := p.2; omega⟩,
            ⟨p.val % 18, Nat.mod_lt _ (by omega)⟩))
          (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩)
          (fun p₁ _ p₂ _ h => Fin.ext (by
            have h1 := congrArg (fun z : Fin (10 * K) × Fin 18 => z.1.val) h
            have h2 := congrArg (fun z : Fin (10 * K) × Fin 18 => z.2.val) h
            dsimp only at h1 h2; omega))
          (fun ⟨r, m⟩ hm => ⟨⟨18 * r.val + m.val, by have := r.2; have := m.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hdiv : (18 * r.val + m.val) / 18 = r.val := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.2, add_zero]
              simpa [Fin.ext_iff, hdiv] using (Finset.mem_product.mp hm).1⟩,
            Prod.ext (Fin.ext (by
              dsimp only; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.2, add_zero]))
              (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]))⟩)
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    have hYcard : Y.card = 20 * SR.card := by
      have hbij : Y.card = (SR ×ˢ (Finset.univ : Finset (Fin 20))).card := by
        refine Finset.card_bij (fun q _ => (⟨q.val / 20, by have := q.2; omega⟩,
            ⟨q.val % 20, Nat.mod_lt _ (by omega)⟩))
          (fun q hq => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩)
          (fun q₁ _ q₂ _ h => Fin.ext (by
            have h1 := congrArg (fun z : Fin (9 * K) × Fin 20 => z.1.val) h
            have h2 := congrArg (fun z : Fin (9 * K) × Fin 20 => z.2.val) h
            dsimp only at h1 h2; omega))
          (fun ⟨s, m⟩ hm => ⟨⟨20 * s.val + m.val, by have := s.2; have := m.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hdiv : (20 * s.val + m.val) / 20 = s.val := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.2, add_zero]
              simpa [Fin.ext_iff, hdiv] using (Finset.mem_product.mp hm).1⟩,
            Prod.ext (Fin.ext (by
              dsimp only; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.2, add_zero]))
              (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]))⟩)
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
        ∀ p : Fin (180 * K),
          (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL →
          (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SR) =
        Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) => ∀ p ∈ X, π p ∉ Y := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X, Y]
    rw [hfilt, perm_disjoint_card_symm]
    have hprob := perm_disjoint_prob_le_pow (by omega : 0 < 180 * K) Y X
    rw [hXcard, hYcard] at hprob
    have hfrac : ((18 * SL.card : ℕ) : ℝ) / ((180 * K : ℕ) : ℝ) = a := by
      dsimp only [a]; push_cast; field_simp [show (K : ℝ) ≠ 0 by positivity]; ring
    rw [hfrac, pow_mul] at hprob
    exact hprob
  calc ∑ SR : Finset (Fin (9 * K)), _
      ≤ ∑ SR : Finset (Fin (9 * K)), ((1 - a) ^ 20) ^ SR.card :=
        Finset.sum_le_sum fun SR _ => hterm SR
    _ = ∑ j ∈ Finset.range (9 * K + 1),
          ((Finset.univ.filter fun SR : Finset (Fin (9 * K)) => SR.card = j).card : ℝ) *
            ((1 - a) ^ 20) ^ j := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (9 * K + 1))
          (fun SR _ => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ SR)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_congr rfl (fun SR hSR => by rw [(Finset.mem_filter.mp hSR).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j ∈ Finset.range (9 * K + 1),
          (((9 * K).choose j : ℕ) : ℝ) * ((1 - a) ^ 20) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hpow : (Finset.univ.filter fun SR : Finset (Fin (9 * K)) => SR.card = j) =
            Finset.powersetCard j (Finset.univ : Finset (Fin (9 * K))) := by
          ext SR; simp [Finset.mem_powersetCard]
        rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = (1 + (1 - a) ^ 20) ^ (9 * K) := by
        rw [add_comm (1 : ℝ), add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, mul_comm]

/-- Symmetric geometric-mean bound for a single cross-edge permutation between `X` and `Y`. -/
private theorem cross_edge_prob_le_geom {K : ℕ} (hK : 1 ≤ K)
    (X Y : Finset (Fin (10 * K))) (hX3 : 3 * K ≤ X.card) (hY3 : 3 * K ≤ Y.card) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) => ∀ r ∈ X, σ r ∉ Y).card : ℝ) /
      ((10 * K).factorial : ℝ) ≤
      Real.sqrt ((1 - (X.card : ℝ) / (10 * K)) ^ (3 * K)) *
        Real.sqrt ((1 - (Y.card : ℝ) / (10 * K)) ^ (3 * K)) := by
  have h10 : 0 < 10 * K := by omega
  have haX : 0 ≤ 1 - (X.card : ℝ) / (10 * K) := by
    have : (X.card : ℝ) ≤ 10 * K := by
      exact_mod_cast (by simpa using Finset.card_le_univ X : X.card ≤ 10 * K)
    have : (X.card : ℝ) / (10 * K) ≤ 1 := (div_le_one (by positivity)).mpr this
    linarith
  have haY : 0 ≤ 1 - (Y.card : ℝ) / (10 * K) := by
    have : (Y.card : ℝ) ≤ 10 * K := by
      exact_mod_cast (by simpa using Finset.card_le_univ Y : Y.card ≤ 10 * K)
    have : (Y.card : ℝ) / (10 * K) ≤ 1 := (div_le_one (by positivity)).mpr this
    linarith
  have hle1 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) => ∀ r ∈ X,
    σ r ∉ Y).card : ℝ) /
      ((10 * K).factorial : ℝ) ≤ (1 - (X.card : ℝ) / (10 * K)) ^ (3 * K) := by
    rw [perm_disjoint_card_symm]
    calc _ ≤ (1 - (X.card : ℝ) / ((10 * K : ℕ) : ℝ)) ^ Y.card :=
          perm_disjoint_prob_le_pow h10 Y X
      _ ≤ (1 - (X.card : ℝ) / ((10 * K : ℕ) : ℝ)) ^ (3 * K) :=
          pow_le_pow_of_le_one (by push_cast; exact haX) (by
            have : (0 : ℝ) ≤ (X.card : ℝ) / ((10 * K : ℕ) : ℝ) := by positivity
            linarith) hY3
      _ = (1 - (X.card : ℝ) / (10 * K)) ^ (3 * K) := by push_cast; rfl
  have hle2 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) => ∀ r ∈ X,
    σ r ∉ Y).card : ℝ) /
      ((10 * K).factorial : ℝ) ≤ (1 - (Y.card : ℝ) / (10 * K)) ^ (3 * K) := by
    calc _ ≤ (1 - (Y.card : ℝ) / ((10 * K : ℕ) : ℝ)) ^ X.card :=
          perm_disjoint_prob_le_pow h10 X Y
      _ ≤ (1 - (Y.card : ℝ) / ((10 * K : ℕ) : ℝ)) ^ (3 * K) :=
          pow_le_pow_of_le_one (by push_cast; exact haY) (by
            have : (0 : ℝ) ≤ (Y.card : ℝ) / ((10 * K : ℕ) : ℝ) := by positivity
            linarith) hX3
      _ = (1 - (Y.card : ℝ) / (10 * K)) ^ (3 * K) := by push_cast; rfl
  set P := ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) => ∀ r ∈ X, σ r ∉ Y).card : ℝ) /
    ((10 * K).factorial : ℝ)
  have hPnn : 0 ≤ P := by positivity
  rw [← Real.sqrt_mul (pow_nonneg haX _)]
  calc P = Real.sqrt (P * P) := (Real.sqrt_mul_self hPnn).symm
    _ ≤ Real.sqrt ((1 - (X.card : ℝ) / (10 * K)) ^ (3 * K) *
          (1 - (Y.card : ℝ) / (10 * K)) ^ (3 * K)) :=
        Real.sqrt_le_sqrt (mul_le_mul hle1 hle2 hPnn (pow_nonneg haX _))

/-- Polymorphic sum-swap and product factorization over independent finite spaces. -/
private theorem sum_filter_prod_factor {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : α → γ → δ → Prop) (Q : β → γ → Prop)
    [∀ a c d, Decidable (P a c d)] [∀ b c, Decidable (Q b c)] :
    (∑ a : α, ∑ b : β,
      ((Finset.univ.filter fun p : γ × δ => P a p.1 p.2 ∧ Q b p.1).card : ℝ)) =
    ∑ c : γ,
      (∑ d : δ, ((Finset.univ.filter fun a : α => P a c d).card : ℝ)) *
      ((Finset.univ.filter fun b : β => Q b c).card : ℝ) := by
  have hcard : ∀ a b,
      ((Finset.univ.filter fun p : γ × δ => P a p.1 p.2 ∧ Q b p.1).card : ℝ) =
      ∑ c : γ, ∑ d : δ,
        (if P a c d then (1 : ℝ) else 0) * (if Q b c then (1 : ℝ) else 0) := by
    intro a b
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp_all
  simp_rw [hcard]
  have hswap1 : ∀ a : α,
      (∑ b : β, ∑ c : γ, ∑ d : δ,
        (if P a c d then (1 : ℝ) else 0) * (if Q b c then (1 : ℝ) else 0)) =
      ∑ c : γ, ∑ d : δ, ∑ b : β,
        (if P a c d then (1 : ℝ) else 0) * (if Q b c then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]

/-- Sum-swap and independence factorization for exact uniform `(πV, πE)`. -/
private theorem dfj25_expectation_swap {N0 E0len K : ℕ}
    (E0f : Fin E0len → Fin N0 × Fin N0) :
    (∑ πV : Fin N0 → Equiv.Perm (Fin (180 * K)),
      ∑ πE : Fin E0len → Equiv.Perm (Fin (10 * K)),
        ((Finset.univ.filter fun p : (Fin N0 → Finset (Fin (10 * K))) ×
            (Fin N0 → Finset (Fin (9 * K))) => IsDFJIndep E0f πV πE p.1 p.2).card : ℝ)) /
      (((180 * K).factorial : ℝ) ^ N0 * ((10 * K).factorial : ℝ) ^ E0len) =
      ∑ SL : Fin N0 → Finset (Fin (10 * K)),
        (∏ u : Fin N0, ∑ SRu : Finset (Fin (9 * K)),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
            ∀ p : Fin (180 * K),
              (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
              (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SRu).card : ℝ) /
          ((180 * K).factorial : ℝ)) *
        (∏ e : Fin E0len,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
            ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
          ((10 * K).factorial : ℝ)) := by
  let P (πV : Fin N0 → Equiv.Perm (Fin (180 * K)))
      (SL : Fin N0 → Finset (Fin (10 * K))) (SR : Fin N0 → Finset (Fin (9 * K))) : Prop :=
    ∀ (u : Fin N0) (p : Fin (180 * K)),
      (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
      (⟨(πV u p).val / 20, by have := (πV u p).2; omega⟩ : Fin (9 * K)) ∉ SR u
  let Q (πE : Fin E0len → Equiv.Perm (Fin (10 * K)))
      (SL : Fin N0 → Finset (Fin (10 * K))) : Prop :=
    ∀ (e : Fin E0len) (r : Fin (10 * K)), r ∈ SL (E0f e).1 → πE e r ∉ SL (E0f e).2
  have hmain := sum_filter_prod_factor P Q
  have hcongr : (∑ πV : Fin N0 → Equiv.Perm (Fin (180 * K)),
      ∑ πE : Fin E0len → Equiv.Perm (Fin (10 * K)),
        ((Finset.univ.filter fun p : (Fin N0 → Finset (Fin (10 * K))) ×
            (Fin N0 → Finset (Fin (9 * K))) => IsDFJIndep E0f πV πE p.1 p.2).card : ℝ)) =
      ∑ SL : Fin N0 → Finset (Fin (10 * K)),
        (∑ SR : Fin N0 → Finset (Fin (9 * K)),
          ((Finset.univ.filter fun πV => P πV SL SR).card : ℝ)) *
        ((Finset.univ.filter fun πE => Q πE SL).card : ℝ) := by
    rw [← hmain]
    refine Finset.sum_congr rfl fun πV _ => Finset.sum_congr rfl fun πE _ => ?_
    congr 1
  rw [hcongr, Finset.sum_div]
  refine Finset.sum_congr rfl fun SL _ => ?_
  let gV (u : Fin N0) (SRu : Finset (Fin (9 * K))) : ℝ :=
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
      ∀ p : Fin (180 * K),
        (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
        (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SRu).card : ℝ)
  have hVcard : ∀ SR : Fin N0 → Finset (Fin (9 * K)),
      ((Finset.univ.filter fun πV => P πV SL SR).card : ℝ) = ∏ u : Fin N0, gV u (SR u) := by
    intro SR
    rw [← Nat.cast_prod]; congr 1
    have hpi : (Finset.univ.filter fun πV => P πV SL SR) =
        Fintype.piFinset fun u => Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
          ∀ p : Fin (180 * K),
            (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
            (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SR u := by
      ext πV; simp [P, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
  have hEcard : ((Finset.univ.filter fun πE => Q πE SL).card : ℝ) =
      ∏ e : Fin E0len, ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
        ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) := by
    rw [← Nat.cast_prod]; congr 1
    have hpi : (Finset.univ.filter fun πE => Q πE SL) =
        Fintype.piFinset fun e => Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
          ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2 := by
      ext πE; simp [Q, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
  simp_rw [hVcard, hEcard]
  rw [← Fintype.prod_sum gV, mul_div_mul_comm]
  congr 1
  · simp_rw [← Finset.sum_div]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a s)).trans (h1 a (Finset.mem_insert_self a s)))

/-- Fiber upper bound for a fixed left-subset cardinality profile `k`. -/
private theorem dfj25_profile_fiber_le {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (hnd : G0.vertices.Nodup) {α : ℕ}
    (hα : ∀ S : Finset ℕ, S ⊆ G0.vertices.toFinset →
      G0.toSimpleGraph.IsIndepSet (S : Set ℕ) → S.card ≤ α)
    (k : Fin G0.vertices.length → Fin (10 * K + 1)) :
    let N0 := G0.vertices.length
    let E0 := simpleEdgePairs G0
    let E0f : Fin E0.length → Fin N0 × Fin N0 := fun e =>
      let h := mem_simpleEdgePairs_iff.mp (List.getElem_mem e.2)
      (⟨E0[e.val].1, h.1⟩, ⟨E0[e.val].2, h.2.1⟩)
    (∑ SL ∈ Finset.univ.filter (fun SL : Fin N0 → Finset (Fin (10 * K)) =>
        ∀ u, (SL u).card = (k u).val),
      (∏ u : Fin N0, ∑ SRu : Finset (Fin (9 * K)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
          ∀ p : Fin (180 * K),
            (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
            (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SRu).card : ℝ) /
        ((180 * K).factorial : ℝ)) *
      (∏ e : Fin E0.length,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
          ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
        ((10 * K).factorial : ℝ))) ≤
      Real.exp (((9 + 1 / 400 : ℝ) * N0 + α) * K * Real.log 2) := by
  classical
  intro N0 E0 E0f
  let A : Finset (Fin N0) := Finset.univ.filter fun u => 3 * K ≤ (k u).val
  have hE_lt : ∀ e ∈ E0, e.1 < N0 ∧ e.2 < N0 ∧ e.1 < e.2 := fun e he => by
    obtain ⟨h1, h2, hlt, _⟩ := mem_simpleEdgePairs_iff.mp he; exact ⟨h1, h2, hlt⟩
  obtain ⟨M, U, hUA, hMA, hMdisj, hMU, hcov, hUind⟩ := exists_maximal_matching E0 hE_lt A
  -- `U` maps injectively to an independent set of `G₀`, hence `U.card ≤ α`.
  have hU_le_α : U.card ≤ α := by
    let S0 : Finset ℕ := U.image fun u => G0.vertices[u.val]
    have hS0_card : S0.card = U.card :=
      Finset.card_image_of_injOn fun u₁ _ u₂ _ h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
    have hS0_sub : S0 ⊆ G0.vertices.toFinset := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (List.getElem_mem u.2)
    have hS0_ind : G0.toSimpleGraph.IsIndepSet (S0 : Set ℕ) := by
      intro x hx y hy hne hadj
      obtain ⟨u₁, hu1, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u₂, hu2, rfl⟩ := Finset.mem_image.mp hy
      have hu_ne : u₁.val ≠ u₂.val := fun h => hne (by congr 1)
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · have hm : (u₁.val, u₂.val) ∈ E0 :=
          mem_simpleEdgePairs_iff.mpr ⟨u₁.2, u₂.2, hlt, hadj⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
        have h1 : (⟨E0[idx].1, (hE_lt _ (List.getElem_mem hidx)).1⟩ : Fin N0) = u₁ :=
          Fin.ext (by simp [hget])
        have h2 : (⟨E0[idx].2, (hE_lt _ (List.getElem_mem hidx)).2.1⟩ : Fin N0) = u₂ :=
          Fin.ext (by simp [hget])
        exact hUind ⟨idx, hidx⟩ ⟨h1 ▸ hu1, h2 ▸ hu2⟩
      · have hm : (u₂.val, u₁.val) ∈ E0 :=
          mem_simpleEdgePairs_iff.mpr ⟨u₂.2, u₁.2, hgt, hadj.symm⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
        have h1 : (⟨E0[idx].1, (hE_lt _ (List.getElem_mem hidx)).1⟩ : Fin N0) = u₂ :=
          Fin.ext (by simp [hget])
        have h2 : (⟨E0[idx].2, (hE_lt _ (List.getElem_mem hidx)).2.1⟩ : Fin N0) = u₁ :=
          Fin.ext (by simp [hget])
        exact hUind ⟨idx, hidx⟩ ⟨h1 ▸ hu2, h2 ▸ hu1⟩
    rw [← hS0_card]; exact hα S0 hS0_sub hS0_ind
  -- Bound each `SL` in the fiber uniformly!
  let aVal (u : Fin N0) : ℝ := ((k u).val : ℝ) / (10 * K)
  let matchedVerts : Finset (Fin N0) := Finset.univ.filter fun u =>
    ∃ e ∈ M, u.val = E0[e.val].1 ∨ u.val = E0[e.val].2
  have hM_prod : (∏ e ∈ M,
      Real.sqrt ((1 - aVal (E0f e).1) ^ (3 * K)) *
        Real.sqrt ((1 - aVal (E0f e).2) ^ (3 * K))) =
      ∏ u ∈ matchedVerts, Real.sqrt ((1 - aVal u) ^ (3 * K)) := by
    have hmv_eq : matchedVerts =
      M.biUnion fun e => ({(E0f e).1, (E0f e).2} : Finset (Fin N0)) := by
      ext u
      simp only [matchedVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, E0f]
    rw [hmv_eq, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun e _ => ?_
      have hne : (E0f e).1 ≠ (E0f e).2 := fun h => by
        have := (hE_lt _ (List.getElem_mem e.2)).2.2
        have hv := congrArg Fin.val h; dsimp only [E0f] at hv; omega
      rw [Finset.prod_pair hne]
    · intro e₁ h1 e₂ h2 hne
      exact Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have hd := hMdisj e₁ h1 e₂ h2 hne
        rw [Finset.disjoint_left] at hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        apply hd (a := u.val)
        · rcases hu1 with rfl | rfl <;> simp [E0f]
        · rcases hu2 with rfl | rfl <;> simp [E0f]
  -- If any matched vertex has `k u = 10 * K`, every `SL` in the fiber has cross-edge prob `0`!
  by_cases hfull : ∃ u ∈ matchedVerts, (k u).val = 10 * K
  · obtain ⟨u0, hu0, hkfull⟩ := hfull
    obtain ⟨e0, he0M, he0u⟩ := (Finset.mem_filter.mp hu0).2
    have hzero : ∀ SL ∈ Finset.univ.filter (fun SL : Fin N0 → Finset (Fin (10 * K)) =>
        ∀ u, (SL u).card = (k u).val),
        (∏ e : Fin E0.length,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
            ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
          ((10 * K).factorial : ℝ)) = 0 := by
      intro SL hSL
      have hcard := (Finset.mem_filter.mp hSL).2
      refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
      have h1A := (Finset.mem_filter.mp (hMA e0 he0M).1).2
      have h2A := (Finset.mem_filter.mp (hMA e0 he0M).2).2
      have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
          ∀ r ∈ SL (E0f e0).1, σ r ∉ SL (E0f e0).2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ hdis
        rcases he0u with h1 | h2
        · have heq : (E0f e0).1 = u0 := Fin.ext h1.symm
          have hSL1 : SL (E0f e0).1 = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [hcard, heq, hkfull, Fintype.card_fin])
          have hne2 : (SL (E0f e0).2).Nonempty := Finset.card_pos.mp (by
            rw [hcard]; dsimp only [E0f]; omega)
          obtain ⟨y, hy⟩ := hne2
          exact hdis (σ⁻¹ y) (by rw [hSL1]; exact Finset.mem_univ _) (by simpa using hy)
        · have heq : (E0f e0).2 = u0 := Fin.ext h2.symm
          have hSL2 : SL (E0f e0).2 = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [hcard, heq, hkfull, Fintype.card_fin])
          have hne1 : (SL (E0f e0).1).Nonempty := Finset.card_pos.mp (by
            rw [hcard]; dsimp only [E0f]; omega)
          obtain ⟨x, hx⟩ := hne1
          exact hdis x hx (by rw [hSL2]; exact Finset.mem_univ _)
      simp [hemp]
    have hsum0 : (∑ SL ∈ Finset.univ.filter (fun SL : Fin N0 → Finset (Fin (10 * K)) =>
        ∀ u, (SL u).card = (k u).val),
      (∏ u : Fin N0, ∑ SRu : Finset (Fin (9 * K)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
          ∀ p : Fin (180 * K),
            (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
            (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SRu).card : ℝ) /
        ((180 * K).factorial : ℝ)) *
      (∏ e : Fin E0.length,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
          ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
        ((10 * K).factorial : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun SL hSL => by rw [hzero SL hSL, mul_zero]
    rw [hsum0]; exact (Real.exp_pos _).le
  · push Not at hfull
    have hterm_SL : ∀ SL ∈ Finset.univ.filter (fun SL : Fin N0 → Finset (Fin (10 * K)) =>
        ∀ u, (SL u).card = (k u).val),
        (∏ u : Fin N0, ∑ SRu : Finset (Fin (9 * K)),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
            ∀ p : Fin (180 * K),
              (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
              (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SRu).card : ℝ) /
          ((180 * K).factorial : ℝ)) *
        (∏ e : Fin E0.length,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
            ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
          ((10 * K).factorial : ℝ)) ≤
        (∏ u : Fin N0, (1 + (1 - aVal u) ^ 20) ^ (9 * K)) *
        (∏ u ∈ matchedVerts, Real.sqrt ((1 - aVal u) ^ (3 * K))) := by
      intro SL hSL
      have hcard := (Finset.mem_filter.mp hSL).2
      have hVle : (∏ u : Fin N0, ∑ SRu : Finset (Fin (9 * K)),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin (180 * K)) =>
            ∀ p : Fin (180 * K),
              (⟨p.val / 18, by have := p.2; omega⟩ : Fin (10 * K)) ∈ SL u →
              (⟨(π p).val / 20, by have := (π p).2; omega⟩ : Fin (9 * K)) ∉ SRu).card : ℝ) /
          ((180 * K).factorial : ℝ)) ≤
          ∏ u : Fin N0, (1 + (1 - aVal u) ^ 20) ^ (9 * K) := by
        refine real_prod_le_prod Finset.univ (fun u _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun u _ => ?_
        simpa [aVal, hcard u] using sum_right_gadget_prob_le hK (SL u)
      have hEle : (∏ e : Fin E0.length,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
            ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
          ((10 * K).factorial : ℝ)) ≤
          ∏ u ∈ matchedVerts, Real.sqrt ((1 - aVal u) ^ (3 * K)) := by
        rw [← hM_prod]
        have hsub_prod : (∏ e : Fin E0.length,
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
              ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
            ((10 * K).factorial : ℝ)) ≤
            ∏ e ∈ M, ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
              ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
            ((10 * K).factorial : ℝ) := by
          let fE : Fin E0.length → ℝ := fun e =>
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin (10 * K)) =>
              ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2).card : ℝ) /
            ((10 * K).factorial : ℝ)
          have hle1 : ∀ e : Fin E0.length, fE e ≤ 1 := fun e => by
            dsimp only [fE]
            rw [div_le_one (by positivity)]
            have := Finset.card_filter_le (Finset.univ : Finset (Equiv.Perm (Fin (10 * K))))
              (fun σ => ∀ r ∈ SL (E0f e).1, σ r ∉ SL (E0f e).2)
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
            exact_mod_cast this
          change ∏ e ∈ (Finset.univ : Finset (Fin E0.length)), fE e ≤ ∏ e ∈ M, fE e
          calc (∏ e ∈ (Finset.univ : Finset (Fin E0.length)), fE e)
              = (∏ e ∈ M, fE e) * (∏ e ∈ Finset.univ \ M, fE e) := by
                rw [← Finset.prod_union disjoint_sdiff_self_right,
                  Finset.union_sdiff_of_subset (Finset.subset_univ M)]
            _ ≤ (∏ e ∈ M, fE e) * 1 :=
                mul_le_mul_of_nonneg_left
                  ((real_prod_le_prod (Finset.univ \ M) (fun _ _ => by positivity)
                    (fun e _ => hle1 e)).trans_eq Finset.prod_const_one)
                  (Finset.prod_nonneg fun _ _ => by positivity)
            _ = ∏ e ∈ M, fE e := mul_one _
        refine hsub_prod.trans (real_prod_le_prod M (fun _ _ => by positivity) fun e he => ?_)
        have h1A := (Finset.mem_filter.mp (hMA e he).1).2
        have h2A := (Finset.mem_filter.mp (hMA e he).2).2
        simpa [aVal, hcard] using cross_edge_prob_le_geom hK (SL (E0f e).1) (SL (E0f e).2)
          (by rw [hcard]; exact h1A) (by rw [hcard]; exact h2A)
      exact mul_le_mul hVle hEle (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun u _ => by
          have ha1 : aVal u ≤ 1 := (div_le_one (by positivity)).mpr
            (by exact_mod_cast Nat.lt_succ_iff.mp (k u).2)
          positivity)
    have hfib_card : ((Finset.univ.filter fun SL : Fin N0 → Finset (Fin (10 * K)) =>
        ∀ u, (SL u).card = (k u).val).card : ℝ) =
        ∏ u : Fin N0, (((10 * K).choose (k u).val : ℕ) : ℝ) := by
      rw [← Nat.cast_prod]; congr 1
      have hpi : (Finset.univ.filter fun SL : Fin N0 → Finset (Fin (10 * K)) =>
          ∀ u, (SL u).card = (k u).val) =
          Fintype.piFinset fun u => Finset.powersetCard (k u).val
            (Finset.univ : Finset (Fin (10 * K))) := by
        ext SL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_powersetCard, Finset.subset_univ]
        rfl
      rw [hpi, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun u _ => by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    -- Combine per-vertex bounds via `dfjF_unmatched_le`, `dfjF_indep_le`, `dfjF_matched_le`!
    have hper_u : ∀ u : Fin N0,
        (((10 * K).choose (k u).val : ℕ) : ℝ) * (1 + (1 - aVal u) ^ 20) ^ (9 * K) *
          (if u ∈ matchedVerts then Real.sqrt ((1 - aVal u) ^ (3 * K)) else 1) ≤
        Real.exp (((9 + 1 / 400 : ℝ) + (if u ∈ U then 1 else 0)) * K * Real.log 2) := by
      intro u
      have hku_le : (k u).val ≤ 10 * K := Nat.lt_succ_iff.mp (k u).2
      have ha0 : 0 ≤ aVal u := by positivity
      have ha1 : aVal u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hku_le)
      have hch : (((10 * K).choose (k u).val : ℕ) : ℝ) ≤
          Real.exp (10 * K * binEnt (aVal u)) := by
        have := choose_le_exp_binEnt hku_le
        simpa [aVal, Nat.cast_mul, Nat.cast_ofNat] using this
      have h9 : (1 + (1 - aVal u) ^ 20) ^ (9 * K) =
          Real.exp (9 * K * Real.log (1 + (1 - aVal u) ^ 20)) := by
        have hpos : 0 < 1 + (1 - aVal u) ^ 20 := by positivity
        rw [← Real.exp_log (pow_pos hpos (9 * K)), Real.log_pow]; push_cast; rfl
      have hprod1 : (((10 * K).choose (k u).val : ℕ) : ℝ) * (1 + (1 - aVal u) ^ 20) ^ (9 * K) ≤
          Real.exp (K * dfjF (aVal u)) := by
        rw [h9]
        calc _ ≤ Real.exp (10 * K * binEnt (aVal u)) *
              Real.exp (9 * K * Real.log (1 + (1 - aVal u) ^ 20)) := by gcongr
          _ = Real.exp (K * dfjF (aVal u)) := by
            rw [← Real.exp_add, dfjF_eq]; congr 1; ring
      by_cases hm : u ∈ matchedVerts
      · have hnotU : u ∉ U := fun huU => by
          obtain ⟨e, heM, heu⟩ := (Finset.mem_filter.mp hm).2
          rcases heu with h1 | h2
          · exact (hMU e heM u huU).1 h1
          · exact (hMU e heM u huU).2 h2
        have huA : u ∈ A := by
          obtain ⟨e, heM, heu⟩ := (Finset.mem_filter.mp hm).2
          rcases heu with h1 | h2
          · have : u = ⟨E0[e.val].1, (hE_lt _ (List.getElem_mem e.2)).1⟩ := Fin.ext h1
            exact this ▸ (hMA e heM).1
          · have : u = ⟨E0[e.val].2, (hE_lt _ (List.getElem_mem e.2)).2.1⟩ := Fin.ext h2
            exact this ▸ (hMA e heM).2
        have ha3 : 3 / 10 ≤ aVal u := by
          have hk3 : 3 * K ≤ (k u).val := (Finset.mem_filter.mp huA).2
          rw [show (3 / 10 : ℝ) =
            (3 * K : ℝ) / (10 * K) by field_simp [show (K : ℝ) ≠ 0 by positivity]]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hk3) (by positivity)
        have halt1 : aVal u < 1 := by
          have hne : (k u).val ≠ 10 * K := hfull u hm
          have hlt : (k u).val < 10 * K := lt_of_le_of_ne hku_le hne
          exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
        have hsqrt : Real.sqrt ((1 - aVal u) ^ (3 * K)) =
            Real.exp (K * ((3 / 2 : ℝ) * Real.log (1 - aVal u))) := by
          have hpos : 0 < 1 - aVal u := by linarith
          rw [Real.sqrt_eq_rpow, ← Real.exp_log (pow_pos hpos _), ← Real.exp_mul, Real.log_pow]
          congr 1; push_cast; ring
        simp only [hm, hnotU, ↓reduceIte]
        calc _ ≤ Real.exp (K * dfjF (aVal u)) * Real.sqrt ((1 - aVal u) ^ (3 * K)) := by
              gcongr
          _ = Real.exp (K * (dfjF (aVal u) + (3 / 2 : ℝ) * Real.log (1 - aVal u))) := by
              rw [hsqrt, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (((9 + 1 / 400 : ℝ) + 0) * K * Real.log 2) := by
              apply Real.exp_le_exp.mpr
              have hb := dfjF_matched_le ha3 halt1
              have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              have hKnn : (0 : ℝ) ≤ K := by positivity
              nlinarith
      · simp only [hm, ↓reduceIte, mul_one]
        by_cases huU : u ∈ U
        · simp only [huU, ↓reduceIte]
          have huA := hUA huU
          have ha3 : 3 / 10 ≤ aVal u := by
            have hk3 : 3 * K ≤ (k u).val := (Finset.mem_filter.mp huA).2
            rw [show (3 / 10 : ℝ) =
              (3 * K : ℝ) / (10 * K) by field_simp [show (K : ℝ) ≠ 0 by positivity]]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hk3) (by positivity)
          refine hprod1.trans (Real.exp_le_exp.mpr ?_)
          have hb := dfjF_indep_le ha3 ha1
          have hKnn : (0 : ℝ) ≤ K := by positivity
          nlinarith
        · simp only [huU, ↓reduceIte]
          have hnotA : u ∉ A := fun huA => by
            rcases hcov u huA with hU' | hM'
            · exact huU hU'
            · exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
          have ha3 : aVal u ≤ 3 / 10 := by
            have hk3 : (k u).val < 3 * K := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA
              exact hnotA
            rw [show (3 / 10 : ℝ) =
              (3 * K : ℝ) / (10 * K) by field_simp [show (K : ℝ) ≠ 0 by positivity]]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hk3.le) (by positivity)
          refine hprod1.trans (Real.exp_le_exp.mpr ?_)
          have hb := dfjF_unmatched_le ha0 ha3
          have hKnn : (0 : ℝ) ≤ K := by positivity
          nlinarith
    calc ∑ SL ∈ Finset.univ.filter (fun SL : Fin N0 → Finset (Fin (10 * K)) =>
            ∀ u, (SL u).card = (k u).val), _
        ≤ ∑ _SL ∈ Finset.univ.filter (fun SL : Fin N0 → Finset (Fin (10 * K)) =>
            ∀ u, (SL u).card = (k u).val),
            ((∏ u : Fin N0, (1 + (1 - aVal u) ^ 20) ^ (9 * K)) *
              (∏ u ∈ matchedVerts, Real.sqrt ((1 - aVal u) ^ (3 * K)))) :=
          Finset.sum_le_sum hterm_SL
      _ = (∏ u : Fin N0, (((10 * K).choose (k u).val : ℕ) : ℝ)) *
            (∏ u : Fin N0, (1 + (1 - aVal u) ^ 20) ^ (9 * K)) *
            (∏ u : Fin N0, if u ∈ matchedVerts then Real.sqrt ((1 -
              aVal u) ^ (3 * K)) else 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hfib_card, Finset.prod_ite, Finset.prod_const_one,
            mul_one, mul_assoc]
          congr 2; congr 1; ext u; simp
      _ = ∏ u : Fin N0, ((((10 * K).choose (k u).val : ℕ) : ℝ) *
            (1 + (1 - aVal u) ^ 20) ^ (9 * K) *
            (if u ∈ matchedVerts then Real.sqrt ((1 - aVal u) ^ (3 * K)) else 1)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ ≤ ∏ u : Fin N0, Real.exp (((9 + 1 / 400 : ℝ) +
        (if u ∈ U then 1 else 0)) * K * Real.log 2) :=
          real_prod_le_prod Finset.univ (fun u _ => by
            have ha1 : aVal u ≤ 1 := (div_le_one (by positivity)).mpr
              (by exact_mod_cast Nat.lt_succ_iff.mp (k u).2)
            split_ifs <;> positivity) fun u _ => hper_u u
      _ = Real.exp (((9 + 1 / 400 : ℝ) * N0 + U.card) * K * Real.log 2) := by
          rw [← Real.exp_sum]
          congr 1
          rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          ring
      _ ≤ Real.exp (((9 + 1 / 400 : ℝ) * N0 + α) * K * Real.log 2) := by
          apply Real.exp_le_exp.mpr
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          gcongr

/-- Exact expectation upper bound over independent uniform `(πV, πE)`. -/
private theorem dfj25_exact_expectation_le {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (hnd : G0.vertices.Nodup) {α : ℕ}
    (hα : ∀ S : Finset ℕ, S ⊆ G0.vertices.toFinset →
      G0.toSimpleGraph.IsIndepSet (S : Set ℕ) → S.card ≤ α) :
    let N0 := G0.vertices.length
    let E0 := simpleEdgePairs G0
    let E0f : Fin E0.length → Fin N0 × Fin N0 := fun e =>
      let h := mem_simpleEdgePairs_iff.mp (List.getElem_mem e.2)
      (⟨E0[e.val].1, h.1⟩, ⟨E0[e.val].2, h.2.1⟩)
    (∑ πV : Fin N0 → Equiv.Perm (Fin (180 * K)),
      ∑ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)),
        ((Finset.univ.filter fun p : (Fin N0 → Finset (Fin (10 * K))) ×
            (Fin N0 → Finset (Fin (9 * K))) => IsDFJIndep E0f πV πE p.1 p.2).card : ℝ)) /
      (((180 * K).factorial : ℝ) ^ N0 * ((10 * K).factorial : ℝ) ^ E0.length) ≤
      ((10 * K + 1 : ℕ) : ℝ) ^ N0 *
        Real.exp (((9 + 1 / 400 : ℝ) * N0 + α) * K * Real.log 2) := by
  classical
  intro N0 E0 E0f
  rw [dfj25_expectation_swap E0f]
  -- Sum over all `(10 * K + 1) ^ N0` cardinality profiles `k`!
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun (SL : Fin N0 → Finset (Fin (10 * K))) (u : Fin N0) =>
      (⟨(SL u).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (SL u))⟩ :
        Fin (10 * K + 1)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc ∑ k : Fin N0 → Fin (10 * K + 1), _
      ≤ ∑ _k : Fin N0 → Fin (10 * K + 1),
          Real.exp (((9 + 1 / 400 : ℝ) * N0 + α) * K * Real.log 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfilt : (Finset.univ.filter fun SL : Fin N0 → Finset (Fin (10 * K)) =>
            (fun u => (⟨(SL u).card, Nat.lt_succ_of_le
              (by simpa using Finset.card_le_univ (SL u))⟩ : Fin (10 * K + 1))) = k) =
            Finset.univ.filter fun SL : Fin N0 → Finset (Fin (10 * K)) =>
              ∀ u, (SL u).card = (k u).val := by
          ext SL; simp [funext_iff, Fin.ext_iff]
        rw [hfilt]
        exact dfj25_profile_fiber_le hK hnd hα k
    _ = ((10 * K + 1 : ℕ) : ℝ) ^ N0 *
          Real.exp (((9 + 1 / 400 : ℝ) * N0 + α) * K * Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- Main seeded expectation bound for `dfj25Graph K G0` via double application of
`seeded_uniform_perms_expectation_le` (factor `4` over the exact expectation). -/
theorem dfj25Graph_expected_numIS_le {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (hnd : G0.vertices.Nodup) {α : ℕ}
    (hα : ∀ S : Finset ℕ, S ⊆ G0.vertices.toFinset →
      G0.toSimpleGraph.IsIndepSet (S : Set ℕ) → S.card ≤ α) :
    (∑ w : Fin (dfj25SeedLen K G0) → Bool, (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ)) /
      (2 : ℝ) ^ (dfj25SeedLen K G0) ≤
      4 * ((10 * K + 1 : ℕ) : ℝ) ^ G0.vertices.length *
        Real.exp (((9 + 1 / 400 : ℝ) * G0.vertices.length + α) * K * Real.log 2) := by
  classical
  set N0 := G0.vertices.length
  set E0 := simpleEdgePairs G0
  set tV := dfj25VBitWidth N0 K
  set tE := dfj25EBitWidth E0.length K
  set L1 := dfj25VBits K G0
  set L2 := dfj25EBits K G0
  let E0f : Fin E0.length → Fin N0 × Fin N0 := fun e =>
    let h := mem_simpleEdgePairs_iff.mp (List.getElem_mem e.2)
    (⟨E0[e.val].1, h.1⟩, ⟨E0[e.val].2, h.2.1⟩)
  let countP (πV : Fin N0 → Equiv.Perm (Fin (180 * K)))
      (πE : Fin E0.length → Equiv.Perm (Fin (10 * K))) : ℝ :=
    ((Finset.univ.filter fun p : (Fin N0 → Finset (Fin (10 * K))) ×
        (Fin N0 → Finset (Fin (9 * K))) => IsDFJIndep E0f πV πE p.1 p.2).card : ℝ)
  let decV (w1 : Fin L1 → Bool) : Fin N0 → Equiv.Perm (Fin (180 * K)) := fun u =>
    lehmerEquiv (180 * K) fun i : Fin (180 * K) =>
      ⟨msbVal (((List.ofFn w1).drop ((u.val * (180 * K) + i.val) * tV)).take tV) %
          (180 * K - i.val), Nat.mod_lt _ (by omega)⟩
  let decE (w2 : Fin L2 → Bool) : Fin E0.length → Equiv.Perm (Fin (10 * K)) := fun e =>
    lehmerEquiv (10 * K) fun i : Fin (10 * K) =>
      ⟨msbVal (((List.ofFn w2).drop ((e.val * (10 * K) + i.val) * tE)).take tE) %
          (10 * K - i.val), Nat.mod_lt _ (by omega)⟩
  -- Split `Fin (L1 + L2) → Bool ≃ (Fin L1 → Bool) × (Fin L2 → Bool)`.
  let splitEquiv : (Fin (L1 + L2) → Bool) ≃ (Fin L1 → Bool) × (Fin L2 → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨L1 + j.val, by omega⟩)
      invFun := fun p k => if h : k.val < L1 then p.1 ⟨k.val, h⟩
        else p.2 ⟨k.val - L1, by omega⟩
      left_inv := fun w => funext fun k => by
        by_cases h : k.val < L1
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨w1, w2⟩ => Prod.ext
        (funext fun i => by simp [i.2])
        (funext fun j => by
          have hnot : ¬ L1 + j.val < L1 := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega) }
  have hofFn_split : ∀ w : Fin (L1 + L2) → Bool,
      List.ofFn w = List.ofFn (splitEquiv w).1 ++ List.ofFn (splitEquiv w).2 := fun w => by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    by_cases h : i < L1
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact h)]; simp [splitEquiv]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, splitEquiv, Equiv.coe_fn_mk]
      congr 1; apply Fin.ext; dsimp only; omega
  have hmatch : ∀ w : Fin (L1 + L2) → Bool,
      (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ) =
        countP (decV (splitEquiv w).1) (decE (splitEquiv w).2) := by
    intro w
    rw [dfj_numIS_eq_pair_count hK G0 (List.ofFn w)]
    dsimp only [countP]
    congr 1; congr 1; congr 1; funext p
    have hVeq : (fun u : Fin N0 => decodedPerm (180 * K) tV
          ((List.ofFn w).drop (u.val * (180 * K * tV)))) = decV (splitEquiv w).1 := by
      funext u; rw [decodedPerm_eq]; dsimp only [decV]; congr 1; funext i; apply Fin.ext
      congr 1; congr 1
      rw [hofFn_split w, List.drop_drop]
      have hmul : u.val * (180 * K * tV) + i.val * tV = (u.val * (180 * K) + i.val) * tV := by ring
      rw [hmul, List.drop_append_of_le_length, List.take_append_of_le_length]
      · simp only [List.length_drop, List.length_ofFn]
        have h1 : (i.val + 1) * tV ≤ 180 * K * tV := Nat.mul_le_mul_right tV i.2
        have h2 : (u.val + 1) * (180 * K * tV) ≤ N0 * (180 * K * tV) :=
          Nat.mul_le_mul_right _ u.2
        rw [Nat.add_mul, one_mul] at h1 h2
        have hL1 : L1 = N0 * (180 * K * tV) := dfj25VBits_eq_mul K G0
        have hle : (u.val * (180 * K) + i.val) * tV + tV ≤ L1 := by nlinarith
        omega
      · simp only [List.length_ofFn]
        have h1 : (i.val + 1) * tV ≤ 180 * K * tV := Nat.mul_le_mul_right tV i.2
        have h2 : (u.val + 1) * (180 * K * tV) ≤ N0 * (180 * K * tV) :=
          Nat.mul_le_mul_right _ u.2
        rw [Nat.add_mul, one_mul] at h1 h2
        have hL1 : L1 = N0 * (180 * K * tV) := dfj25VBits_eq_mul K G0
        nlinarith
    have hEeq : (fun e : Fin E0.length => decodedPerm (10 * K) tE
          ((List.ofFn w).drop (L1 + e.val * (10 * K * tE)))) = decE (splitEquiv w).2 := by
      funext e; rw [decodedPerm_eq]; dsimp only [decE]; congr 1; funext i; apply Fin.ext
      congr 1; congr 1
      rw [hofFn_split w, List.drop_drop]
      have hadd : L1 + e.val * (10 * K * tE) + i.val * tE =
          L1 + (e.val * (10 * K) + i.val) * tE := by ring
      rw [hadd, List.drop_append]
      have hnil : List.drop (L1 + (e.val * (10 * K) + i.val) * tE) (List.ofFn (splitEquiv w).1) =
          [] := List.drop_eq_nil_of_le (by simp)
      rw [hnil, List.length_ofFn, Nat.add_sub_cancel_left, List.nil_append]
    exact congrArg (fun x => IsDFJIndep E0f x _ p.1 p.2) hVeq ▸
      congrArg (fun y => IsDFJIndep E0f _ y p.1 p.2) hEeq
  -- Bit-width conditions for both `seeded_uniform_perms_expectation_le` calls!
  have htV_cond : 2 * (N0 * (180 * K)) * (180 * K) ≤ 2 ^ tV := by
    have hN : N0 ≤ 2 ^ N0 := Nat.le_of_lt Nat.lt_two_pow_self
    have hK2 : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    calc 2 * (N0 * (180 * K)) * (180 * K) = 64800 * N0 * K * K := by ring
      _ ≤ 65536 * 2 ^ N0 * 2 ^ K * 2 ^ K := by
          have : 64800 * N0 ≤ 65536 * 2 ^ N0 := Nat.mul_le_mul (by omega) hN
          have : 64800 * N0 * K ≤ 65536 * 2 ^ N0 * 2 ^ K := Nat.mul_le_mul this hK2
          exact Nat.mul_le_mul this hK2
      _ = 2 ^ (N0 + 2 * K + 16) := by
          rw [pow_add, pow_add, two_mul, pow_add]; norm_num; ring
  have htE_cond : 2 * (E0.length * (10 * K)) * (10 * K) ≤ 2 ^ tE := by
    have hE : E0.length ≤ 2 ^ E0.length := Nat.le_of_lt Nat.lt_two_pow_self
    have hK2 : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    calc 2 * (E0.length * (10 * K)) * (10 * K) = 200 * E0.length * K * K := by ring
      _ ≤ 256 * 2 ^ E0.length * 2 ^ K * 2 ^ K := by
          have : 200 * E0.length ≤ 256 * 2 ^ E0.length := Nat.mul_le_mul (by omega) hE
          have : 200 * E0.length * K ≤ 256 * 2 ^ E0.length * 2 ^ K := Nat.mul_le_mul this hK2
          exact Nat.mul_le_mul this hK2
      _ = 2 ^ (E0.length + 2 * K + 8) := by
          rw [pow_add, pow_add, two_mul, pow_add]; norm_num; ring
  have hsum_split : (∑ w : Fin (L1 + L2) → Bool, (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ)) /
        (2 : ℝ) ^ (L1 + L2) =
      (∑ w1 : Fin L1 → Bool,
        (∑ w2 : Fin L2 → Bool, countP (decV w1) (decE w2)) / (2 : ℝ) ^ L2) / (2 : ℝ) ^ L1 := by
    simp_rw [hmatch]
    rw [Equiv.sum_comp splitEquiv (g := fun p => countP (decV p.1) (decE p.2)),
      Fintype.sum_prod_type, pow_add, mul_comm ((2 : ℝ) ^ L1), ← div_div, Finset.sum_div]
  change (∑ w : Fin (L1 + L2) → Bool, (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ)) /
      (2 : ℝ) ^ (L1 + L2) ≤ _
  rw [hsum_split]
  have hstep1 : ∀ w1 : Fin L1 → Bool,
      (∑ w2 : Fin L2 → Bool, countP (decV w1) (decE w2)) / (2 : ℝ) ^ L2 ≤
        2 * ((∑ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)), countP (decV w1) πE) /
          ((10 * K).factorial : ℝ) ^ E0.length) := fun w1 =>
    seeded_uniform_perms_expectation_le htE_cond (fun πE => countP (decV w1) πE)
      (fun _ => by positivity)
  have hstep2 : ∀ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)),
      (∑ w1 : Fin L1 → Bool, countP (decV w1) πE) / (2 : ℝ) ^ L1 ≤
        2 * ((∑ πV : Fin N0 → Equiv.Perm (Fin (180 * K)), countP πV πE) /
          ((180 * K).factorial : ℝ) ^ N0) := fun πE =>
    seeded_uniform_perms_expectation_le htV_cond (fun πV => countP πV πE)
      (fun _ => by positivity)
  have hcombine : (∑ w1 : Fin L1 → Bool,
        (∑ w2 : Fin L2 → Bool, countP (decV w1) (decE w2)) / (2 : ℝ) ^ L2) / (2 : ℝ) ^ L1 ≤
      4 * ((∑ πV : Fin N0 → Equiv.Perm (Fin (180 * K)),
        ∑ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)), countP πV πE) /
        (((180 * K).factorial : ℝ) ^ N0 * ((10 * K).factorial : ℝ) ^ E0.length)) := by
    calc (∑ w1 : Fin L1 → Bool,
          (∑ w2 : Fin L2 → Bool, countP (decV w1) (decE w2)) / (2 : ℝ) ^ L2) / (2 : ℝ) ^ L1
        ≤ (∑ w1 : Fin L1 → Bool, 2 * ((∑ πE, countP (decV w1) πE) /
            ((10 * K).factorial : ℝ) ^ E0.length)) / (2 : ℝ) ^ L1 := by
          gcongr with w1; exact hstep1 w1
      _ = 2 * ((∑ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)),
            (∑ w1 : Fin L1 → Bool, countP (decV w1) πE) / (2 : ℝ) ^ L1) /
            ((10 * K).factorial : ℝ) ^ E0.length) := by
          rw [← Finset.mul_sum, mul_div_assoc]
          congr 1
          rw [← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
      _ ≤ 2 * ((∑ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)),
            2 * ((∑ πV, countP πV πE) / ((180 * K).factorial : ℝ) ^ N0)) /
            ((10 * K).factorial : ℝ) ^ E0.length) := by
          gcongr with πE; exact hstep2 πE
      _ = 4 * ((∑ πV : Fin N0 → Equiv.Perm (Fin (180 * K)),
            ∑ πE : Fin E0.length → Equiv.Perm (Fin (10 * K)), countP πV πE) /
            (((180 * K).factorial : ℝ) ^ N0 * ((10 * K).factorial : ℝ) ^ E0.length)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
          ring
  refine hcombine.trans ?_
  have hexact := dfj25_exact_expectation_le hK hnd hα
  have h4 := mul_le_mul_of_nonneg_left hexact (by norm_num : (0 : ℝ) ≤ 4)
  linarith

end Papers.arxiv_1001_4987
