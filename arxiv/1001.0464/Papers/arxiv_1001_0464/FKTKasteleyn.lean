module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.FKTKasteleynEuler

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kasteleyn's Pfaffian Matching Theorem

Proves Kasteleyn's Pfaffian matching theorem (`pfaffian_kasteleyn_eq`) for loopless multigraphs
equipped with a componentwise numerically genus-zero rotation system and Kasteleyn orientation:

* `pfaffian_kasteleyn_eq`: for any Kasteleyn orientation `orient` and any reference perfect
  matching `M₀`,
  `pfaffian (kasteleynMat G hEven orient w) =
      (edgeMatchSign ... M₀ : K) * ∑ M : EdgePerfMatch G, ∏ e ∈ M.val, w e`.

Proved by strong induction on `|M₁ \ M₂|`, extracting an alternating simple even cycle `C` from
`ψ = τ₂ * τ₁`, applying `kasteleyn_simple_even_cycle_parity`, and showing that flipping `M₁` along
`C` multiplies both the pairing-permutation sign and the dart-sign product by `-1`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate
open scoped BigOperators Matrix

private theorem prod_sign_of_even_card :
    ∀ {r : ℕ} (f : Fin (2 * r) → Bool),
      (∏ i : Fin (2 * r), if f i then (1 : ℤ) else -1) =
        if (Finset.univ.filter fun i : Fin (2 * r) => f i = true).card % 2 = 1 then -1 else 1
  | 0, f => by simp
  | r + 1, f => by
      let e : Fin (2 * r) ⊕ Fin 2 ≃ Fin (2 * (r + 1)) :=
        { toFun := fun x => match x with
            | .inl i => ⟨i.val, by omega⟩
            | .inr j => ⟨2 * r + j.val, by omega⟩
          invFun := fun i =>
            if h : i.val < 2 * r then .inl ⟨i.val, h⟩
            else .inr ⟨i.val - 2 * r, by omega⟩
          left_inv := fun x => by
            cases x with
            | inl i => simp [i.isLt]
            | inr j =>
                have hn : ¬ (2 * r + j.val < 2 * r) := by omega
                simp [hn]
          right_inv := fun i => by
            by_cases h : i.val < 2 * r
            · simp [h]
            · ext; simp [h]; omega }
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type,
        prod_sign_of_even_card (fun i => f (e (.inl i))), Fin.prod_univ_two]
      have hcard : (Finset.univ.filter fun i : Fin (2 * (r + 1)) => f i = true).card =
          (Finset.univ.filter fun i : Fin (2 * r) => f (e (.inl i)) = true).card +
            ((if f (e (.inr 0)) = true then 1 else 0) +
              (if f (e (.inr 1)) = true then 1 else 0)) := by
        have h1 : (Finset.univ.filter fun i : Fin (2 * (r + 1)) => f i = true).card =
            ∑ i : Fin (2 * (r + 1)), if f i = true then 1 else 0 := by
          rw [Finset.card_filter]
        have h2 : (Finset.univ.filter fun i : Fin (2 * r) => f (e (.inl i)) = true).card =
            ∑ i : Fin (2 * r), if f (e (.inl i)) = true then 1 else 0 := by
          rw [Finset.card_filter]
        rw [h1, h2, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_two]
      rw [hcard]
      set c := (Finset.univ.filter fun i : Fin (2 * r) => f (e (.inl i)) = true).card
      cases h0 : f (e (.inr 0)) <;> cases h1 : f (e (.inr 1)) <;>
        by_cases hc : c % 2 = 1 <;> simp [hc] <;> omega

/-- **Kasteleyn's Pfaffian Matching Theorem**: for any loopless multigraph `G` with `2 * m`
distinct vertices, genus-zero rotation system `r`, Kasteleyn orientation `orient`, and any
reference perfect matching `M₀`,
`pfaffian (kasteleynMat G hEven orient w) =
    (edgeMatchSign ... M₀ : K) * ∑ M : EdgePerfMatch G, ∏ e ∈ M.val, w e`. -/
theorem pfaffian_kasteleyn_eq {K : Type*} [CommRing K] {G : Graph} (r : RotationSystem G)
    {m : ℕ} (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hr : r.NumericalGenusZero) (hEven : G.vertices.length = 2 * m)
    {orient : Fin G.edges.length → Bool} (hkast : IsKasteleynOrientation r orient)
    (w : Fin G.edges.length → K) (M₀ : EdgePerfMatch G) :
    pfaffian (kasteleynMat G hEven orient w) =
      (edgeMatchSign hNodup hDecl hNoLoop hEven orient M₀ : K) *
        ∑ M : EdgePerfMatch G, ∏ e ∈ M.val, w e := by
  classical
  have hsign_eq : ∀ M₁ M₂ : EdgePerfMatch G,
      edgeMatchSign hNodup hDecl hNoLoop hEven orient M₁ =
        edgeMatchSign hNodup hDecl hNoLoop hEven orient M₂ := by
    suffices hind : ∀ (d : ℕ) (M₁ M₂ : EdgePerfMatch G),
        (M₁.val \ M₂.val).card ≤ d →
        edgeMatchSign hNodup hDecl hNoLoop hEven orient M₁ =
          edgeMatchSign hNodup hDecl hNoLoop hEven orient M₂ from
      fun M₁ M₂ => hind (M₁.val \ M₂.val).card M₁ M₂ le_rfl
    intro d
    induction d with
    | zero =>
        intro M₁ M₂ hd
        have hsub : M₁.val ⊆ M₂.val :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd))
        have hcard : ∀ M : EdgePerfMatch G, M.val.card = m := fun M => by
          have hsum : (∑ v ∈ G.vertices.toFinset,
              (Finset.univ.filter fun d : Dart G => d.1 ∈ M.val ∧ d.vertex = v).card) = 2 * m := by
            rw [Finset.sum_congr rfl fun v hv => M.property v (List.mem_toFinset.mp hv),
              Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hNodup, hEven]
          rw [← Finset.card_biUnion] at hsum
          · have hbi : G.vertices.toFinset.biUnion (fun v =>
                Finset.univ.filter fun d : Dart G => d.1 ∈ M.val ∧ d.vertex = v) =
                Finset.univ.filter (fun d : Dart G => d.1 ∈ M.val) := by
              ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                List.mem_toFinset]
              exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun h1 => ⟨d.vertex, vertex_mem hDecl d, h1, rfl⟩⟩
            rw [hbi] at hsum
            have hprod : (Finset.univ.filter fun d : Dart G => d.1 ∈ M.val) =
                M.val ×ˢ (Finset.univ : Finset Bool) := by
              ext ⟨e, b⟩; simp
            rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hsum
            omega
          · intro v₁ _ v₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro d h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        have heq : M₁ = M₂ :=
          Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hcard M₁, hcard M₂]))
        rw [heq]
    | succ d ih =>
        intro M₁ M₂ hd
        by_cases hemp : (M₁.val \ M₂.val) = ∅
        · exact ih M₁ M₂ (by rw [hemp]; simp)
        · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have he₀_1 : e₀ ∈ M₁.val := (Finset.mem_sdiff.mp he₀).1
          have he₀_2 : e₀ ∉ M₂.val := (Finset.mem_sdiff.mp he₀).2
          let i₀ := vIdx hEven (Dart.vertex (G := G) (e₀, false)) (vertex_mem hDecl _)
          let τ₁ := (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).val
          let τ₂ := (fpfOfMatch hNodup hDecl hNoLoop hEven M₂).val
          have hτ₁_sq : τ₁ * τ₁ = 1 := (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).property.1
          have hτ₂_sq : τ₂ * τ₂ = 1 := (fpfOfMatch hNodup hDecl hNoLoop hEven M₂).property.1
          have hτ₁_fpf : ∀ x, τ₁ x ≠ x := (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).property.2
          have hτ₂_fpf : ∀ x, τ₂ x ≠ x := (fpfOfMatch hNodup hDecl hNoLoop hEven M₂).property.2
          let ψ : Equiv.Perm (Fin (2 * m)) := τ₂ * τ₁
          have hτ₁_inv : τ₁⁻¹ = τ₁ := inv_eq_of_mul_eq_one_right hτ₁_sq
          have hτ₂_inv : τ₂⁻¹ = τ₂ := inv_eq_of_mul_eq_one_right hτ₂_sq
          have hψ_conj : τ₁ * ψ = ψ⁻¹ * τ₁ := by
            simp only [ψ, mul_inv_rev, hτ₁_inv, hτ₂_inv, mul_assoc]
          have hτ₁_zpow : ∀ (z : ℤ) (x : Fin (2 * m)), τ₁ ((ψ ^ z) x) = (ψ ^ (-z)) (τ₁ x) := by
            intro z
            induction z using Int.induction_on with
            | zero => intro x; simp
            | succ n ihz =>
                intro x
                rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply,
                  ← Equiv.Perm.mul_apply τ₁ ψ, hψ_conj, Equiv.Perm.mul_apply, ihz,
                  neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            | pred n ihz =>
                intro x
                have hconj_inv : τ₁ * ψ⁻¹ = ψ * τ₁ := by
                  have h := congrArg (fun g => ψ * g * ψ⁻¹) hψ_conj
                  have h1 : ψ * (τ₁ * ψ) * ψ⁻¹ = ψ * τ₁ := by group
                  have h2 : ψ * (ψ⁻¹ * τ₁) * ψ⁻¹ = τ₁ * ψ⁻¹ := by group
                  exact h2.symm.trans (h.symm.trans h1)
                have hsub : -(n : ℤ) - 1 = (-1) + -(n : ℤ) := by ring
                rw [hsub, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
                  ← Equiv.Perm.mul_apply τ₁ ψ⁻¹, hconj_inv, Equiv.Perm.mul_apply, ihz,
                  neg_add, zpow_add, show -(-1 : ℤ) = 1 by decide, zpow_one, Equiv.Perm.mul_apply]
                rfl
          have hex_ord : ∃ k : ℕ, 0 < k ∧ (ψ ^ k) i₀ = i₀ := by
            have hfin : 0 < orderOf ψ := orderOf_pos ψ
            exact ⟨orderOf ψ, hfin, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
          let t := Nat.find hex_ord
          have ht_pos : 0 < t := (Nat.find_spec hex_ord).1
          have ht_pow : (ψ ^ t) i₀ = i₀ := (Nat.find_spec hex_ord).2
          have ht_min : ∀ k, 0 < k → k < t → (ψ ^ k) i₀ ≠ i₀ := fun k hk1 hk2 =>
            fun h => Nat.find_min hex_ord hk2 ⟨hk1, h⟩
          let vC (idx : Fin (2 * t)) : Fin (2 * m) :=
            if idx.val % 2 = 0 then (ψ ^ (idx.val / 2)) i₀ else τ₁ ((ψ ^ (idx.val / 2)) i₀)
          have hvC_inj : Function.Injective vC := by
            have hu_inj : ∀ j k : ℕ, j < t → k < t → (ψ ^ j) i₀ = (ψ ^ k) i₀ → j = k := by
              intro j k hj hk heq
              by_contra hne
              wlog hlt : j < k generalizing j k
              · exact this k j hk hj heq.symm (Ne.symm hne) (by omega)
              have hdiff : (ψ ^ (k - j)) i₀ = i₀ := by
                apply (ψ ^ j).injective
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), heq]
              exact ht_min (k - j) (by omega) (by omega) hdiff
            have hu_ne_w : ∀ j k : ℕ, (ψ ^ j) i₀ ≠ τ₁ ((ψ ^ k) i₀) := by
              intro j k heq
              have hsum : τ₁ i₀ = (ψ ^ ((j + k : ℕ) : ℤ)) i₀ := by
                have h1 := congrArg τ₁ heq
                rw [← Equiv.Perm.mul_apply τ₁ τ₁, hτ₁_sq, Equiv.Perm.one_apply] at h1
                have h2 : τ₁ ((ψ ^ (j : ℤ)) i₀) = (ψ ^ (k : ℤ)) i₀ := by simpa using h1
                rw [hτ₁_zpow] at h2
                have h3 := congrArg (ψ ^ (j : ℤ)) h2
                rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
                  Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← zpow_add] at h3
                simpa [Nat.cast_add] using h3
              rcases Nat.even_or_odd (j + k) with ⟨a, ha⟩ | ⟨a, ha⟩
              · have hfix : τ₁ ((ψ ^ (a : ℤ)) i₀) = (ψ ^ (a : ℤ)) i₀ := by
                  rw [hτ₁_zpow, hsum, ← Equiv.Perm.mul_apply, ← zpow_add]
                  have hexp : -(a : ℤ) + ((j + k : ℕ) : ℤ) = (a : ℤ) := by omega
                  rw [hexp]
                exact hτ₁_fpf _ hfix
              · have hstep : τ₁ ((ψ ^ (a : ℤ)) i₀) = (ψ ^ ((a + 1 : ℕ) : ℤ)) i₀ := by
                  rw [hτ₁_zpow, hsum, ← Equiv.Perm.mul_apply, ← zpow_add]
                  have hexp : -(a : ℤ) + ((j + k : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) := by omega
                  rw [hexp]
                have hfix : τ₂ ((ψ ^ ((a + 1 : ℕ) : ℤ)) i₀) = (ψ ^ ((a + 1 : ℕ) : ℤ)) i₀ := by
                  rw [← hstep, ← Equiv.Perm.mul_apply]
                  change (ψ * (ψ ^ (a : ℤ))) i₀ = _
                  rw [← zpow_one_add, add_comm]
                  have hexp : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
                  rw [hexp, ← hstep]
                exact hτ₂_fpf _ hfix
            intro idx₁ idx₂ heq
            by_cases h1 : idx₁.val % 2 = 0 <;> by_cases h2 : idx₂.val % 2 = 0
            · simp only [vC, h1, h2, ↓reduceIte] at heq
              have := hu_inj _ _ (by omega) (by omega) heq; ext; omega
            · simp only [vC, h1, h2, ↓reduceIte] at heq
              exact absurd heq (hu_ne_w _ _)
            · simp only [vC, h1, h2, ↓reduceIte] at heq
              exact absurd heq.symm (hu_ne_w _ _)
            · simp only [vC, h1, h2, ↓reduceIte] at heq
              have := hu_inj _ _ (by omega) (by omega) (τ₁.injective heq); ext; omega
          let dC (idx : Fin (2 * t)) : Dart G :=
            if idx.val % 2 = 0 then matchDart hEven M₁ (vC idx) else matchDart hEven M₂ (vC idx)
          have hdC_v : ∀ idx : Fin (2 * t),
              (dC idx).vertex = G.vertices[(vC idx).val]'(by omega) := by
            intro idx; by_cases h : idx.val % 2 = 0
            · simp only [dC, h, ↓reduceIte]; exact (matchDart_spec hEven M₁ _).2.1
            · simp only [dC, h, ↓reduceIte]; exact (matchDart_spec hEven M₂ _).2.1
          have hdC_step : ∀ idx : Fin (2 * t),
              (dC idx).reverse.vertex =
                (dC ⟨(idx.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩).vertex := by
            intro idx
            rw [hdC_v]
            by_cases h : idx.val % 2 = 0
            · simp only [dC, h, ↓reduceIte]
              have h1 : (matchDart hEven M₁ (vC idx)).reverse.vertex =
                  G.vertices[(τ₁ (vC idx)).val]'(by omega) :=
                (getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁ (vC idx)).symm
              rw [h1]; congr 1
              have hmod : (idx.val + 1) % (2 * t) = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hodd : ¬ ((idx.val + 1) % 2 = 0) := by omega
              have hdiv : (idx.val + 1) / 2 = idx.val / 2 := by omega
              exact congrArg Fin.val (by simp [vC, h, hmod, hodd, hdiv])
            · simp only [dC, h, ↓reduceIte]
              have h1 : (matchDart hEven M₂ (vC idx)).reverse.vertex =
                  G.vertices[(τ₂ (vC idx)).val]'(by omega) :=
                (getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₂ (vC idx)).symm
              rw [h1]; congr 1
              have hτ2 : τ₂ (vC idx) = (ψ ^ (idx.val / 2 + 1)) i₀ := by
                simp only [vC, h, ↓reduceIte, ← Equiv.Perm.mul_apply]
                change (ψ * ψ ^ (idx.val / 2)) i₀ = _
                rw [← pow_succ']
              rw [hτ2]
              by_cases hlast : idx.val + 1 = 2 * t
              · have hdiv : idx.val / 2 + 1 = t := by omega
                rw [hdiv, ht_pow]
                exact congrArg Fin.val (by simp [vC, hlast])
              · have hmod : (idx.val + 1) % (2 * t) = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hev : (idx.val + 1) % 2 = 0 := by omega
                have hdiv : (idx.val + 1) / 2 = idx.val / 2 + 1 := by omega
                exact congrArg Fin.val (by simp [vC, hmod, hev, hdiv])
          have hdC_e_inj : Function.Injective (fun idx => (dC idx).1) := by
            intro idx₁ idx₂ heq
            dsimp only at heq
            have hcases : dC idx₁ = dC idx₂ ∨ dC idx₁ = (dC idx₂).reverse := by
              rcases h1 : dC idx₁ with ⟨e₁, b₁⟩; rcases h2 : dC idx₂ with ⟨e₂, b₂⟩
              have : e₁ = e₂ := by simpa [h1, h2] using heq
              subst this; cases b₁ <;> cases b₂ <;> simp [Dart.reverse]
            rcases hcases with h | h
            · have hv := (hdC_v idx₁).symm.trans ((congrArg Dart.vertex h).trans (hdC_v idx₂))
              exact hvC_inj (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hv))
            · have hv1 : vC idx₁ = vC ⟨(idx₂.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
                have := (hdC_v idx₁).symm.trans ((congrArg Dart.vertex h).trans
                  ((hdC_step idx₂).trans (hdC_v _)))
                exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp this)
              have hv2 : vC idx₂ = vC ⟨(idx₁.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
                have hrev : dC idx₂ = (dC idx₁).reverse := by rw [h, Dart.reverse_reverse]
                have := (hdC_v idx₂).symm.trans ((congrArg Dart.vertex hrev).trans
                  ((hdC_step idx₁).trans (hdC_v _)))
                exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp this)
              have hi1 : idx₁.val = (idx₂.val + 1) % (2 * t) := congrArg Fin.val (hvC_inj hv1)
              have hi2 : idx₂.val = (idx₁.val + 1) % (2 * t) := congrArg Fin.val (hvC_inj hv2)
              have hk1 := idx₁.isLt; have hk2 := idx₂.isLt
              by_cases ht1 : t = 1
              · have h01 : (idx₁.val = 0 ∧ idx₂.val = 1) ∨ (idx₁.val = 1 ∧ idx₂.val = 0) := by
                  have hi1' : idx₁.val = (idx₂.val + 1) % 2 := by simpa [ht1] using hi1
                  have hi2' : idx₂.val = (idx₁.val + 1) % 2 := by simpa [ht1] using hi2
                  omega
                rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hd0 : (dC idx₁).1 = e₀ := by
                    have hmd : matchDart hEven M₁ i₀ = (e₀, false) :=
                      ((matchDart_spec hEven M₁ i₀).2.2 (e₀, false) he₀_1
                        (getElem_vIdx hEven _ _).symm).symm
                    have hvc0 : vC idx₁ = i₀ := by simp [vC, h1]
                    simp [dC, h1, hvc0, hmd]
                  have hd1 : (dC idx₂).1 ∈ M₂.val := by
                    simp only [dC, h2, show ¬ (1 % 2 = 0) by decide, ↓reduceIte]
                    exact (matchDart_spec hEven M₂ _).1
                  have he0_in : e₀ ∈ M₂.val := by rw [← hd0]; rwa [heq]
                  exact absurd he0_in he₀_2
                · have hd0 : (dC idx₂).1 = e₀ := by
                    have hmd : matchDart hEven M₁ i₀ = (e₀, false) :=
                      ((matchDart_spec hEven M₁ i₀).2.2 (e₀, false) he₀_1
                        (getElem_vIdx hEven _ _).symm).symm
                    have hvc0 : vC idx₂ = i₀ := by simp [vC, h2]
                    simp [dC, h2, hvc0, hmd]
                  have hd1 : (dC idx₁).1 ∈ M₂.val := by
                    simp only [dC, h1, show ¬ (1 % 2 = 0) by decide, ↓reduceIte]
                    exact (matchDart_spec hEven M₂ _).1
                  have he0_in : e₀ ∈ M₂.val := by rw [← hd0]; rwa [← heq]
                  exact absurd he0_in he₀_2
              · exfalso
                by_cases h1 : idx₁.val + 1 = 2 * t <;> by_cases h2 : idx₂.val + 1 = 2 * t
                · rw [h1, Nat.mod_self] at hi2; rw [h2, Nat.mod_self] at hi1; omega
                · rw [h1, Nat.mod_self] at hi2
                  rw [Nat.mod_eq_of_lt (show idx₂.val + 1 < 2 * t by omega)] at hi1; omega
                · rw [h2, Nat.mod_self] at hi1
                  rw [Nat.mod_eq_of_lt (show idx₁.val + 1 < 2 * t by omega)] at hi2; omega
                · rw [Nat.mod_eq_of_lt (show idx₂.val + 1 < 2 * t by omega)] at hi1
                  rw [Nat.mod_eq_of_lt (show idx₁.val + 1 < 2 * t by omega)] at hi2; omega
          let C : SimpleDirectedCycle G (2 * t) :=
            { hL := by omega
              dart := dC
              v_inj := fun k₁ k₂ h => hvC_inj (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp
                ((hdC_v k₁).symm.trans (h.trans (hdC_v k₂)))))
              e_inj := hdC_e_inj
              step := hdC_step }
          have hC_par :
              (Finset.univ.filter fun k : Fin (2 * t) => agrees orient (C.dart k) = true).card % 2 =
                1 := by
            refine kasteleyn_simple_even_cycle_parity r hNodup hDecl hNoLoop hr hkast hEven M₁ C ?_
            rintro i ⟨k, hk⟩
            have hi_eq : i = vC k :=
              Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp (hk.symm.trans (hdC_v k)))
            rw [hi_eq]
            have hrev_v : (matchDart hEven M₁ (vC k)).reverse.vertex =
                G.vertices[(τ₁ (vC k)).val]'(by omega) :=
              (getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁ (vC k)).symm
            rw [hrev_v]
            by_cases hev : k.val % 2 = 0
            · refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
              rw [hdC_v]; congr 1
              have hodd : ¬ ((k.val + 1) % 2 = 0) := by omega
              have hdiv : (k.val + 1) / 2 = k.val / 2 := by omega
              exact congrArg Fin.val (by simp [vC, hev, hodd, hdiv])
            · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
              rw [hdC_v]; congr 1
              have hev' : (k.val - 1) % 2 = 0 := by omega
              have hdiv : (k.val - 1) / 2 = k.val / 2 := by omega
              have hsq := congrArg (fun p => p ((ψ ^ (k.val / 2)) i₀)) hτ₁_sq
              exact congrArg Fin.val (by simpa [vC, hev, hev', hdiv] using hsq.symm)
          let C_M1 : Finset (Fin G.edges.length) :=
            Finset.univ.image (fun k : Fin t => (C.dart (evenIdx k)).1)
          let C_M2 : Finset (Fin G.edges.length) :=
            Finset.univ.image (fun k : Fin t => (C.dart (oddIdx k)).1)
          let M₁'set : Finset (Fin G.edges.length) := (M₁.val \ C_M1) ∪ C_M2
          have hM1'_perf : IsEdgePerfMatch G M₁'set := by
            intro v hv
            by_cases hvC : ∃ idx : Fin (2 * t), G.vertices[(vC idx).val]'(by omega) = v
            · obtain ⟨idx, hidx⟩ := hvC
              let d_cov : Dart G :=
                if idx.val % 2 = 0 then
                  (matchDart hEven M₂ (vC ⟨(idx.val + 2 * t - 1) % (2 * t),
                    Nat.mod_lt _ (by omega)⟩)).reverse
                else matchDart hEven M₂ (vC idx)
              have hd_cov_mem : d_cov.1 ∈ C_M2 := by
                by_cases hev : idx.val % 2 = 0
                · simp only [d_cov, hev, ↓reduceIte]
                  let prev_val := (idx.val + 2 * t - 1) % (2 * t)
                  have hodd_p : prev_val % 2 = 1 := by
                    dsimp only [prev_val]; by_cases h0 : idx.val = 0
                    · rw [h0]; simp [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega)]; omega
                    · have h1 : idx.val + 2 * t - 1 = 2 * t + (idx.val - 1) := by omega
                      rw [h1, Nat.add_mod_left,
                        Nat.mod_eq_of_lt (show idx.val - 1 < 2 * t by omega)]; omega
                  let kp : Fin t := ⟨prev_val / 2, by
                    have : prev_val < 2 * t := Nat.mod_lt _ (by omega); omega⟩
                  refine Finset.mem_image.mpr ⟨kp, Finset.mem_univ _, ?_⟩
                  have hodd_eq : oddIdx kp = ⟨prev_val, Nat.mod_lt _ (by omega)⟩ :=
                    Fin.ext (by simp [kp]; omega)
                  have hne0 : ¬ (prev_val % 2 = 0) := by omega
                  change (dC (oddIdx kp)).1 = (matchDart hEven M₂ (vC ⟨prev_val, _⟩)).reverse.1
                  rw [hodd_eq]
                  simp only [dC, hne0, ↓reduceIte, Dart.reverse]
                · simp only [d_cov, hev, ↓reduceIte]
                  let kp : Fin t := ⟨idx.val / 2, by omega⟩
                  refine Finset.mem_image.mpr ⟨kp, Finset.mem_univ _, ?_⟩
                  have hodd_eq : oddIdx kp = idx := Fin.ext (by simp [kp]; omega)
                  simp [C, dC, hodd_eq, hev]
              have hd_cov_v : d_cov.vertex = v := by
                by_cases hev : idx.val % 2 = 0
                · simp only [d_cov, hev, ↓reduceIte]
                  let p : Fin (2 * t) :=
                    ⟨(idx.val + 2 * t - 1) % (2 * t), Nat.mod_lt _ (by omega)⟩
                  have hodd_p : ¬ (p.val % 2 = 0) := by
                    simp only [p]; by_cases h0 : idx.val = 0
                    · rw [h0]; simp [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega)]; omega
                    · have h1 : idx.val + 2 * t - 1 = 2 * t + (idx.val - 1) := by omega
                      rw [h1, Nat.add_mod_left,
                        Nat.mod_eq_of_lt (show idx.val - 1 < 2 * t by omega)]; omega
                  have hp_next :
                      (⟨(p.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)) = idx := by
                    ext; simp only [p]; have hlt := idx.isLt
                    by_cases h0 : idx.val = 0
                    · rw [h0]; simp [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega),
                        Nat.sub_add_cancel (show 0 < 2 * t by omega)]
                    · have h1 : idx.val + 2 * t - 1 = 2 * t + (idx.val - 1) := by omega
                      have h2 : idx.val - 1 < 2 * t := by omega
                      have h3 : 1 ≤ idx.val := by omega
                      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel h3,
                        Nat.mod_eq_of_lt hlt]
                  have hst := hdC_step p
                  simp only [dC, hodd_p, ↓reduceIte, hp_next, hdC_v] at hst
                  exact hst.trans hidx
                · simp only [d_cov, hev, ↓reduceIte]
                  exact (matchDart_spec hEven M₂ _).2.1.trans hidx
              refine Finset.card_eq_one.mpr ⟨d_cov, ?_⟩
              ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hd_mem, hd_v⟩
                rcases Finset.mem_union.mp hd_mem with h1 | h2
                · exfalso
                  obtain ⟨hd_m1, hd_notc1⟩ := Finset.mem_sdiff.mp h1
                  have hd_eq : d = matchDart hEven M₁ (vC idx) :=
                    (matchDart_spec hEven M₁ (vC idx)).2.2 d hd_m1 (hd_v.trans hidx.symm)
                  have hin_c1 : (matchDart hEven M₁ (vC idx)).1 ∈ C_M1 := by
                    let k : Fin t := ⟨idx.val / 2, by omega⟩
                    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
                    by_cases hev : idx.val % 2 = 0
                    · have heq_e : evenIdx k = idx := Fin.ext (by simp [k]; omega)
                      simp [C, dC, heq_e, hev]
                    · have hpartner : vC idx = τ₁ (vC (evenIdx k)) := by
                        simp [vC, hev, k]
                      have hrev_d : matchDart hEven M₁ (vC idx) =
                          (matchDart hEven M₁ (vC (evenIdx k))).reverse := by
                        have hsp := matchDart_spec hEven M₁ (vC (evenIdx k))
                        have hrv : (matchDart hEven M₁ (vC (evenIdx k))).reverse.vertex =
                            G.vertices[(vC idx).val]'(by omega) := by
                          rw [← getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁ (vC (evenIdx k))]
                          congr 1
                          exact (congrArg Fin.val hpartner).symm
                        exact ((matchDart_spec hEven M₁ (vC idx)).2.2
                          (matchDart hEven M₁ (vC (evenIdx k))).reverse hsp.1 hrv).symm
                      simp [C, dC, hrev_d, Dart.reverse]
                  exact hd_notc1 (hd_eq ▸ hin_c1)
                · have hd_m2 : d.1 ∈ M₂.val := by
                    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
                    rw [← hk]
                    simp only [C, dC, oddIdx_val, show ¬ ((2 * k.val + 1) % 2 = 0) by omega,
                      ↓reduceIte]
                    exact (matchDart_spec hEven M₂ _).1
                  have hdc_m2 : d_cov.1 ∈ M₂.val := by
                    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hd_cov_mem
                    rw [← hk]
                    simp only [C, dC, oddIdx_val, show ¬ ((2 * k.val + 1) % 2 = 0) by omega,
                      ↓reduceIte]
                    exact (matchDart_spec hEven M₂ _).1
                  have huniq := (matchDart_spec hEven M₂ (vC idx)).2.2
                  exact (huniq d hd_m2 (hd_v.trans hidx.symm)).trans
                    (huniq d_cov hdc_m2 (hd_cov_v.trans hidx.symm)).symm
              · rintro rfl; exact ⟨Finset.mem_union_right _ hd_cov_mem, hd_cov_v⟩
            · have hfilt : (Finset.univ.filter fun d : Dart G => d.1 ∈ M₁'set ∧ d.vertex = v) =
                  (Finset.univ.filter fun d : Dart G => d.1 ∈ M₁.val ∧ d.vertex = v) := by
                ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M₁'set,
                  Finset.mem_union, Finset.mem_sdiff]
                refine and_congr_left fun hdv => ⟨?_, ?_⟩
                · rintro (⟨h1, _⟩ | h2)
                  · exact h1
                  · exfalso
                    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
                    have hcases : d = C.dart (oddIdx k) ∨ d = (C.dart (oddIdx k)).reverse := by
                      rcases d with ⟨e, b⟩; rcases hdk : C.dart (oddIdx k) with ⟨e', b'⟩
                      have : e' = e := by simpa [hdk] using hk
                      subst this; cases b <;> cases b' <;> simp [Dart.reverse]
                    rcases hcases with rfl | rfl
                    · exact hvC ⟨oddIdx k, (hdC_v _).symm.trans hdv⟩
                    · exact hvC ⟨⟨((oddIdx k).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩,
                        (hdC_v _).symm.trans ((hdC_step _).symm.trans hdv)⟩
                · intro h1; left; refine ⟨h1, fun h2 => ?_⟩
                  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
                  have hcases : d = C.dart (evenIdx k) ∨ d = (C.dart (evenIdx k)).reverse := by
                    rcases d with ⟨e, b⟩; rcases hdk : C.dart (evenIdx k) with ⟨e', b'⟩
                    have : e' = e := by simpa [hdk] using hk
                    subst this; cases b <;> cases b' <;> simp [Dart.reverse]
                  rcases hcases with rfl | rfl
                  · exact hvC ⟨evenIdx k, (hdC_v _).symm.trans hdv⟩
                  · exact hvC ⟨⟨((evenIdx k).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩,
                      (hdC_v _).symm.trans ((hdC_step _).symm.trans hdv)⟩
              rw [hfilt]; exact M₁.property v hv
          let M₁' : EdgePerfMatch G := ⟨M₁'set, hM1'_perf⟩
          have hdiff_lt : (M₁'.val \ M₂.val).card ≤ d := by
            have hsub : M₁'.val \ M₂.val ⊆ (M₁.val \ M₂.val).erase e₀ := by
              intro e he
              obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
              have hcm2_sub : C_M2 ⊆ M₂.val := by
                intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
                simp only [C, dC, oddIdx_val, show ¬ ((2 * k.val + 1) % 2 = 0) by omega, ↓reduceIte]
                exact (matchDart_spec hEven M₂ _).1
              rcases Finset.mem_union.mp he1 with h1 | h2
              · obtain ⟨hm1, hnotc1⟩ := Finset.mem_sdiff.mp h1
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hm1, he2⟩⟩
                intro heq; subst e
                apply hnotc1
                refine Finset.mem_image.mpr ⟨⟨0, ht_pos⟩, Finset.mem_univ _, ?_⟩
                have hmd : matchDart hEven M₁ i₀ = (e₀, false) :=
                  ((matchDart_spec hEven M₁ i₀).2.2 (e₀, false) he₀_1
                    (getElem_vIdx hEven _ _).symm).symm
                simp [C, dC, vC, hmd]
              · exact absurd (hcm2_sub h2) he2
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem he₀] at hc
            omega
          have hsign_step : edgeMatchSign hNodup hDecl hNoLoop hEven orient M₁ =
              edgeMatchSign hNodup hDecl hNoLoop hEven orient M₁' := by
            have h2t_le : 2 * t ≤ 2 * m := by
              have hc := Fintype.card_le_of_injective vC hvC_inj
              simpa using hc
            let restSet : Finset (Fin (2 * m)) := Finset.univ \ (Finset.univ.image vC)
            have hrest_closed : ∀ x ∈ restSet, τ₁ x ∈ restSet := by
              intro x hx
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
              obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hm
              have hx_mem : x ∈ Finset.univ.image vC := by
                have hx_eq : x = τ₁ (vC idx) := by
                  rw [hidx, ← Equiv.Perm.mul_apply, hτ₁_sq, Equiv.Perm.one_apply]
                by_cases hev : idx.val % 2 = 0
                · refine Finset.mem_image.mpr ⟨⟨idx.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
                  have hodd : ¬ ((idx.val + 1) % 2 = 0) := by omega
                  have hdiv : (idx.val + 1) / 2 = idx.val / 2 := by omega
                  rw [hx_eq]; simp [vC, hev, hodd, hdiv]
                · refine Finset.mem_image.mpr ⟨⟨idx.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                  have hev' : (idx.val - 1) % 2 = 0 := by omega
                  have hdiv : (idx.val - 1) / 2 = idx.val / 2 := by omega
                  have hsq := congrArg (fun p => p ((ψ ^ (idx.val / 2)) i₀)) hτ₁_sq
                  rw [hx_eq]; simpa [vC, hev, hev', hdiv] using hsq.symm
              exact (Finset.mem_sdiff.mp hx).2 hx_mem
            have hrest_card : restSet.card = 2 * (m - t) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_image_of_injective _ hvC_inj, Finset.card_fin]
              omega
            let eRest : Fin (2 * (m - t)) ≃ ↥restSet :=
              (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
            let τRest : FPFInv (m - t) :=
              ⟨{ toFun := fun a => eRest.symm ⟨τ₁ (eRest a).val, hrest_closed _ (eRest a).property⟩
                 invFun := fun a => eRest.symm ⟨τ₁ (eRest a).val, hrest_closed _ (eRest a).property⟩
                 left_inv := fun a => by
                   dsimp only; rw [Equiv.apply_symm_apply]
                   have hsq : τ₁ (τ₁ (eRest a).val) = (eRest a).val :=
                     congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p (eRest a).val) hτ₁_sq
                   simp [hsq]
                 right_inv := fun a => by
                   dsimp only; rw [Equiv.apply_symm_apply]
                   have hsq : τ₁ (τ₁ (eRest a).val) = (eRest a).val :=
                     congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p (eRest a).val) hτ₁_sq
                   simp [hsq] },
               Equiv.ext fun a => by
                 change eRest.symm ⟨τ₁ (eRest (eRest.symm _)).val, _⟩ = a
                 have hsq : τ₁ (τ₁ (eRest a).val) = (eRest a).val :=
                   congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p (eRest a).val) hτ₁_sq
                 simp [hsq],
               fun a h => hτ₁_fpf (eRest a).val (by
                 have h1 := congrArg (fun z => (eRest z).val) h
                 simpa using h1)⟩
            let cRest := (canonMatchEquivFPF (m - t)).symm τRest
            have hcRest_inv : invOfPerm cRest.val = τRest.val :=
              congrArg Subtype.val ((canonMatchEquivFPF (m - t)).apply_symm_apply τRest)
            let π₁Fun (j : Fin (2 * m)) : Fin (2 * m) :=
              if h : j.val < 2 * t then vC ⟨j.val, h⟩
              else (eRest (cRest.val ⟨j.val - 2 * t, by omega⟩)).val
            have hπ₁_inj : Function.Injective π₁Fun := by
              intro j₁ j₂ heq
              by_cases h1 : j₁.val < 2 * t <;> by_cases h2 : j₂.val < 2 * t
              · simp only [π₁Fun, h1, h2, ↓reduceDIte] at heq
                exact Fin.ext (congrArg (fun x : Fin (2 * t) => x.val) (hvC_inj heq))
              · simp only [π₁Fun, h1, h2, ↓reduceDIte] at heq
                exact absurd (Finset.mem_image.mpr ⟨⟨j₁.val, h1⟩, Finset.mem_univ _, heq⟩)
                  (Finset.mem_sdiff.mp (eRest _).property).2
              · simp only [π₁Fun, h1, h2, ↓reduceDIte] at heq
                exact absurd (Finset.mem_image.mpr ⟨⟨j₂.val, h2⟩, Finset.mem_univ _, heq.symm⟩)
                  (Finset.mem_sdiff.mp (eRest _).property).2
              · simp only [π₁Fun, h1, h2, ↓reduceDIte] at heq
                have hsub := cRest.val.injective (eRest.injective (Subtype.ext heq))
                have hval : j₁.val - 2 * t = j₂.val - 2 * t := congrArg Fin.val hsub
                ext; omega
            let π₁ : Equiv.Perm (Fin (2 * m)) :=
              Equiv.ofBijective π₁Fun ⟨hπ₁_inj, Finite.injective_iff_surjective.mp hπ₁_inj⟩
            have hπ₁_inv : invOfPerm π₁ = τ₁ := by
              apply Equiv.ext; intro x
              obtain ⟨j, rfl⟩ := π₁.surjective x
              change π₁ (pairSwap m (π₁.symm (π₁ j))) = τ₁ (π₁ j)
              rw [Equiv.symm_apply_apply]
              change π₁Fun (pairSwap m j) = τ₁ (π₁Fun j)
              by_cases hj : j.val < 2 * t
              · have hps_lt : (pairSwap m j).val < 2 * t := by
                  by_cases hev : j.val % 2 = 0
                  · rw [pairSwap_val_of_even hev]; omega
                  · rw [pairSwap_val_of_odd hev]; omega
                simp only [π₁Fun, hj, hps_lt, ↓reduceDIte]
                by_cases hev : j.val % 2 = 0
                · have hodd : ¬ ((pairSwap m j).val % 2 = 0) := by
                    rw [pairSwap_val_of_even hev]; omega
                  have hdiv : (pairSwap m j).val / 2 = j.val / 2 := pairSwap_div_two j
                  simp [vC, hev, hodd, hdiv]
                · have hev' : (pairSwap m j).val % 2 = 0 := by
                    rw [pairSwap_val_of_odd hev]; omega
                  have hdiv : (pairSwap m j).val / 2 = j.val / 2 := pairSwap_div_two j
                  have hsq := congrArg (fun p => p ((ψ ^ (j.val / 2)) i₀)) hτ₁_sq
                  simpa [vC, hev, hev', hdiv] using hsq.symm
              · have hps_ge : ¬ ((pairSwap m j).val < 2 * t) := by
                  by_cases hev : j.val % 2 = 0
                  · rw [pairSwap_val_of_even hev]; omega
                  · rw [pairSwap_val_of_odd hev]; omega
                simp only [π₁Fun, hj, hps_ge, ↓reduceDIte]
                let j' : Fin (2 * (m - t)) := ⟨j.val - 2 * t, by omega⟩
                have hps_eq : (⟨(pairSwap m j).val - 2 * t, by omega⟩ : Fin (2 * (m - t))) =
                    pairSwap (m - t) j' := by
                  ext; dsimp only; by_cases hev : j.val % 2 = 0
                  · have hev' : j'.val % 2 = 0 := by dsimp only [j']; omega
                    rw [pairSwap_val_of_even hev, pairSwap_val_of_even hev']
                    dsimp only [j']; omega
                  · have hev' : ¬ (j'.val % 2 = 0) := by dsimp only [j']; omega
                    rw [pairSwap_val_of_odd hev, pairSwap_val_of_odd hev']
                    dsimp only [j']; omega
                rw [hps_eq]
                have hstep := congrArg (fun p => p (cRest.val j')) hcRest_inv
                change cRest.val (pairSwap (m - t) (cRest.val.symm (cRest.val j'))) =
                  τRest.val (cRest.val j') at hstep
                rw [Equiv.symm_apply_apply] at hstep
                rw [hstep]
                change (eRest (eRest.symm ⟨τ₁ (eRest (cRest.val j')).val, _⟩)).val = _
                rw [Equiv.apply_symm_apply]
            let cyc : Equiv.Perm (Fin (2 * m)) :=
              { toFun := fun j =>
                  if h : j.val < 2 * t then ⟨(j.val + 1) % (2 * t), by
                    have := Nat.mod_lt (j.val + 1) (show 0 < 2 * t by omega); omega⟩
                  else j
                invFun := fun j =>
                  if h : j.val < 2 * t then ⟨(j.val + 2 * t - 1) % (2 * t), by
                    have := Nat.mod_lt (j.val + 2 * t - 1) (show 0 < 2 * t by omega); omega⟩
                  else j
                left_inv := fun j => by
                  by_cases h : j.val < 2 * t
                  · have hlt : (j.val + 1) % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
                    simp only [h, hlt, ↓reduceDIte]
                    ext; dsimp only
                    by_cases hlast : j.val + 1 = 2 * t
                    · rw [hlast, Nat.mod_self]
                      simp [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega)]; omega
                    · rw [Nat.mod_eq_of_lt (show j.val + 1 < 2 * t by omega)]
                      have h1 : j.val + 1 + 2 * t - 1 = 2 * t + j.val := by omega
                      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h]
                  · simp [h]
                right_inv := fun j => by
                  by_cases h : j.val < 2 * t
                  · have hlt : (j.val + 2 * t - 1) % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
                    simp only [h, hlt, ↓reduceDIte]
                    ext; dsimp only
                    by_cases h0 : j.val = 0
                    · rw [h0]; simp [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega),
                        Nat.sub_add_cancel (show 0 < 2 * t by omega)]
                    · have h1 : j.val + 2 * t - 1 = 2 * t + (j.val - 1) := by omega
                      have h2 : j.val - 1 < 2 * t := by omega
                      have h3 : 1 ≤ j.val := by omega
                      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel h3,
                        Nat.mod_eq_of_lt h]
                  · simp [h] }
            have hsign_cyc : Equiv.Perm.sign cyc = -1 := by
              let mkCyc (L : ℕ) (hL : L ≤ 2 * m) (hLpos : 1 ≤ L) : Equiv.Perm (Fin (2 * m)) :=
                { toFun := fun j =>
                    if h : j.val < L then ⟨(j.val + 1) % L, by
                      have := Nat.mod_lt (j.val + 1) (show 0 < L by omega); omega⟩ else j
                  invFun := fun j =>
                    if h : j.val < L then ⟨(j.val + L - 1) % L, by
                      have := Nat.mod_lt (j.val + L - 1) (show 0 < L by omega); omega⟩ else j
                  left_inv := fun j => by
                    by_cases h : j.val < L
                    · have hlt : (j.val + 1) % L < L := Nat.mod_lt _ (by omega)
                      simp only [h, hlt, ↓reduceDIte]; ext; dsimp only
                      by_cases hlast : j.val + 1 = L
                      · rw [hlast, Nat.mod_self]
                        simp [Nat.mod_eq_of_lt (show L - 1 < L by omega)]; omega
                      · rw [Nat.mod_eq_of_lt (show j.val + 1 < L by omega)]
                        have h1 : j.val + 1 + L - 1 = L + j.val := by omega
                        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h]
                    · simp [h]
                  right_inv := fun j => by
                    by_cases h : j.val < L
                    · have hlt : (j.val + L - 1) % L < L := Nat.mod_lt _ (by omega)
                      simp only [h, hlt, ↓reduceDIte]; ext; dsimp only
                      by_cases h0 : j.val = 0
                      · rw [h0]; simp [Nat.mod_eq_of_lt (show L - 1 < L by omega),
                          Nat.sub_add_cancel (show 0 < L by omega)]
                      · have h1 : j.val + L - 1 = L + (j.val - 1) := by omega
                        have h2 : j.val - 1 < L := by omega
                        have h3 : 1 ≤ j.val := by omega
                        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel h3,
                          Nat.mod_eq_of_lt h]
                    · simp [h] }
              have hprod_swaps : ∀ (L : ℕ) (hL : L ≤ 2 * m) (hLpos : 1 ≤ L),
                  Equiv.Perm.sign (mkCyc L hL hLpos) = (-1 : ℤˣ) ^ (L - 1) := by
                intro L
                induction L with
                | zero => intro _ h; omega
                | succ L ihL =>
                    intro hL _
                    cases L with
                    | zero =>
                        have h1 : mkCyc 1 hL (by omega) = 1 := by
                          ext j
                          by_cases h : j.val < 1
                          · simp only [mkCyc, Equiv.coe_fn_mk, h, ↓reduceDIte, Equiv.Perm.one_apply]
                            omega
                          · simp only [mkCyc, Equiv.coe_fn_mk, h, ↓reduceDIte, Equiv.Perm.one_apply]
                        rw [h1, map_one]; rfl
                    | succ L' =>
                        let L1 := L' + 1
                        have hih := ihL (by omega) (by omega)
                        let a : Fin (2 * m) := ⟨0, by omega⟩
                        let b : Fin (2 * m) := ⟨L1, by omega⟩
                        have hab : a ≠ b := fun h => by
                          have := congrArg Fin.val h; simp [a, b, L1] at this
                        have hmul : mkCyc (L1 + 1) hL (by omega) =
                            Equiv.swap a b * mkCyc L1 (by omega) (by omega) := by
                          ext j
                          simp only [Equiv.Perm.mul_apply, mkCyc, Equiv.coe_fn_mk]
                          by_cases hj : j.val < L1
                          · have hj1 : j.val < L1 + 1 := by omega
                            simp only [hj, hj1, ↓reduceDIte]
                            by_cases hlast : j.val + 1 = L1
                            · have hmod : (j.val + 1) % L1 = 0 := by rw [hlast, Nat.mod_self]
                              have heq_a : (⟨(j.val + 1) % L1, by
                                  have := Nat.mod_lt (j.val + 1) (show 0 < L1 by omega); omega⟩ :
                                  Fin (2 * m)) = a := Fin.ext hmod
                              rw [heq_a, Equiv.swap_apply_left]
                              simp [b, hlast, Nat.mod_eq_of_lt (show L1 < L1 + 1 by omega)]
                            · have hlt : j.val + 1 < L1 := by omega
                              have hne_a : (⟨(j.val + 1) % L1, by
                                  have := Nat.mod_lt (j.val + 1) (show 0 < L1 by omega); omega⟩ :
                                  Fin (2 * m)) ≠ a := fun h => by
                                    have := congrArg Fin.val h
                                    dsimp only [a] at this
                                    rw [Nat.mod_eq_of_lt hlt] at this; omega
                              have hne_b : (⟨(j.val + 1) % L1, by
                                  have := Nat.mod_lt (j.val + 1) (show 0 < L1 by omega); omega⟩ :
                                  Fin (2 * m)) ≠ b := fun h => by
                                    have := congrArg Fin.val h
                                    dsimp only [b] at this
                                    rw [Nat.mod_eq_of_lt hlt] at this; omega
                              rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
                              simp [Nat.mod_eq_of_lt hlt,
                                Nat.mod_eq_of_lt (show j.val + 1 < L1 + 1 by omega)]
                          · by_cases hjeq : j.val = L1
                            · have hj1 : j.val < L1 + 1 := by omega
                              have heq_b : j = b := Fin.ext hjeq
                              simp only [hj, hj1, ↓reduceDIte]
                              rw [heq_b, Equiv.swap_apply_right]
                              simp [a, b, Nat.mod_self]
                            · have hj1 : ¬ (j.val < L1 + 1) := by omega
                              have hne_a : j ≠ a := fun h => by
                                have := congrArg Fin.val h; simp [a] at this; omega
                              have hne_b : j ≠ b := fun h => hjeq (congrArg Fin.val h)
                              simp [hj, hj1, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
                        rw [hmul, map_mul, Equiv.Perm.sign_swap hab, hih]
                        have hsub : L' + 1 + 1 - 1 = (L' + 1 - 1) + 1 := by omega
                        rw [hsub, pow_succ']
              have hcyc_eq : cyc = mkCyc (2 * t) h2t_le (by omega) := by
                ext j; by_cases h : j.val < 2 * t <;> simp [cyc, mkCyc, h]
              have hsc := hprod_swaps (2 * t) h2t_le (by omega)
              have hev : (-1 : ℤˣ) ^ (2 * t - 1) = -1 := by
                have h1 : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
                rw [h1, pow_succ, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul]
              rw [hcyc_eq]; exact hsc.trans hev
            let π₂ := π₁ * cyc
            have hπ₂_inv : invOfPerm π₂ = (fpfOfMatch hNodup hDecl hNoLoop hEven M₁').val := by
              apply Equiv.ext; intro x
              obtain ⟨j, rfl⟩ := π₂.surjective x
              change π₂ (pairSwap m (π₂.symm (π₂ j))) = _
              rw [Equiv.symm_apply_apply]
              let i := π₂ j
              let i' := π₂ (pairSwap m j)
              have hpair_m1' : ∃ d : Dart G, d.1 ∈ M₁'.val ∧
                  d.vertex = G.vertices[i.val]'(by omega) ∧
                  d.reverse.vertex = G.vertices[i'.val]'(by omega) := by
                by_cases hj : j.val < 2 * t
                · have hps_lt : (pairSwap m j).val < 2 * t := by
                    by_cases hev : j.val % 2 = 0
                    · rw [pairSwap_val_of_even hev]; omega
                    · rw [pairSwap_val_of_odd hev]; omega
                  have hci : i = vC ⟨(j.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
                    have hlt : (j.val + 1) % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
                    change π₁Fun (cyc j) = _
                    simp [cyc, hj, π₁Fun, hlt]
                  have hci' : i' =
                      vC ⟨((pairSwap m j).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
                    have hlt : ((pairSwap m j).val + 1) % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
                    change π₁Fun (cyc (pairSwap m j)) = _
                    simp [cyc, hps_lt, π₁Fun, hlt]
                  by_cases hev : j.val % 2 = 0
                  · let k : Fin t := ⟨j.val / 2, by omega⟩
                    have hjk : j.val = 2 * k.val := by simp [k]; omega
                    have hidx1 :
                        (⟨(j.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)) =
                        oddIdx k := Fin.ext (by
                          simp [hjk, Nat.mod_eq_of_lt (show 2 * k.val + 1 < 2 * t by omega)])
                    have hidx2 :
                        (⟨((pairSwap m j).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ :
                          Fin (2 * t)) =
                        ⟨((oddIdx k).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
                      ext; simp [pairSwap_val_of_even hev, hjk]
                    refine ⟨C.dart (oddIdx k), Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩), ?_, ?_⟩
                    · exact (hdC_v (oddIdx k)).trans
                        (congrArg (fun x : Fin (2 * m) => G.vertices[x.val]'(by omega))
                          (hci.trans (congrArg vC hidx1)).symm)
                    · exact ((hdC_step (oddIdx k)).trans (hdC_v _)).trans
                        (congrArg (fun x : Fin (2 * m) => G.vertices[x.val]'(by omega))
                          (hci'.trans (congrArg vC hidx2)).symm)
                  · let k : Fin t := ⟨j.val / 2, by omega⟩
                    have hjk : j.val = 2 * k.val + 1 := by simp [k]; omega
                    have hidx2 :
                        (⟨((pairSwap m j).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ :
                          Fin (2 * t)) = oddIdx k := by
                      ext; simp only [pairSwap_val_of_odd hev, oddIdx_val]
                      have h1 : j.val - 1 + 1 = 2 * k.val + 1 := by omega
                      rw [h1, Nat.mod_eq_of_lt (by omega)]
                    have hidx1 :
                        (⟨(j.val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)) =
                        ⟨((oddIdx k).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
                      ext; simp [hjk]
                    refine ⟨(C.dart (oddIdx k)).reverse, Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩), ?_, ?_⟩
                    · exact ((hdC_step (oddIdx k)).trans (hdC_v _)).trans
                        (congrArg (fun x : Fin (2 * m) => G.vertices[x.val]'(by omega))
                          (hci.trans (congrArg vC hidx1)).symm)
                    · rw [Dart.reverse_reverse]
                      exact (hdC_v (oddIdx k)).trans
                        (congrArg (fun x : Fin (2 * m) => G.vertices[x.val]'(by omega))
                          (hci'.trans (congrArg vC hidx2)).symm)
                · have hps_ge : ¬ ((pairSwap m j).val < 2 * t) := by
                    by_cases hev : j.val % 2 = 0
                    · rw [pairSwap_val_of_even hev]; omega
                    · rw [pairSwap_val_of_odd hev]; omega
                  have hi_eq : i = π₁ j := by change π₁ (cyc j) = π₁ j; simp [cyc, hj]
                  have hi'_eq : i' = τ₁ i := by
                    have h1 : i' = π₁ (pairSwap m j) := by
                      change π₁ (cyc (pairSwap m j)) = _; simp [cyc, hps_ge]
                    rw [h1, hi_eq, ← hπ₁_inv]
                    change π₁ (pairSwap m j) = π₁ (pairSwap m (π₁.symm (π₁ j)))
                    rw [Equiv.symm_apply_apply]
                  let d := matchDart hEven M₁ i
                  have hd_sp := matchDart_spec hEven M₁ i
                  have hd_notc1 : d.1 ∉ C_M1 := by
                    intro hm
                    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
                    have hcases : d = C.dart (evenIdx k) ∨ d = (C.dart (evenIdx k)).reverse := by
                      rcases hd0 : d with ⟨e, b⟩; rcases hdk : C.dart (evenIdx k) with ⟨e', b'⟩
                      have : e' = e := by simpa [hd0, hdk] using hk
                      subst this; cases b <;> cases b' <;> simp [Dart.reverse]
                    have hi_rest : i ∈ restSet := by
                      rw [hi_eq]; change π₁Fun j ∈ restSet; simp [π₁Fun, hj]
                    rcases hcases with h | h
                    · have heq_i : i = vC (evenIdx k) :=
                        Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp
                          (hd_sp.2.1.symm.trans ((congrArg Dart.vertex h).trans (hdC_v _))))
                      exact (Finset.mem_sdiff.mp hi_rest).2
                        (Finset.mem_image.mpr ⟨evenIdx k, Finset.mem_univ _, heq_i.symm⟩)
                    · have heq_i : i =
                          vC ⟨((evenIdx k).val + 1) % (2 * t), Nat.mod_lt _ (by omega)⟩ :=
                        Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp
                          (hd_sp.2.1.symm.trans ((congrArg Dart.vertex h).trans
                            ((hdC_step _).trans (hdC_v _)))))
                      exact (Finset.mem_sdiff.mp hi_rest).2
                        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq_i.symm⟩)
                  refine ⟨d, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd_sp.1, hd_notc1⟩),
                    hd_sp.2.1, ?_⟩
                  exact (getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁ i).symm.trans
                    (congrArg (fun x : Fin (2 * m) => G.vertices[x.val]'(by omega)) hi'_eq.symm)
              obtain ⟨d, hd1, hd2, hd3⟩ := hpair_m1'
              have hd_eq : matchDart hEven M₁' i = d :=
                ((matchDart_spec hEven M₁' i).2.2 d hd1 hd2).symm
              have hveq : G.vertices[((fpfOfMatch hNodup hDecl hNoLoop hEven M₁').val i).val]'(by
                  omega) = G.vertices[i'.val]'(by omega) :=
                (getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁' i).trans (by rw [hd_eq, hd3])
              exact (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hveq)).symm
            rw [edgeMatchSign_eq_of_perm hNodup hDecl hNoLoop hEven orient M₁ π₁ hπ₁_inv,
              edgeMatchSign_eq_of_perm hNodup hDecl hNoLoop hEven orient M₁' π₂ hπ₂_inv]
            have hsign_mul : (Equiv.Perm.sign π₂ : ℤ) = -(Equiv.Perm.sign π₁ : ℤ) := by
              simp [π₂, map_mul, hsign_cyc]
            rw [hsign_mul]
            let P₁ (k : Fin m) : ℤ := dartSign orient (matchDart hEven M₁ (π₁ (evenIdx k)))
            let P₂ (k : Fin m) : ℤ := dartSign orient (matchDart hEven M₁' (π₂ (evenIdx k)))
            have hrest_eq : ∀ k : Fin m, ¬ (k.val < t) → P₁ k = P₂ k := by
              intro k hk
              have hge : ¬ (2 * k.val < 2 * t) := by omega
              have hπ_eq : π₂ (evenIdx k) = π₁ (evenIdx k) := by
                change π₁ (cyc (evenIdx k)) = π₁ (evenIdx k); simp [cyc, hge]
              rw [show P₂ k = dartSign orient (matchDart hEven M₁' (π₁ (evenIdx k))) by
                simp only [P₂, hπ_eq]]
              dsimp only [P₁]; congr 1
              let d1 := matchDart hEven M₁ (π₁ (evenIdx k))
              have hd1 := matchDart_spec hEven M₁ (π₁ (evenIdx k))
              have hi_rest : π₁ (evenIdx k) ∈ restSet := by
                change π₁Fun (evenIdx k) ∈ restSet; simp [π₁Fun, hge]
              have hnotc1 : d1.1 ∉ C_M1 := by
                intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
                have hcases : d1 = C.dart (evenIdx j) ∨ d1 = (C.dart (evenIdx j)).reverse := by
                  rcases h0 : d1 with ⟨e, b⟩; rcases hdk : C.dart (evenIdx j) with ⟨e', b'⟩
                  have : e' = e := by simpa [h0, hdk] using hj
                  subst this; cases b <;> cases b' <;> simp [Dart.reverse]
                rcases hcases with h | h
                · have heq := Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp
                    (hd1.2.1.symm.trans ((congrArg Dart.vertex h).trans (hdC_v _))))
                  exact (Finset.mem_sdiff.mp hi_rest).2
                    (Finset.mem_image.mpr ⟨evenIdx j, Finset.mem_univ _, heq.symm⟩)
                · have heq := Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp
                    (hd1.2.1.symm.trans ((congrArg Dart.vertex h).trans
                      ((hdC_step _).trans (hdC_v _)))))
                  exact (Finset.mem_sdiff.mp hi_rest).2
                    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
              exact (matchDart_spec hEven M₁' (π₁ (evenIdx k))).2.2 d1
                (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd1.1, hnotc1⟩)) hd1.2.1
            have hC_P1 : ∀ k : Fin t,
                P₁ ⟨k.val, by omega⟩ = dartSign orient (C.dart (evenIdx k)) := by
              intro k
              have hlt : (evenIdx (⟨k.val, by omega⟩ : Fin m)).val < 2 * t := by
                have := k.isLt; simp only [evenIdx_val]; omega
              have hπ : π₁ (evenIdx ⟨k.val, by omega⟩) = vC (evenIdx k) := by
                change π₁Fun _ = _; simp only [π₁Fun, hlt, ↓reduceDIte]
                congr 1
              dsimp only [P₁]
              rw [hπ]
              simp only [C, dC, evenIdx_val, show (2 * k.val) % 2 = 0 by omega, ↓reduceIte]
            have hC_P2 : ∀ k : Fin t,
                P₂ ⟨k.val, by omega⟩ = dartSign orient (C.dart (oddIdx k)) := by
              intro k
              have h2k : 2 * k.val < 2 * t := by have := k.isLt; omega
              have hmod : (2 * k.val + 1) % (2 * t) = 2 * k.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hπ : π₂ (evenIdx ⟨k.val, by omega⟩) = vC (oddIdx k) := by
                change π₁Fun (cyc (evenIdx ⟨k.val, by omega⟩)) = vC (oddIdx k)
                have hcyc : cyc (evenIdx ⟨k.val, by omega⟩) = ⟨2 * k.val + 1, by omega⟩ := by
                  ext; simp only [cyc, Equiv.coe_fn_mk, evenIdx_val, h2k, ↓reduceDIte, hmod]
                rw [hcyc]
                have hlt2 : 2 * k.val + 1 < 2 * t := by omega
                simp only [π₁Fun, hlt2, ↓reduceDIte]
                rfl
              simp only [P₂, hπ]
              congr 1
              have hmem : (C.dart (oddIdx k)).1 ∈ M₁'.val :=
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
              exact ((matchDart_spec hEven M₁' (vC (oddIdx k))).2.2
                (C.dart (oddIdx k)) hmem (hdC_v (oddIdx k))).symm
            have hC_prod : (∏ k : Fin t, dartSign orient (C.dart (evenIdx k))) *
                (∏ k : Fin t, dartSign orient (C.dart (oddIdx k))) = -1 := by
              let splitE : (Fin t × Fin 2) ≃ Fin (2 * t) :=
                { toFun := fun p => if p.2 = 0 then evenIdx p.1 else oddIdx p.1
                  invFun := fun i => (⟨i.val / 2, by omega⟩, if i.val % 2 = 0 then 0 else 1)
                  left_inv := fun ⟨k, b⟩ => by
                    fin_cases b
                    · apply Prod.ext
                      · exact Fin.ext (by simp)
                      · exact Fin.ext (by simp)
                    · apply Prod.ext
                      · exact Fin.ext (by simp; omega)
                      · exact Fin.ext (by simp)
                  right_inv := fun i => by
                    by_cases h : i.val % 2 = 0 <;> ext <;> simp [h] <;> omega }
              have h1 : (∏ k : Fin t, dartSign orient (C.dart (evenIdx k))) *
                  (∏ k : Fin t, dartSign orient (C.dart (oddIdx k))) =
                  ∏ idx : Fin (2 * t), dartSign orient (C.dart idx) := by
                rw [← Equiv.prod_comp splitE, Fintype.prod_prod_type]
                simp only [Fin.prod_univ_two, splitE, Equiv.coe_fn_mk, ↓reduceIte,
                  Fin.one_eq_zero_iff, Nat.reduceEqDiff, Finset.prod_mul_distrib]
              rw [h1]
              simpa [dartSign_eq, hC_par] using
                prod_sign_of_even_card (fun idx => agrees orient (C.dart idx))
            have hsplitP : ∀ f : Fin m → ℤ,
                (∏ k : Fin m, f k) =
                  (∏ k : Fin t, f ⟨k.val, by omega⟩) *
                  (∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ (k.val < t)), f k) := by
              intro f
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m => k.val < t)]
              congr 1
              let inc : Fin t → Fin m := fun k => ⟨k.val, by omega⟩
              have hinc_inj : Function.Injective inc := fun a b h =>
                Fin.ext (by simpa [inc] using congrArg Fin.val h)
              have himg : Finset.univ.image inc =
                  Finset.univ.filter (fun k : Fin m => k.val < t) := by
                ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
                exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hk => ⟨⟨k.val, hk⟩, rfl⟩⟩
              rw [← himg, Finset.prod_image (fun _ _ _ _ h => hinc_inj h)]
            change (Equiv.Perm.sign π₁ : ℤ) * (∏ k : Fin m, P₁ k) =
              -(Equiv.Perm.sign π₁ : ℤ) * (∏ k : Fin m, P₂ k)
            rw [hsplitP P₁, hsplitP P₂]
            have hP1_eq : (∏ k : Fin t, P₁ ⟨k.val, by omega⟩) =
                ∏ k : Fin t, dartSign orient (C.dart (evenIdx k)) :=
              Finset.prod_congr rfl fun k _ => hC_P1 k
            have hP2_eq : (∏ k : Fin t, P₂ ⟨k.val, by omega⟩) =
                ∏ k : Fin t, dartSign orient (C.dart (oddIdx k)) :=
              Finset.prod_congr rfl fun k _ => hC_P2 k
            have hrest_prod :
                (∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ (k.val < t)), P₁ k) =
                ∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ (k.val < t)), P₂ k :=
              Finset.prod_congr rfl fun k hk => hrest_eq k (Finset.mem_filter.mp hk).2
            rw [hP1_eq, hP2_eq, hrest_prod]
            have hsq1 : (∏ k : Fin t, dartSign orient (C.dart (oddIdx k))) *
                (∏ k : Fin t, dartSign orient (C.dart (oddIdx k))) = 1 := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_eq_one fun k _ => ?_
              rw [dartSign_eq]; cases agrees orient _ <;> decide
            have hneg : (∏ k : Fin t, dartSign orient (C.dart (evenIdx k))) =
                -(∏ k : Fin t, dartSign orient (C.dart (oddIdx k))) := by
              have h := congrArg
                (fun x => x * ∏ k : Fin t, dartSign orient (C.dart (oddIdx k))) hC_prod
              rw [mul_assoc, hsq1, mul_one] at h
              linarith
            rw [hneg]; ring
          exact hsign_step.trans (ih M₁' M₂ hdiff_lt)
  rw [pfaffian_kasteleynMat_eq_sum_edgePerfMatch hNodup hDecl hNoLoop hEven orient w,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [hsign_eq M M₀]

end Papers.arxiv_1001_0464
