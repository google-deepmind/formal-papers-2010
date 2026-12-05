module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Radon partitions in convexity
   spaces", arXiv:1009.2384 (v1), https://arxiv.org/abs/1009.2384. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1009_2384.Nerves

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation

/-!
# Radon Number `r₂ = 3`, Selection Theorem, and Jamison's Theorem (`arXiv:1009.2384v1`, Section 4)

Formalizes Section 4 (`eckhoff.tex:573-629`) and Proposition 4 (`eckhoff.tex:189-195`) under
standard Lean axioms:

1. **Lemma 13 (`eckhoff.tex:577-596`)**: `sec_r23_lemma_false_infinite` (infinite `T₀` space),
   `sec_r23_maximal_proof_counterexample` (`Fin 4` maximal-nerve failure of `(J3)`), and
   `exists_radonThreeFamily_finset` (repaired finite-`P` trimmed maximal families).
2. **Proposition 4 (Selection Theorem, `eckhoff.tex:189-195, 597-603`)**:
   `prop_r23sel_proof_false_nonT1` (`Fin 5` non-`T₁` proof counterexample) and
   `selection_r23`, `selection_r23_of_nonempty`, `selection_r23_of_finset_nonempty`.
3. **Theorem 14 (Jamison's Theorem, `eckhoff.tex:606-629`)**: `radonNumber_le_of_radonTwo_le_three`
   and `radonNumber_le_of_radonTwo_eq_three` (`C.radonNumber k ≤ 2 * (k - 1) + 1`, with restricted
   families repairing the proof).
-/

public section

namespace Papers.arxiv_1009_2384

open Set

section CommonHelpers

private lemma not_hasRadonPartition_pair_of_hull_singleton {X : Type*} (C : Convex.ClosureSpace X)
    {u v : X} (huv : u ≠ v) (hu : C.hull {u} = {u}) (hv : C.hull {v} = {v}) :
    ¬ C.HasRadonPartition 2 ({u, v} : Set X) := by
  rw [C.hasRadonPartition_two_iff]; rintro ⟨A, B, hunion, hdisj, w, hwA, hwB⟩
  have hAuv : A ⊆ {u, v} := hunion ▸ Set.subset_union_left
  have hBuv : B ⊆ {u, v} := hunion ▸ Set.subset_union_right
  have hne : ∀ {S : Set X}, w ∈ C.hull S → S.Nonempty := fun hw ↦
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by rw [h, C.hull_empty] at hw; exact hw
  obtain ⟨a, ha⟩ := hne hwA; obtain ⟨b, hb⟩ := hne hwB
  have hsub : ∀ {S T : Set X} {s t : X}, S ⊆ {u, v} → T ⊆ {u, v} → Disjoint S T →
      s ∈ S → t ∈ T → S ⊆ {s} := fun hS hT hST hs ht x hx ↦ by
    rcases hS hx with rfl | rfl <;> rcases hS hs with rfl | rfl <;> rcases hT ht with rfl | rfl
    all_goals first | exact rfl | exact (Set.disjoint_left.mp hST hx ht).elim |
      exact (Set.disjoint_left.mp hST hs ht).elim
  have haeq : C.hull {a} = {a} := by rcases hAuv ha with rfl | rfl <;> assumption
  have hbeq : C.hull {b} = {b} := by rcases hBuv hb with rfl | rfl <;> assumption
  have hwa := haeq ▸ C.hull_mono (hsub hAuv hBuv hdisj ha hb) hwA
  have hwb := hbeq ▸ C.hull_mono (hsub hBuv hAuv hdisj.symm hb ha) hwB
  exact Set.disjoint_left.mp hdisj ha ((hwa.symm.trans hwb) ▸ hb)

end CommonHelpers

section Erratum9Counterexamples

private abbrev InfX : Type := ℕ ⊕ ℕ ⊕ ℕ
private def kPt (n : ℕ) : InfX := Sum.inl n
private def aPt (n : ℕ) : InfX := Sum.inr (Sum.inl n)
private def bPt (n : ℕ) : InfX := Sum.inr (Sum.inr n)
private def infK : Set InfX := Set.range kPt
private def infTail (r : ℕ) : Set InfX := kPt '' Set.Ici r
private def infE (n : ℕ) : Set InfX := infK ∪ {aPt n}
private def infF (n : ℕ) : Set InfX := infK ∪ {bPt n}
private def infD (n : ℕ) : Set InfX := infTail (n + 1) ∪ {aPt n, bPt n}

private lemma kPt_ne_aPt (m n : ℕ) : kPt m ≠ aPt n := Sum.inl_ne_inr
private lemma kPt_ne_bPt (m n : ℕ) : kPt m ≠ bPt n := Sum.inl_ne_inr
private lemma aPt_ne_bPt (m n : ℕ) : aPt m ≠ bPt n := fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
private lemma kPt_inj {m n : ℕ} (h : kPt m = kPt n) : m = n := Sum.inl.inj h
private lemma aPt_inj {m n : ℕ} (h : aPt m = aPt n) : m = n := Sum.inl.inj (Sum.inr.inj h)
private lemma bPt_inj {m n : ℕ} (h : bPt m = bPt n) : m = n := Sum.inr.inj (Sum.inr.inj h)

private def IsInfBasis (B : Set InfX) : Prop :=
  B = ∅ ∨ B = Set.univ ∨ B = infK ∨ (∃ n, B = {aPt n}) ∨ (∃ n, B = {bPt n}) ∨
    (∃ n, B = infE n) ∨ (∃ n, B = infF n) ∨ (∃ n, B = infD n)

private def infSets : Set (Set InfX) :=
  {S | ∃ 𝒜 : Set (Set InfX), (∀ B ∈ 𝒜, IsInfBasis B) ∧ S = ⋂₀ 𝒜}

private lemma mem_infSets_of_basis {B : Set InfX} (hB : IsInfBasis B) : B ∈ infSets :=
  ⟨{B}, fun _ h ↦ h ▸ hB, (Set.sInter_singleton B).symm⟩

private lemma isInfBasis_kPt_mono {r m : ℕ} {B : Set InfX} (hB : IsInfBasis B)
    (hr : kPt r ∈ B) (hm : r ≤ m) : kPt m ∈ B := by
  rcases hB with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    simp_all [infK, infTail, infE, infF, infD, kPt, aPt, bPt]; omega

private lemma infTail_mem_infSets (r : ℕ) : infTail r ∈ infSets := by
  cases r with
  | zero => exact (by ext x; simp [infTail, infK] : infTail 0 = infK) ▸
      mem_infSets_of_basis (by simp [IsInfBasis])
  | succ n =>
    refine ⟨{infK, infD n}, fun B hB ↦ hB.elim (· ▸ by simp [IsInfBasis])
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ by simp [IsInfBasis]), ?_⟩
    ext x; simp only [Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    refine ⟨fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, hx⟩, Or.inl ⟨m, hm, hx⟩⟩, ?_⟩
    rintro ⟨⟨m, rfl⟩, ⟨j, hj, hjk⟩ | ha | hb⟩
    exacts [⟨j, hj, kPt_inj hjk ▸ rfl⟩, absurd ha (kPt_ne_aPt m n), absurd hb (kPt_ne_bPt m n)]

private lemma infSets_not_K_finite {x : InfX} (hxK : x ∉ infK) :
    {S ∈ infSets | x ∈ S}.Finite := by
  have hxab : ∃ ℬ : Finset (Set InfX), ∀ B, IsInfBasis B → x ∈ B → B ∈ ℬ := by
    rcases x with r | (n | n)
    · exact absurd ⟨r, rfl⟩ hxK
    · refine ⟨{Set.univ, {aPt n}, infE n, infD n}, fun B hB hxB ↦ ?_⟩
      rcases hB with rfl | rfl | rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        simp_all [infK, infTail, infE, infF, infD, aPt, bPt, kPt]
    · refine ⟨{Set.univ, {bPt n}, infF n, infD n}, fun B hB hxB ↦ ?_⟩
      rcases hB with rfl | rfl | rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        simp_all [infK, infTail, infE, infF, infD, aPt, bPt, kPt]
  obtain ⟨ℬ, hℬ⟩ := hxab
  refine (ℬ.powerset.finite_toSet.image fun 𝒜 : Finset (Set InfX) ↦ ⋂₀ (𝒜 : Set (Set InfX)))
    |>.subset fun S ⟨⟨𝒜, h𝒜B, hS⟩, hxS⟩ ↦ ?_
  have h𝒜sub : 𝒜 ⊆ (ℬ : Set (Set InfX)) := fun B hB ↦ hℬ B (h𝒜B B hB) ((hS ▸ hxS) B hB)
  have h𝒜fin : 𝒜.Finite := ℬ.finite_toSet.subset h𝒜sub
  exact ⟨h𝒜fin.toFinset, Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun B hB ↦
    h𝒜sub (h𝒜fin.mem_toFinset.mp hB)), by simp [h𝒜fin.coe_toFinset, hS]⟩

private lemma infSets_subset_K_eq_infTail {S : Set InfX} (hS : S ∈ infSets) (hSK : S ⊆ infK)
    (hne : S.Nonempty) : ∃ r : ℕ, S = infTail r := by
  classical
  obtain ⟨𝒜, h𝒜B, rfl⟩ := hS; obtain ⟨x, hx⟩ := hne
  have hEx : ∃ r : ℕ, kPt r ∈ ⋂₀ 𝒜 := let ⟨m, hm⟩ := hSK hx; ⟨m, hm ▸ hx⟩
  refine ⟨Nat.find hEx, Subset.antisymm (fun y hy ↦ let ⟨m, hm⟩ := hSK hy
    ⟨m, Set.mem_Ici.mpr (not_lt.mp fun hlt ↦ Nat.find_min hEx hlt (hm ▸ hy)), hm⟩) ?_⟩
  rintro _ ⟨m, hm, rfl⟩ B hB
  exact isInfBasis_kPt_mono (h𝒜B B hB) (Nat.find_spec hEx B hB) (Set.mem_Ici.mp hm)

private lemma exists_max_of_finset_chain {α : Type*} (ℱ : Finset (Set α)) (hne : ℱ.Nonempty)
    (hchain : IsChain (· ⊆ ·) (ℱ : Set (Set α))) : ∃ M ∈ ℱ, ∀ S ∈ ℱ, S ⊆ M := by
  induction ℱ using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert A ℱ _ ih =>
    by_cases hFne : ℱ.Nonempty
    · obtain ⟨M, hMF, hMmax⟩ := ih hFne (hchain.mono (by simp))
      rcases hchain.total (Finset.mem_coe.mpr (Finset.mem_insert_self A ℱ))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hMF)) with hAM | hMA
      exacts [⟨M, Finset.mem_insert_of_mem hMF, fun S hS ↦
          (Finset.mem_insert.mp hS).elim (· ▸ hAM) (hMmax S)⟩,
        ⟨A, Finset.mem_insert_self A ℱ, fun S hS ↦
          (Finset.mem_insert.mp hS).elim (· ▸ Subset.rfl) fun h ↦ (hMmax S h).trans hMA⟩]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
      exact ⟨A, Finset.mem_insert_self A ∅, fun S hS ↦ by rw [Finset.mem_singleton.mp hS]⟩

private def infConvex : Convex.ConvexStructure InfX where
  sets := infSets
  empty_mem := mem_infSets_of_basis (Or.inl rfl)
  univ_mem := ⟨∅, fun _ h ↦ False.elim h, Set.sInter_empty.symm⟩
  sInter_mem := fun 𝒟 h𝒟 ↦ by
    refine ⟨⋃₀ {𝒜₀ : Set (Set InfX) | (∀ B ∈ 𝒜₀, IsInfBasis B) ∧ ⋂₀ 𝒜₀ ∈ 𝒟},
      fun B ⟨_, ⟨hsub, _⟩, hB⟩ ↦ hsub B hB, ?_⟩
    ext x; simp only [Set.mem_sInter, Set.mem_sUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx B ⟨𝒜₀, ⟨_, hm⟩, hB⟩ ↦ hx _ hm B hB, fun hx S hS ↦ by
      obtain ⟨𝒜₀, hs, rfl⟩ := h𝒟 hS; exact fun B hB ↦ hx B ⟨𝒜₀, ⟨hs, hS⟩, hB⟩⟩
  sUnion_chain_mem := fun 𝒟 h𝒟 hchain ↦ by
    classical
    by_cases hsubK : ∀ S ∈ 𝒟, S ⊆ infK
    · by_cases hne : ∃ S ∈ 𝒟, S.Nonempty
      · have hEx : ∃ r : ℕ, infTail r ∈ 𝒟 := let ⟨S, hSD, hSne⟩ := hne
          let ⟨r, hr⟩ := infSets_subset_K_eq_infTail (h𝒟 hSD) (hsubK S hSD) hSne; ⟨r, hr ▸ hSD⟩
        have hr₀ : infTail (Nat.find hEx) ∈ 𝒟 := Nat.find_spec hEx
        suffices h : ⋃₀ 𝒟 = infTail (Nat.find hEx) from h ▸ h𝒟 hr₀
        refine Subset.antisymm (Set.sUnion_subset fun S hSD ↦ ?_) (Set.subset_sUnion_of_mem hr₀)
        by_cases hSne : S.Nonempty
        · obtain ⟨r, rfl⟩ := infSets_subset_K_eq_infTail (h𝒟 hSD) (hsubK S hSD) hSne
          refine (hchain.total hSD hr₀).elim id fun hsup ↦ ?_
          obtain ⟨m, hm, hmk⟩ := hsup ⟨Nat.find hEx, Set.mem_Ici.mpr le_rfl, rfl⟩
          exact (Nat.le_antisymm (kPt_inj hmk ▸ hm)
            (not_lt.mp fun h ↦ Nat.find_min hEx h hSD)) ▸ Subset.rfl
        · exact (Set.not_nonempty_iff_eq_empty.mp hSne).symm ▸ Set.empty_subset _
      · push Not at hne; rw [Set.sUnion_eq_empty.mpr hne]; exact mem_infSets_of_basis (Or.inl rfl)
    · push Not at hsubK; obtain ⟨S₀, hS₀D, hxS₀⟩ := hsubK
      obtain ⟨x, hxS₀_mem, hxK⟩ := Set.not_subset.mp hxS₀
      let 𝒟' : Set (Set InfX) := {S ∈ 𝒟 | S₀ ⊆ S}
      have h𝒟'fin : 𝒟'.Finite :=
        (infSets_not_K_finite hxK).subset fun S ⟨hSD, hS₀S⟩ ↦ ⟨h𝒟 hSD, hS₀S hxS₀_mem⟩
      obtain ⟨M, hM, hMmax⟩ := exists_max_of_finset_chain h𝒟'fin.toFinset
        (h𝒟'fin.toFinset_nonempty.mpr ⟨S₀, hS₀D, Subset.rfl⟩)
        (by rw [Set.Finite.coe_toFinset]; exact hchain.mono fun S hS ↦ hS.1)
      have hM' := h𝒟'fin.mem_toFinset.mp hM
      exact (show ⋃₀ 𝒟 = M from Subset.antisymm (Set.sUnion_subset fun S hSD ↦
          (hchain.total hSD hS₀D).elim (·.trans hM'.2) fun h ↦
            hMmax S (h𝒟'fin.mem_toFinset.mpr ⟨hSD, h⟩))
        (Set.subset_sUnion_of_mem hM'.1)) ▸ h𝒟 hM'.1

private lemma infConvex_hull_kPt (r : ℕ) : infConvex.toClosureSpace.hull {kPt r} = infTail r := by
  refine Subset.antisymm (infConvex.toClosureSpace.hull_min
    (Set.singleton_subset_iff.mpr ⟨r, Set.mem_Ici.mpr le_rfl, rfl⟩) (infTail_mem_infSets r)) ?_
  rintro _ ⟨m, hm, rfl⟩; rw [infConvex.toClosureSpace.mem_hull_iff]
  rintro S ⟨𝒜, h𝒜B, rfl⟩ hsub B hB
  exact isInfBasis_kPt_mono (h𝒜B B hB) (hsub rfl B hB) (Set.mem_Ici.mp hm)

private lemma infConvex_hull_aPt (n : ℕ) : infConvex.toClosureSpace.hull {aPt n} = {aPt n} :=
  infConvex.toClosureSpace.hull_eq_self_iff.mpr (mem_infSets_of_basis (by simp [IsInfBasis]))

private lemma infConvex_hull_bPt (n : ℕ) : infConvex.toClosureSpace.hull {bPt n} = {bPt n} :=
  infConvex.toClosureSpace.hull_eq_self_iff.mpr (mem_infSets_of_basis (by simp [IsInfBasis]))

private lemma infConvex_isT0 : infConvex.toClosureSpace.IsT0 := by
  rw [infConvex.toClosureSpace.isT0_iff]; intro x y hxy
  rcases x with rx | (nx | nx)
  · rcases y with ry | (ny | ny)
    · obtain ⟨j₁, hj₁, hk₁⟩ :=
        (hxy (infTail rx) (infTail_mem_infSets rx)).mp ⟨rx, Set.mem_Ici.mpr le_rfl, rfl⟩
      obtain ⟨j₂, hj₂, hk₂⟩ :=
        (hxy (infTail ry) (infTail_mem_infSets ry)).mpr ⟨ry, Set.mem_Ici.mpr le_rfl, rfl⟩
      exact congrArg kPt (Nat.le_antisymm
        (kPt_inj hk₁ ▸ Set.mem_Ici.mp hj₁) (kPt_inj hk₂ ▸ Set.mem_Ici.mp hj₂))
    exacts [absurd ((hxy {aPt ny} (mem_infSets_of_basis (by simp [IsInfBasis]))).mpr rfl)
        (kPt_ne_aPt rx ny),
      absurd ((hxy {bPt ny} (mem_infSets_of_basis (by simp [IsInfBasis]))).mpr rfl)
        (kPt_ne_bPt rx ny)]
  exacts [((hxy {aPt nx} (mem_infSets_of_basis (by simp [IsInfBasis]))).mp rfl).symm,
    ((hxy {bPt nx} (mem_infSets_of_basis (by simp [IsInfBasis]))).mp rfl).symm]

private lemma infConvex_hull_cross_pair {u v : InfX} (hu : u ∉ infK) (hv : v ∉ infK)
    (huv : u ≠ v) (hpair : ∀ n, ¬ (u = aPt n ∧ v = bPt n ∨ u = bPt n ∧ v = aPt n)) :
    infConvex.toClosureSpace.hull {u, v} = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_; rw [infConvex.toClosureSpace.mem_hull_iff]
  rintro S ⟨𝒜, h𝒜B, rfl⟩ hsub B hB
  have huB : u ∈ B := hsub (Set.mem_insert u {v}) B hB
  have hvB : v ∈ B := hsub (Set.mem_insert_of_mem u (Set.mem_singleton v)) B hB
  rcases h𝒜B B hB with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact absurd huB (Set.notMem_empty _)
  · exact Set.mem_univ z
  · exact absurd huB hu
  · exact absurd (huB.trans hvB.symm) huv
  · exact absurd (huB.trans hvB.symm) huv
  · exact absurd ((huB.elim (absurd · hu) id).trans (hvB.elim (absurd · hv) id).symm) huv
  · exact absurd ((huB.elim (absurd · hu) id).trans (hvB.elim (absurd · hv) id).symm) huv
  · rcases huB with ⟨j, _, rfl⟩ | rfl | hu' <;> rcases hvB with ⟨k, _, rfl⟩ | rfl | hv'
    all_goals first
      | exact absurd ⟨_, rfl⟩ hu | exact absurd ⟨_, rfl⟩ hv | exact absurd rfl huv
      | exact absurd ((Set.mem_singleton_iff.mp hu').trans (Set.mem_singleton_iff.mp hv').symm)
          huv
      | exact absurd (Or.inl ⟨rfl, Set.mem_singleton_iff.mp hv'⟩) (hpair n)
      | exact absurd (Or.inr ⟨Set.mem_singleton_iff.mp hu', rfl⟩) (hpair n)

private lemma infConvex_kPt_mem_hull_aPt_bPt (n m : ℕ) (hm : n + 1 ≤ m) :
    kPt m ∈ infConvex.toClosureSpace.hull {aPt n, bPt n} := by
  rw [infConvex.toClosureSpace.mem_hull_iff]
  rintro S ⟨𝒜, h𝒜B, rfl⟩ hsub B hB
  have haB : aPt n ∈ B := hsub (Set.mem_insert (aPt n) _) B hB
  have hbB : bPt n ∈ B := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)) B hB
  rcases h𝒜B B hB with rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp_all [infK, infTail, infE, infF, infD, kPt, aPt, bPt]

private lemma infConvex_radonTwo : infConvex.toClosureSpace.radonNumber 2 = 3 := by
  classical
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    infConvex.toClosureSpace.radonNumber_eq_coe_iff (by decide) (by decide)]
  refine ⟨fun P hP ↦ ?_, ⟨{aPt 0, bPt 0}, Finset.card_pair (aPt_ne_bPt 0 0), ?_⟩⟩
  · rw [infConvex.toClosureSpace.hasRadonPartition_two_iff]
    by_cases hKK : ∃ r s : ℕ, r < s ∧ kPt r ∈ P ∧ kPt s ∈ P
    · obtain ⟨r, s, hrs, hrP, hsP⟩ := hKK
      exact ⟨{kPt r}, (P : Set InfX) \ {kPt r}, Set.singleton_union.trans
          (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (Finset.mem_coe.mpr hrP))),
        Set.disjoint_singleton_left.mpr (fun h ↦ h.2 rfl), kPt s,
        by rw [infConvex_hull_kPt]; exact ⟨s, hrs.le, rfl⟩,
        infConvex.toClosureSpace.subset_hull _ ⟨hsP, fun h ↦ hrs.ne (kPt_inj h).symm⟩⟩
    · by_cases hcross : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ u ∉ infK ∧ v ∉ infK ∧
          ∀ n, ¬ (u = aPt n ∧ v = bPt n ∨ u = bPt n ∧ v = aPt n)
      · obtain ⟨u, huP, v, hvP, huv, huK, hvK, hpair⟩ := hcross
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvP⟩),
            Finset.card_erase_of_mem huP, hP]; decide : 0 < ((P.erase u).erase v).card)
        exact ⟨(P : Set InfX) \ {u, v}, {u, v}, Set.sdiff_union_of_subset
            (Set.insert_subset_iff.mpr ⟨huP, Set.singleton_subset_iff.mpr hvP⟩),
          Set.disjoint_sdiff_left, w, infConvex.toClosureSpace.subset_hull _
            ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw), fun h ↦ h.elim
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)⟩,
          by rw [infConvex_hull_cross_pair huK hvK huv hpair]; exact Set.mem_univ _⟩
      · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hP
        have hpair_of : ∀ {u v : InfX}, u ∈ ({x, y, z} : Finset InfX) →
            v ∈ ({x, y, z} : Finset InfX) → u ≠ v → u ∉ infK → v ∉ infK →
            ∃ n, u = aPt n ∧ v = bPt n ∨ u = bPt n ∧ v = aPt n := fun hu hv huv huK hvK ↦
          by_contra fun h ↦ hcross ⟨_, hu, _, hv, huv, huK, hvK, fun n hn ↦ h ⟨n, hn⟩⟩
        have h1K : ∀ {a b c : InfX}, b ≠ c → ({a, b, c} : Finset InfX) = {x, y, z} →
            a ∈ infK → b ∉ infK → c ∉ infK →
            ∃ A B : Set InfX, A ∪ B = (({x, y, z} : Finset InfX) : Set InfX) ∧ Disjoint A B ∧
              (infConvex.toClosureSpace.hull A ∩ infConvex.toClosureSpace.hull B).Nonempty := by
          intro a b c hbc heq ⟨r, hr⟩ hbK hcK; subst hr
          obtain ⟨n, hbc_eq⟩ := hpair_of (heq ▸ by simp) (heq ▸ by simp) hbc hbK hcK
          refine ⟨{kPt r}, {aPt n, bPt n}, ?_,
            Set.disjoint_singleton_left.mpr (by simp [kPt_ne_aPt, kPt_ne_bPt]),
            kPt (max r (n + 1)),
            by rw [infConvex_hull_kPt]; exact ⟨_, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩,
            infConvex_kPt_mem_hull_aPt_bPt n _ (le_max_right _ _)⟩
          rw [← heq]; ext u; rcases hbc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Set.mem_insert_iff] <;> tauto
        have hno2K : ∀ {a b : InfX}, a ∈ ({x, y, z} : Finset InfX) →
            b ∈ ({x, y, z} : Finset InfX) → a ≠ b → a ∈ infK → b ∈ infK → False := by
          rintro a b haP hbP hab ⟨r, rfl⟩ ⟨s, rfl⟩
          exact (lt_trichotomy r s).elim (fun h ↦ hKK ⟨r, s, h, haP, hbP⟩)
            (·.elim (fun h ↦ hab (congrArg kPt h)) fun h ↦ hKK ⟨s, r, h, hbP, haP⟩)
        by_cases hxK : x ∈ infK <;> by_cases hyK : y ∈ infK <;> by_cases hzK : z ∈ infK
        · exact (hno2K (by simp) (by simp) hxy hxK hyK).elim
        · exact (hno2K (by simp) (by simp) hxy hxK hyK).elim
        · exact (hno2K (by simp) (by simp) hxz hxK hzK).elim
        · exact h1K hyz rfl hxK hyK hzK
        · exact (hno2K (by simp) (by simp) hyz hyK hzK).elim
        · exact h1K hxz (by ext; simp; tauto) hyK hxK hzK
        · exact h1K hxy (by ext; simp; tauto) hzK hxK hyK
        · obtain ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpair_of (by simp) (by simp) hxy hxK hyK <;>
            obtain ⟨m, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ := hpair_of (by simp) (by simp) hxz hxK hzK
          exacts [False.elim (hyz (congrArg bPt (aPt_inj hx))), absurd hx (aPt_ne_bPt n m),
            absurd hx.symm (aPt_ne_bPt m n), False.elim (hyz (congrArg aPt (bPt_inj hx)))]
  · simpa [Finset.coe_pair] using
      not_hasRadonPartition_pair_of_hull_singleton infConvex.toClosureSpace (aPt_ne_bPt 0 0)
        (infConvex_hull_aPt 0) (infConvex_hull_bPt 0)

/-- **Counterexample to infinite-`P` Lemma 13 (`eckhoff.tex:577-596`)**: on `X = ℕ ⊕ ℕ ⊕ ℕ`, there
exists a `T₀` `Convex.ConvexStructure X` with `radonNumber 2 = 3` admitting no family
`F : X → Set (Set X)` in `nerve C.toClosureSpace Set.univ` satisfying `(J1)` and `(J2)`. -/
theorem sec_r23_lemma_false_infinite :
    ∃ C : Convex.ConvexStructure (ℕ ⊕ ℕ ⊕ ℕ),
      C.toClosureSpace.IsT0 ∧ C.toClosureSpace.radonNumber 2 = 3 ∧
      ¬ ∃ F : (ℕ ⊕ ℕ ⊕ ℕ) → Set (Set (ℕ ⊕ ℕ ⊕ ℕ)),
          (∀ p, F p ∈ nerve C.toClosureSpace Set.univ) ∧
          (∀ p, ({p} : Set (ℕ ⊕ ℕ ⊕ ℕ)) ∈ F p) ∧
          (∀ p q r, ({p, q} : Set (ℕ ⊕ ℕ ⊕ ℕ)) ∈ F r ∨
            ({p, r} : Set (ℕ ⊕ ℕ ⊕ ℕ)) ∈ F q ∨ ({q, r} : Set (ℕ ⊕ ℕ ⊕ ℕ)) ∈ F p) := by
  refine ⟨infConvex, infConvex_isT0, infConvex_radonTwo, ?_⟩
  rintro ⟨F, hF_nerve, hJ1, hJ2⟩
  obtain ⟨x, hx⟩ := (mem_nerve_iff _ _ _).mp (hF_nerve (kPt 0)) |>.2
  obtain ⟨r, -, rfl⟩ : x ∈ infTail 0 := by
    have := Set.mem_iInter₂.mp hx {kPt 0} (hJ1 (kPt 0)); rwa [infConvex_hull_kPt 0] at this
  rcases hJ2 (kPt 0) (aPt r) (bPt r) with h1 | h2 | h3
  · obtain ⟨y, hy⟩ := (mem_nerve_iff _ _ _).mp (hF_nerve (bPt r)) |>.2
    have hyb := Set.mem_iInter₂.mp hy {bPt r} (hJ1 (bPt r))
    rw [infConvex_hull_bPt, Set.mem_singleton_iff] at hyb; subst hyb
    have hbE : bPt r ∈ infE r := infConvex.toClosureSpace.hull_min (Set.insert_subset_iff.mpr
        ⟨Or.inl ⟨0, rfl⟩, Set.singleton_subset_iff.mpr (Or.inr rfl)⟩)
      (mem_infSets_of_basis (by simp [IsInfBasis])) (Set.mem_iInter₂.mp hy {kPt 0, aPt r} h1)
    exact hbE.elim (fun ⟨m, hm⟩ ↦ kPt_ne_bPt m r hm) fun h ↦ aPt_ne_bPt r r h.symm
  · obtain ⟨y, hy⟩ := (mem_nerve_iff _ _ _).mp (hF_nerve (aPt r)) |>.2
    have hya := Set.mem_iInter₂.mp hy {aPt r} (hJ1 (aPt r))
    rw [infConvex_hull_aPt, Set.mem_singleton_iff] at hya; subst hya
    have haF : aPt r ∈ infF r := infConvex.toClosureSpace.hull_min (Set.insert_subset_iff.mpr
        ⟨Or.inl ⟨0, rfl⟩, Set.singleton_subset_iff.mpr (Or.inr rfl)⟩)
      (mem_infSets_of_basis (by simp [IsInfBasis])) (Set.mem_iInter₂.mp hy {kPt 0, bPt r} h2)
    exact haF.elim (fun ⟨m, hm⟩ ↦ kPt_ne_aPt m r hm) fun h ↦ aPt_ne_bPt r r h
  · have hkD : kPt r ∈ infD r := infConvex.toClosureSpace.hull_min (Set.insert_subset_iff.mpr
        ⟨Or.inr (Or.inl rfl), Set.singleton_subset_iff.mpr (Or.inr (Or.inr rfl))⟩)
      (mem_infSets_of_basis (by simp [IsInfBasis])) (Set.mem_iInter₂.mp hx {aPt r, bPt r} h3)
    rcases hkD with ⟨m, hm, hmk⟩ | ha | hb
    exacts [absurd (Set.mem_Ici.mp (kPt_inj hmk ▸ hm)) (Nat.not_succ_le_self m),
      absurd ha (kPt_ne_aPt r r), absurd hb (kPt_ne_bPt r r)]

private def maxProofSpace : Convex.ClosureSpace (Fin 4) where
  sets := {S | ((0 : Fin 4) ∈ S → (2 : Fin 4) ∈ S) ∧
    ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S → (0 : Fin 4) ∈ S) ∧
    ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S → (3 : Fin 4) ∈ S) ∧
    ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S → (0 : Fin 4) ∈ S)}
  empty_mem := by simp
  univ_mem := by simp
  sInter_mem := fun _ hD ↦ ⟨fun h0 S hS ↦ (hD hS).1 (h0 S hS),
    fun ⟨h2, h3⟩ S hS ↦ (hD hS).2.1 ⟨h2 S hS, h3 S hS⟩,
    fun ⟨h0, h1⟩ S hS ↦ (hD hS).2.2.1 ⟨h0 S hS, h1 S hS⟩,
    fun ⟨h1, h3⟩ S hS ↦ (hD hS).2.2.2 ⟨h1 S hS, h3 S hS⟩⟩

private lemma maxProofSpace_hull_singleton (p : Fin 4) (hp : p ≠ 0) :
    maxProofSpace.hull ({p} : Set (Fin 4)) = {p} := maxProofSpace.hull_eq_self_iff.mpr
  ⟨fun h0 ↦ absurd (Set.mem_singleton_iff.mp h0).symm hp,
    fun ⟨h2, h3⟩ ↦ absurd (h2.trans h3.symm) (by decide),
    fun ⟨h0, _⟩ ↦ absurd (Set.mem_singleton_iff.mp h0).symm hp,
    fun ⟨h1, h3⟩ ↦ absurd (h1.trans h3.symm) (by decide)⟩

private lemma maxProofSpace_hull_zero : maxProofSpace.hull ({0} : Set (Fin 4)) = {0, 2} := by
  refine Subset.antisymm (maxProofSpace.hull_min (Set.singleton_subset_iff.mpr (by simp))
    ⟨fun _ ↦ by simp, fun ⟨_, h3⟩ ↦ absurd h3 (by decide),
      fun ⟨_, h1⟩ ↦ absurd h1 (by decide), fun ⟨h1, _⟩ ↦ absurd h1 (by decide)⟩) ?_
  intro x hx; rw [maxProofSpace.mem_hull_iff]; intro A hA hsub
  rcases hx with rfl | hx
  exacts [hsub rfl, (Set.mem_singleton_iff.mp hx) ▸ hA.1 (hsub rfl)]

private lemma maxProofSpace_radonTwo : maxProofSpace.radonNumber 2 = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    maxProofSpace.radonNumber_eq_coe_iff (by decide) (by decide)]
  refine ⟨fun P hP ↦ ?_, ⟨{1, 3}, by decide, ?_⟩⟩
  · rw [maxProofSpace.hasRadonPartition_two_iff]
    have hcases : P = {0, 1, 2} ∨ P = {0, 1, 3} ∨ P = {0, 2, 3} ∨ P = {1, 2, 3} := by
      fin_cases P <;> simp at hP <;> decide
    rcases hcases with rfl | rfl | rfl | rfl
    exacts [⟨{0}, {1, 2}, by ext x; fin_cases x <;> simp, Set.disjoint_singleton_left.mpr
        (by decide), 2, by rw [maxProofSpace_hull_zero]; simp, maxProofSpace.subset_hull _
        (by simp)⟩,
      ⟨{3}, {0, 1}, by ext x; fin_cases x <;> simp, Set.disjoint_singleton_left.mpr (by decide),
        3, maxProofSpace.subset_hull _ rfl, maxProofSpace.mem_hull_iff.mpr fun A hA hsub ↦
          hA.2.2.1 ⟨hsub (by simp), hsub (by simp)⟩⟩,
      ⟨{0}, {2, 3}, by ext x; fin_cases x <;> simp, Set.disjoint_singleton_left.mpr (by decide),
        2, by rw [maxProofSpace_hull_zero]; simp, maxProofSpace.subset_hull _ (by simp)⟩,
      ⟨{2}, {1, 3}, by ext x; fin_cases x <;> simp, Set.disjoint_singleton_left.mpr (by decide),
        2, maxProofSpace.subset_hull _ rfl, maxProofSpace.mem_hull_iff.mpr fun A hA hsub ↦
          hA.1 (hA.2.2.2 ⟨hsub (by simp), hsub (by simp)⟩)⟩]
  · simpa [Finset.coe_pair] using
      not_hasRadonPartition_pair_of_hull_singleton maxProofSpace (by decide)
        (maxProofSpace_hull_singleton 1 (by decide)) (maxProofSpace_hull_singleton 3 (by decide))

/-- **Proof counterexample for Lemma 13 (`eckhoff.tex:592-596`)**: on `Fin 4` there exists a
closure space `C` with `C.radonNumber 2 = 3` and maximal nerve families
`M : Fin 4 → Set (Set (Fin 4))` containing singletons, and every such maximal assignment violates
`(J3)` at `(3, 0, 1, 2)`. -/
theorem sec_r23_maximal_proof_counterexample :
    ∃ C : Convex.ClosureSpace (Fin 4),
      C.radonNumber 2 = 3 ∧
      (∃ M : Fin 4 → Set (Set (Fin 4)),
        ∀ p, M p ∈ nerve C Set.univ ∧ ({p} : Set (Fin 4)) ∈ M p ∧
          ∀ F ∈ nerve C Set.univ, M p ⊆ F → F = M p) ∧
      (∀ M : Fin 4 → Set (Set (Fin 4)),
        (∀ p, M p ∈ nerve C Set.univ ∧ ({p} : Set (Fin 4)) ∈ M p ∧
          ∀ F ∈ nerve C Set.univ, M p ⊆ F → F = M p) →
        ({0, 1} : Set (Fin 4)) ∈ M 3 ∧ ({1, 2} : Set (Fin 4)) ∈ M 0 ∧
          ({1, 2} : Set (Fin 4)) ∉ M 3) := by
  refine ⟨maxProofSpace, maxProofSpace_radonTwo, ?_, ?_⟩
  · refine ⟨fun p ↦ {S | (if p = 0 then (2 : Fin 4) else p) ∈ maxProofSpace.hull S}, fun p ↦ ?_⟩
    rw [mem_nerve_iff]
    refine ⟨⟨fun S _ ↦ Set.subset_univ S, if p = 0 then 2 else p,
      Set.mem_iInter₂.mpr fun _ hS ↦ hS⟩, ?_, fun F hF hMF ↦ Subset.antisymm (fun S hSF ↦ ?_) hMF⟩
    · rw [Set.mem_ofPred_eq]; split_ifs with hp
      exacts [hp ▸ by rw [maxProofSpace_hull_zero]; simp, maxProofSpace.subset_hull {p} rfl]
    · obtain ⟨x, hx⟩ := (mem_nerve_iff _ _ _).mp hF |>.2
      let q : Fin 4 := if p = 0 then 2 else p
      have hq0 : q ≠ 0 := by fin_cases p <;> decide
      have hx_eq : x = q := Set.mem_singleton_iff.mp (maxProofSpace_hull_singleton q hq0 ▸
        Set.mem_iInter₂.mp hx {q} (hMF (maxProofSpace.subset_hull {q} rfl)))
      have hS := Set.mem_iInter₂.mp hx S hSF; rwa [hx_eq] at hS
  · intro M hM
    have hmax_eq : ∀ {p q : Fin 4}, M p ⊆ {S | q ∈ maxProofSpace.hull S} →
        M p = {S | q ∈ maxProofSpace.hull S} := fun {p q} hsub ↦
      ((hM p).2.2 {S | q ∈ maxProofSpace.hull S} ((mem_nerve_iff _ _ _).mpr
        ⟨fun _ _ ↦ Set.subset_univ _, q, Set.mem_iInter₂.mpr fun _ h ↦ h⟩) hsub).symm
    have hM3 : M 3 = {S | (3 : Fin 4) ∈ maxProofSpace.hull S} := by
      obtain ⟨x, hx⟩ := (mem_nerve_iff _ _ _).mp (hM 3).1 |>.2
      have hx3 := Set.mem_iInter₂.mp hx {3} (hM 3).2.1
      rw [maxProofSpace_hull_singleton 3 (by decide)] at hx3
      exact hmax_eq fun S hS ↦ hx3 ▸ Set.mem_iInter₂.mp hx S hS
    have hM0 : M 0 = {S | (2 : Fin 4) ∈ maxProofSpace.hull S} := by
      obtain ⟨x, hx⟩ := (mem_nerve_iff _ _ _).mp (hM 0).1 |>.2
      have hx0 := Set.mem_iInter₂.mp hx {0} (hM 0).2.1
      rw [maxProofSpace_hull_zero] at hx0; refine hmax_eq fun S hS ↦ ?_
      have hxS := Set.mem_iInter₂.mp hx S hS
      refine hx0.elim (fun h ↦ ?_) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hxS)
      rw [h] at hxS; exact maxProofSpace.mem_hull_iff.mpr fun A hA hSA ↦
        hA.1 (maxProofSpace.mem_hull_iff.mp hxS A hA hSA)
    refine ⟨?_, ?_, ?_⟩
    · rw [hM3, Set.mem_ofPred_eq, maxProofSpace.mem_hull_iff]
      exact fun A hA hsub ↦ hA.2.2.1 ⟨hsub (by simp), hsub (by simp)⟩
    · rw [hM0, Set.mem_ofPred_eq]; exact maxProofSpace.subset_hull _ (by simp)
    · rw [hM3, Set.mem_ofPred_eq]; intro h3
      rw [maxProofSpace.hull_eq_self_iff.mpr ⟨by simp, by simp, by simp, by simp⟩] at h3
      revert h3; decide

end Erratum9Counterexamples

section Erratum9Repair

private def IsRadonThreeOn {X : Type*} [DecidableEq X] (C : Convex.ClosureSpace X)
    (Q : Finset X) (ℱ : X → Finset (Finset X)) : Prop :=
  (∀ p ∈ Q, ∀ S ∈ ℱ p, S ⊆ Q ∧ S.Nonempty) ∧
  (∀ p ∈ Q, (⋂ S ∈ ℱ p, C.hull (S : Set X)).Nonempty) ∧ (∀ p ∈ Q, ({p} : Finset X) ∈ ℱ p) ∧
  (∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, {p, q} ∈ ℱ r ∨ {p, r} ∈ ℱ q ∨ {q, r} ∈ ℱ p) ∧
  (∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, ∀ s ∈ Q, {q, r} ∈ ℱ p → {r, s} ∈ ℱ q → {r, s} ∈ ℱ p)

private lemma hasRadonPartition_two_triple {X : Type*} (C : Convex.ClosureSpace X)
    {a b c : X} (h : C.HasRadonPartition 2 ({a, b, c} : Set X)) :
    (C.hull {a} ∩ C.hull {b, c}).Nonempty ∨ (C.hull {b} ∩ C.hull {a, c}).Nonempty ∨
      (C.hull {c} ∩ C.hull {a, b}).Nonempty := by
  rw [C.hasRadonPartition_two_iff] at h; obtain ⟨A, B, hunion, hdisj, y, hyA, hyB⟩ := h
  have hAsub : A ⊆ {a, b, c} := hunion ▸ Set.subset_union_left
  have hBsub : B ⊆ {a, b, c} := hunion ▸ Set.subset_union_right
  have hit : ∀ {U V : Set X} {u v w : X}, y ∈ C.hull U → y ∈ C.hull V → Disjoint U V →
      U ⊆ {u, v, w} → V ⊆ {u, v, w} → u ∈ U → v ∈ V → w ∈ V →
      (C.hull {u} ∩ C.hull {v, w}).Nonempty := fun hyU hyV hUV hU hV hu hv hw ↦ ⟨y,
    C.hull_mono (fun z hz ↦ (hU hz).elim id fun h' ↦ h'.elim
      (fun h ↦ absurd (h ▸ hz) (Set.disjoint_right.mp hUV hv))
      (fun h ↦ absurd (Set.mem_singleton_iff.mp h ▸ hz) (Set.disjoint_right.mp hUV hw))) hyU,
    C.hull_mono (fun z hz ↦ (hV hz).elim
      (fun h ↦ absurd (h ▸ hz) (Set.disjoint_left.mp hUV hu)) id) hyV⟩
  have hmem : ∀ z ∈ ({a, b, c} : Set X), z ∈ A ∨ z ∈ B := fun z hz ↦ (hunion ▸ hz : z ∈ A ∪ B)
  have hbac : ({a, b, c} : Set X) = {b, a, c} := by ext; simp [or_left_comm]
  have hcab : ({a, b, c} : Set X) = {c, a, b} := by ext; simp [or_comm, or_left_comm]
  rcases hmem a (by simp) with ha | ha <;> rcases hmem b (by simp) with hb | hb <;>
    rcases hmem c (by simp) with hc | hc
  · obtain ⟨z, hz⟩ := (Set.nonempty_iff_ne_empty (s := B)).mpr fun h0 ↦
      by rw [h0, C.hull_empty] at hyB; exact hyB
    rcases hBsub hz with rfl | rfl | rfl <;> exact absurd hz (Set.disjoint_left.mp hdisj ‹_›)
  exacts [Or.inr (Or.inr (hit hyB hyA hdisj.symm (hcab ▸ hBsub) (hcab ▸ hAsub) hc ha hb)),
    Or.inr (Or.inl (hit hyB hyA hdisj.symm (hbac ▸ hBsub) (hbac ▸ hAsub) hb ha hc)),
    Or.inl (hit hyA hyB hdisj hAsub hBsub ha hb hc),
    Or.inl (hit hyB hyA hdisj.symm hBsub hAsub ha hb hc),
    Or.inr (Or.inl (hit hyA hyB hdisj (hbac ▸ hAsub) (hbac ▸ hBsub) hb ha hc)),
    Or.inr (Or.inr (hit hyA hyB hdisj (hcab ▸ hAsub) (hcab ▸ hBsub) hc ha hb)),
    by obtain ⟨z, hz⟩ := (Set.nonempty_iff_ne_empty (s := A)).mpr fun h0 ↦
        by rw [h0, C.hull_empty] at hyA; exact hyA
       rcases hAsub hz with rfl | rfl | rfl <;> exact absurd hz (Set.disjoint_right.mp hdisj ‹_›)]

/-- **Lemma 13 (finite-`P` repair, `eckhoff.tex:577-596`)**: for any `C : Convex.ClosureSpace X`
with `C.radonNumber 2 ≤ 3` and any finite set `P : Finset X`, trimmed maximal nerve families `ℱ p`
exist for `p ∈ P`, consisting of nonempty subsets of `P` and satisfying `(J1)`–`(J3)`. -/
theorem exists_radonThreeFamily_finset {X : Type*} [DecidableEq X] (C : Convex.ClosureSpace X)
    (hC : C.radonNumber 2 ≤ 3) (P : Finset X) :
    ∃ ℱ : X → Finset (Finset X),
      (∀ p ∈ P, ∀ S ∈ ℱ p, S ⊆ P ∧ S.Nonempty) ∧
      (∀ p ∈ P, (⋂ S ∈ ℱ p, C.hull (S : Set X)).Nonempty) ∧ (∀ p ∈ P, ({p} : Finset X) ∈ ℱ p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, {p, q} ∈ ℱ r ∨ {p, r} ∈ ℱ q ∨ {q, r} ∈ ℱ p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P,
        {q, r} ∈ ℱ p → {r, s} ∈ ℱ q → {r, s} ∈ ℱ p) := by
  classical
  let Ppow := P.powerset
  let InNerve (F : Finset (Finset X)) : Prop := (⋂ S ∈ F, C.hull (S : Set X)).Nonempty
  have hMax : ∀ p ∈ P, ∃ Mp ⊆ Ppow, ({p} : Finset X) ∈ Mp ∧ InNerve Mp ∧
      ∀ F ⊆ Ppow, Mp ⊆ F → InNerve F → F = Mp := fun p hp ↦ by
    let 𝒜 := Ppow.powerset.filter fun F ↦ ({p} : Finset X) ∈ F ∧ InNerve F
    have hne : 𝒜.Nonempty := ⟨{{p}}, Finset.mem_filter.mpr ⟨by simp [Ppow, hp],
      Finset.mem_singleton_self _, p, Set.mem_iInter₂.mpr fun S hS ↦ by
        rw [Finset.mem_singleton.mp hS, Finset.coe_singleton]; exact C.subset_hull _ rfl⟩⟩
    obtain ⟨Mp, hMp𝒜, hMpmax⟩ := Finset.exists_max_image 𝒜 Finset.card hne
    obtain ⟨hMpP, hps, hMn⟩ := Finset.mem_filter.mp hMp𝒜
    exact ⟨Mp, Finset.mem_powerset.mp hMpP, hps, hMn, fun F hFP hMF hFn ↦
      (Finset.eq_of_subset_of_card_le hMF (hMpmax F (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hFP, hMF hps, hFn⟩))).symm⟩
  let M : X → Finset (Finset X) := fun p ↦ if hp : p ∈ P then (hMax p hp).choose else ∅
  have hM_spec : ∀ p ∈ P, M p ⊆ Ppow ∧ ({p} : Finset X) ∈ M p ∧ InNerve (M p) ∧
      ∀ F ⊆ Ppow, M p ⊆ F → InNerve F → F = M p := fun p hp ↦ by
    simp only [M, hp, ↓reduceDIte]; exact (hMax p hp).choose_spec
  have hM_up : ∀ {p}, p ∈ P → ∀ {S S'}, S ∈ M p → S ⊆ S' → S' ∈ Ppow → S' ∈ M p := by
    intro p hp S S' hS hSS' hS'; obtain ⟨x, hx⟩ := (hM_spec p hp).2.2.1
    exact ((hM_spec p hp).2.2.2 (insert S' (M p)) (Finset.insert_subset hS' (hM_spec p hp).1)
      (Finset.subset_insert _ _) ⟨x, Set.mem_iInter₂.mpr fun T hT ↦
        (Finset.mem_insert.mp hT).elim (· ▸ C.hull_mono (Finset.coe_subset.mpr hSS')
          (Set.mem_iInter₂.mp hx S hS)) (Set.mem_iInter₂.mp hx T)⟩) ▸
      Finset.mem_insert_self _ _
  let ℱ : X → Finset (Finset X) := fun p ↦ Ppow.filter fun S ↦
    S = {p} ∨ ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ S = {q, r} ∧ M q ∩ M r ⊆ M p
  have hF_subM : ∀ p ∈ P, ℱ p ⊆ M p := fun p hp S hS ↦ by
    obtain ⟨hSP, rfl | ⟨q, hq, r, hr, _, rfl, hsub⟩⟩ := Finset.mem_filter.mp hS
    exacts [(hM_spec p hp).2.1, hsub (Finset.mem_inter.mpr
      ⟨hM_up hq (hM_spec q hq).2.1 (by simp) hSP, hM_up hr (hM_spec r hr).2.1 (by simp) hSP⟩)]
  have hJ1 : ∀ p ∈ P, ({p} : Finset X) ∈ ℱ p := fun p hp ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp), Or.inl rfl⟩
  have hF_pair : ∀ {a b c : X}, a ∈ P → b ∈ P → c ∈ P → a ≠ b → M a ∩ M b ⊆ M c →
      ({a, b} : Finset X) ∈ ℱ c := fun {a b c} ha hb _ hab hsub ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)),
      Or.inr ⟨a, ha, b, hb, hab, rfl, hsub⟩⟩
  refine ⟨ℱ, fun p _ S hS ↦ ?_, fun p hp ↦ let ⟨x, hx⟩ := (hM_spec p hp).2.2.1; ⟨x,
    Set.mem_iInter₂.mpr fun S hS ↦ Set.mem_iInter₂.mp hx S (hF_subM p hp hS)⟩, hJ1, ?_, ?_⟩
  · obtain ⟨hSP, rfl | ⟨q, _, r, _, _, rfl, _⟩⟩ := Finset.mem_filter.mp hS
    exacts [⟨Finset.mem_powerset.mp hSP, ⟨p, Finset.mem_singleton_self p⟩⟩,
      ⟨Finset.mem_powerset.mp hSP, ⟨q, Finset.mem_insert_self q {r}⟩⟩]
  · intro p hp q hq r hr
    have hM_ext : ∀ {a b c : X}, a ∈ P → b ∈ P → c ∈ P → a ≠ b → ∀ y : X,
        y ∈ (⋂ S ∈ M c, C.hull (S : Set X)) →
        y ∈ (⋂ S ∈ M a ∩ M b, C.hull (S : Set X)) → ({a, b} : Finset X) ∈ ℱ c :=
      fun {a b c} ha hb hc hab y hyc hyab ↦
        have heq : M c ∪ (M a ∩ M b) = M c := (hM_spec c hc).2.2.2 (M c ∪ (M a ∩ M b))
          (Finset.union_subset (hM_spec c hc).1 (Finset.inter_subset_left.trans (hM_spec a ha).1))
          Finset.subset_union_left ⟨y, Set.mem_iInter₂.mpr fun S hS ↦
            (Finset.mem_union.mp hS).elim (Set.mem_iInter₂.mp hyc S) (Set.mem_iInter₂.mp hyab S)⟩
        hF_pair ha hb hc hab (heq ▸ Finset.subset_union_right)
    have hsame : ∀ {a b c : X}, a ∈ P → b ∈ P → c ∈ P → a ≠ b → ∀ x : X,
        x ∈ (⋂ S ∈ M a, C.hull (S : Set X)) → x ∈ (⋂ S ∈ M c, C.hull (S : Set X)) →
        ({a, b} : Finset X) ∈ ℱ c := fun ha hb hc hab x hxa hxc ↦ hM_ext ha hb hc hab x
      hxc (Set.mem_iInter₂.mpr fun S hS ↦ Set.mem_iInter₂.mp hxa S (Finset.mem_inter.mp hS).1)
    by_cases hpq : p = q
    · subst hpq; by_cases hpr : p = r
      · subst hpr; exact Or.inl (by simpa using hJ1 p hp)
      · exact Or.inr (Or.inl (hF_pair hp hr hp hpr Finset.inter_subset_left))
    by_cases hpr : p = r
    · subst hpr; exact Or.inl (hF_pair hp hq hp hpq Finset.inter_subset_left)
    by_cases hqr : q = r
    · subst hqr; exact Or.inl (hF_pair hp hq hq hpq Finset.inter_subset_right)
    obtain ⟨xp, hxp⟩ := (hM_spec p hp).2.2.1; obtain ⟨xq, hxq⟩ := (hM_spec q hq).2.2.1
    obtain ⟨xr, hxr⟩ := (hM_spec r hr).2.2.1
    by_cases hxpq : xp = xq
    · exact Or.inr (Or.inl (hsame hp hr hq hpr xp hxp (hxpq ▸ hxq)))
    by_cases hxpr : xp = xr
    · exact Or.inl (hsame hp hq hr hpq xp hxp (hxpr ▸ hxr))
    by_cases hxqr : xq = xr
    · exact Or.inl (Finset.pair_comm q p ▸ hsame hq hp hr (Ne.symm hpq) xq hxq (hxqr ▸ hxr))
    have hcard : ({xp, xq, xr} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxpq, hxpr]), Finset.card_pair hxqr]
    have hrad := (C.radonNumber_le_iff_finset (by decide : 1 ≤ 2)).mp hC {xp, xq, xr} hcard.ge
    have step : ∀ {a b c : X}, a ∈ P → b ∈ P → c ∈ P → a ≠ b → ∀ {xc xa xb y : X},
        xc ∈ (⋂ S ∈ M c, C.hull (S : Set X)) → xa ∈ (⋂ S ∈ M a, C.hull (S : Set X)) →
        xb ∈ (⋂ S ∈ M b, C.hull (S : Set X)) → y ∈ C.hull {xc} → y ∈ C.hull {xa, xb} →
        ({a, b} : Finset X) ∈ ℱ c := fun {a b c} ha hb hc hab {xc xa xb y} hxc hxa hxb hyc hyab ↦
      hM_ext ha hb hc hab _
        (Set.mem_iInter₂.mpr fun S hS ↦ C.hull_min
          (Set.singleton_subset_iff.mpr (Set.mem_iInter₂.mp hxc S hS)) (C.hull_mem _) hyc)
        (Set.mem_iInter₂.mpr fun S hS ↦ C.hull_min (fun t ht ↦ (Set.mem_insert_iff.mp ht).elim
          (· ▸ Set.mem_iInter₂.mp hxa S (Finset.mem_inter.mp hS).1)
          (fun h ↦ (Set.mem_singleton_iff.mp h) ▸
            Set.mem_iInter₂.mp hxb S (Finset.mem_inter.mp hS).2)) (C.hull_mem _) hyab)
    rcases hasRadonPartition_two_triple C (by simpa [Finset.coe_insert] using hrad)
      with ⟨y, hyp, hyqr⟩ | ⟨y, hyq, hypr⟩ | ⟨y, hyr, hypq⟩
    exacts [Or.inr (Or.inr (step hq hr hp hqr hxp hxq hxr hyp hyqr)),
      Or.inr (Or.inl (step hp hr hq hpr hxq hxp hxr hyq hypr)),
      Or.inl (step hp hq hr hpq hxr hxp hxq hyr hypq)]
  · intro p hp q hq r hr s hs h1 h2
    have hM_of_pair : ∀ {a b c : X}, ({a, b} : Finset X) ∈ ℱ c →
        (a = b ∧ a = c) ∨ (a ≠ b ∧ M a ∩ M b ⊆ M c) := fun {a b c} hmem ↦ by
      obtain ⟨_, heq | ⟨u, _, v, _, huv, heq, hsub⟩⟩ := Finset.mem_filter.mp hmem
      · have ha : a = c := Finset.mem_singleton.mp (heq ▸ by simp)
        exact Or.inl ⟨ha.trans (Finset.mem_singleton.mp (heq ▸ by simp)).symm, ha⟩
      · have hab : a ≠ b := fun h ↦ by
          have hc := congrArg Finset.card heq; simp [h, Finset.card_pair huv] at hc
        refine Or.inr ⟨hab, ?_⟩
        rcases Finset.mem_insert.mp (heq ▸ (by simp : a ∈ ({a, b} : Finset X))) with rfl | h1 <;>
          rcases Finset.mem_insert.mp (heq ▸ (by simp : b ∈ ({a, b} : Finset X))) with rfl | h2
        exacts [absurd rfl hab, (Finset.mem_singleton.mp h2) ▸ hsub,
          (Finset.mem_singleton.mp h1) ▸ Finset.inter_comm (M b) (M v) ▸ hsub,
          absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hab]
    rcases hM_of_pair h2 with ⟨rfl, rfl⟩ | ⟨hrs, hsub2⟩
    · rcases hM_of_pair h1 with ⟨_, hqp⟩ | ⟨hneq, _⟩
      exacts [by simpa [hqp] using hJ1 p hp, absurd rfl hneq]
    · rcases hM_of_pair h1 with ⟨_, rfl⟩ | ⟨_, hsub1⟩
      exacts [hF_pair hr hs hp hrs hsub2, hF_pair hr hs hp hrs fun x hx ↦
        hsub1 (Finset.mem_inter.mpr ⟨hsub2 hx, (Finset.mem_inter.mp hx).1⟩)]

end Erratum9Repair

section Erratum10Selection

private def selProofSpace : Convex.ClosureSpace (Fin 5) where
  sets := {S | ((∃ p : Fin 5, p.1 < 3 ∧ p ∈ S) → (3 : Fin 5) ∈ S) ∧
    ((∃ p q : Fin 5, p.1 < 3 ∧ q.1 < 3 ∧ p ≠ q ∧ p ∈ S ∧ q ∈ S) → (4 : Fin 5) ∈ S)}
  empty_mem := ⟨fun ⟨_, _, h⟩ ↦ False.elim h, fun ⟨_, _, _, _, _, h, _⟩ ↦ False.elim h⟩
  univ_mem := ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  sInter_mem := fun _ hD ↦ ⟨fun ⟨p, hp, hmem⟩ S hS ↦ (hD hS).1 ⟨p, hp, hmem S hS⟩,
    fun ⟨p, q, hp, hq, hne, hpS, hqS⟩ S hS ↦ (hD hS).2 ⟨p, q, hp, hq, hne, hpS S hS, hqS S hS⟩⟩

private lemma selProofSpace_hull_singleton_ge3 (a : Fin 5) (ha : 3 ≤ a.1) :
    selProofSpace.hull ({a} : Set (Fin 5)) = {a} := selProofSpace.hull_eq_self_iff.mpr
  ⟨fun ⟨_, hp, hpa⟩ ↦ by rw [Set.mem_singleton_iff.mp hpa] at hp; omega,
    fun ⟨_, _, hp, _, _, hpS, _⟩ ↦ by rw [Set.mem_singleton_iff.mp hpS] at hp; omega⟩

private lemma selProofSpace_hull_singleton_lt3 (a : Fin 5) (ha : a.1 < 3) :
    selProofSpace.hull ({a} : Set (Fin 5)) = {a, 3} := by
  refine Subset.antisymm (selProofSpace.hull_min (Set.singleton_subset_iff.mpr (by simp))
    ⟨fun _ ↦ Or.inr rfl, fun ⟨_, _, hp, hq, hpq, hpS, hqS⟩ ↦ by
      rcases hpS with rfl | rfl <;> rcases hqS with rfl | rfl
      exacts [absurd rfl hpq, absurd hq (by decide), absurd hp (by decide),
        absurd hp (by decide)]⟩) fun x hx ↦ ?_
  rw [selProofSpace.mem_hull_iff]; intro A hA hsub
  exact hx.elim (· ▸ hsub rfl) fun hx3 ↦ (Set.mem_singleton_iff.mp hx3) ▸ hA.1 ⟨a, ha, hsub rfl⟩

private lemma selProofSpace_isT0 : selProofSpace.IsT0 := by
  rw [selProofSpace.isT0_iff_hull_singleton_injective]; intro a b hab; dsimp only at hab
  by_cases ha : 3 ≤ a.1
  · have hb := selProofSpace.subset_hull ({b} : Set (Fin 5)) rfl
    rw [← hab, selProofSpace_hull_singleton_ge3 a ha] at hb
    exact (Set.mem_singleton_iff.mp hb).symm
  have ha' := selProofSpace.subset_hull ({a} : Set (Fin 5)) rfl
  by_cases hb : 3 ≤ b.1
  · rw [hab, selProofSpace_hull_singleton_ge3 b hb] at ha'; exact Set.mem_singleton_iff.mp ha'
  rw [hab, selProofSpace_hull_singleton_lt3 b (by omega)] at ha'
  exact ha'.elim id fun h3 ↦ by rw [Set.mem_singleton_iff.mp h3] at ha; omega

private lemma selProofSpace_radonTwo : selProofSpace.radonNumber 2 = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    selProofSpace.radonNumber_eq_coe_iff (by decide) (by decide)]
  refine ⟨fun Q hQ ↦ ?_, ⟨{3, 4}, by decide, ?_⟩⟩
  · rw [selProofSpace.hasRadonPartition_two_iff]
    by_cases h3 : (3 : Fin 5) ∈ Q
    · obtain ⟨p, hpQ, hplt⟩ : ∃ p ∈ Q, p.1 < 3 := by_contra fun h ↦ by
        push Not at h
        exact absurd (Finset.card_le_card (fun x hx ↦ by have := h x hx; fin_cases x <;>
          simp_all : Q ⊆ {3, 4})) (by rw [hQ]; decide)
      have hp3 : p ≠ 3 := fun h ↦ by subst h; simp at hplt
      exact ⟨{3}, (Q : Set (Fin 5)) \ {3}, Set.singleton_union.trans
          (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem h3)),
        Set.disjoint_singleton_left.mpr (by simp), 3, selProofSpace.subset_hull _ rfl,
        selProofSpace.mem_hull_iff.mpr fun A hA hsub ↦ hA.1 ⟨p, hplt, hsub ⟨hpQ, hp3⟩⟩⟩
    by_cases h4 : (4 : Fin 5) ∈ Q
    · obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h4, hQ])
      obtain ⟨hp4, hpQ⟩ := Finset.mem_erase.mp (hpair ▸ by simp : p ∈ Q.erase 4)
      obtain ⟨hq4, hqQ⟩ := Finset.mem_erase.mp (hpair ▸ by simp : q ∈ Q.erase 4)
      have hplt : p.1 < 3 := by have : p ≠ 3 := fun h ↦ h3 (h ▸ hpQ); fin_cases p <;> simp_all
      have hqlt : q.1 < 3 := by have : q ≠ 3 := fun h ↦ h3 (h ▸ hqQ); fin_cases q <;> simp_all
      exact ⟨{4}, (Q : Set (Fin 5)) \ {4}, Set.singleton_union.trans
          (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem h4)),
        Set.disjoint_singleton_left.mpr (by simp), 4, selProofSpace.subset_hull _ rfl,
        selProofSpace.mem_hull_iff.mpr fun A hA hsub ↦
          hA.2 ⟨p, q, hplt, hqlt, hpq, hsub ⟨hpQ, hp4⟩, hsub ⟨hqQ, hq4⟩⟩⟩
    have hQeq : Q = {0, 1, 2} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      have : x ≠ 3 := fun h ↦ h3 (h ▸ hx); have : x ≠ 4 := fun h ↦ h4 (h ▸ hx)
      fin_cases x <;> simp_all) (by rw [hQ]; decide)
    refine ⟨{0}, {1, 2}, by rw [hQeq]; ext x; fin_cases x <;> simp,
      Set.disjoint_singleton_left.mpr (by decide), 3,
      by rw [selProofSpace_hull_singleton_lt3 0 (by decide)]; simp,
      selProofSpace.mem_hull_iff.mpr fun A hA hsub ↦ hA.1 ⟨1, by decide, hsub (by simp)⟩⟩
  · simpa [Finset.coe_pair] using not_hasRadonPartition_pair_of_hull_singleton selProofSpace
      (by decide) (selProofSpace_hull_singleton_ge3 3 (by decide))
      (selProofSpace_hull_singleton_ge3 4 (by decide))

/-- **Proof counterexample for Proposition 4 (`eckhoff.tex:597-603`)**: there exists a `T₀`
closure space `C` on `Fin 5` with `C.radonNumber 2 = 3` and a `3`-element set `P = {0, 1, 2}` such
that `p ∉ C.hull {q, r}` for all distinct `p, q, r ∈ P`, refuting the
`I = {(p, q, r) : p ∈ conv {q, r}}` proof without `T₁`. -/
theorem prop_r23sel_proof_false_nonT1 :
    ∃ (C : Convex.ClosureSpace (Fin 5)) (P : Finset (Fin 5)),
      C.IsT0 ∧ C.radonNumber 2 = 3 ∧ P.card = 3 ∧
      ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
        p ∉ C.hull ({q, r} : Set (Fin 5)) := by
  refine ⟨selProofSpace, {0, 1, 2}, selProofSpace_isT0, selProofSpace_radonTwo, by decide, ?_⟩
  intro p hp q _ r _ hpq hpr _ hp_mem
  have hsub : selProofSpace.hull ({q, r} : Set (Fin 5)) ⊆ {q, r, 3, 4} :=
    selProofSpace.hull_min (fun x hx ↦ hx.elim Or.inl fun h ↦ Or.inr (Or.inl h))
      ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hp_in := hsub hp_mem; fin_cases p <;> simp_all

/-- **Proposition 4 (Selection theorem, nonempty ambient)**: for any closure space `C` on a
nonempty type `X` with `C.radonNumber 2 ≤ 3` and any finite `P : Finset X`, there exists `x : X`
contained in `C.hull S` for at least `(1 / 3) * (#P).choose 2` (in fact
`3 * #ℋ ≥ (#P).choose 2 + 2 * (#P - 1)`) unordered pairs `S ∈ P.powersetCard 2`. -/
theorem selection_r23_of_nonempty {X : Type*} [Nonempty X] (C : Convex.ClosureSpace X)
    (hC : C.radonNumber 2 ≤ 3) (P : Finset X) :
    ∃ x : X,
      P.card.choose 2 + 2 * (P.card - 1) ≤
        3 * ({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard ∧
      (1 / 3 : ℝ) * (P.card.choose 2 : ℝ) ≤
        (({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard : ℝ) := by
  classical
  by_cases hP1 : P.card ≤ 1
  · refine ⟨Classical.arbitrary X, ?_, ?_⟩ <;>
      simp [Nat.choose_eq_zero_of_lt (by omega : P.card < 2), (by omega : P.card - 1 = 0)]
  · obtain ⟨ℱ, _, hnerve, hJ1, hJ2, _⟩ := exists_radonThreeFamily_finset C hC P
    let 𝒜 : X → Finset (Finset X) := fun p ↦ (P.powersetCard 2).filter fun S ↦ p ∉ S ∧ S ∈ ℱ p
    let ℐ := P.sigma 𝒜
    have hcov : P.powersetCard 3 ⊆ ℐ.image fun ps ↦ insert ps.1 ps.2 := fun T hT ↦ by
      obtain ⟨hTP, hT3⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
      have hpair : ∀ {u v w : X}, u ∈ P → v ∈ P → w ∈ P → u ≠ v → u ≠ w → v ≠ w →
          ({u, v, w} : Finset X) = {a, b, c} → {u, v} ∈ ℱ w →
          ({a, b, c} : Finset X) ∈ ℐ.image fun ps ↦ insert ps.1 ps.2 :=
        fun {u v w} hu hv hw huv huw hvw heq hm ↦ Finset.mem_image.mpr ⟨⟨w, {u, v}⟩,
          Finset.mem_sigma.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩,
            by simp [huw.symm, hvw.symm], hm⟩⟩, by rw [← heq]; ext z; simp; tauto⟩
      have ⟨haP, hbP, hcP⟩ : a ∈ P ∧ b ∈ P ∧ c ∈ P :=
        ⟨hTP (by simp), hTP (by simp), hTP (by simp)⟩
      rcases hJ2 a haP b hbP c hcP with h | h | h
      exacts [hpair haP hbP hcP hab hac hbc rfl h,
        hpair haP hcP hbP hac hab hbc.symm (by ext z; simp; tauto) h,
        hpair hbP hcP haP hbc hab.symm hac.symm (by ext z; simp; tauto) h]
    have hchoose3 : P.card.choose 3 ≤ ∑ p ∈ P, (𝒜 p).card := by
      rw [← Finset.card_powersetCard 3 P, ← Finset.card_sigma P 𝒜]
      exact (Finset.card_le_card hcov).trans Finset.card_image_le
    obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image P (fun p ↦ (𝒜 p).card)
      (Finset.card_pos.mp (by omega))
    have hsum_le : P.card.choose 3 ≤ P.card * (𝒜 p₀).card :=
      hchoose3.trans ((Finset.sum_le_sum fun p hp ↦ hp₀_max p hp).trans (by simp))
    obtain ⟨x, hx⟩ := hnerve p₀ hp₀
    let ℋ := (P.powersetCard 2).filter fun S : Finset X ↦ x ∈ C.hull (S : Set X)
    let ℬ := (P.erase p₀).image fun y ↦ ({p₀, y} : Finset X)
    have hAsubH : 𝒜 p₀ ⊆ ℋ := fun S hS ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hS).1, Set.mem_iInter₂.mp hx S (Finset.mem_filter.mp hS).2.2⟩
    have hBsubH : ℬ ⊆ ℋ := fun S hS ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hp₀
        (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hy)),
        Finset.card_pair (Finset.ne_of_mem_erase hy).symm⟩, C.hull_mono
        (Finset.coe_subset.mpr (by simp)) (Set.mem_iInter₂.mp hx {p₀} (hJ1 p₀ hp₀))⟩
    have hdisj : Disjoint (𝒜 p₀) ℬ := Finset.disjoint_left.mpr fun S hSA hSB ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hSB
      exact (Finset.mem_filter.mp hSA).2.1 (Finset.mem_insert_self p₀ {y})
    have hBcard : ℬ.card = P.card - 1 := by
      rw [Finset.card_image_of_injOn fun y₁ hy₁ y₂ _ (heq : ({p₀, y₁} : Finset X) = {p₀, y₂}) ↦
        (Finset.mem_insert.mp (heq ▸ (by simp : y₁ ∈ ({p₀, y₁} : Finset X)))).elim
          (fun h ↦ absurd h (Finset.ne_of_mem_erase hy₁)) Finset.mem_singleton.mp,
        Finset.card_erase_of_mem hp₀]
    have hcard_H : (𝒜 p₀).card + (P.card - 1) ≤ ℋ.card := by
      rw [← hBcard, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hAsubH hBsubH)
    let m := P.card - 1; have hPeq : P.card = m + 1 := by omega
    have hm_choose : m.choose 2 ≤ 3 * (𝒜 p₀).card := Nat.le_of_mul_le_mul_left (calc
      (m + 1) * m.choose 2 = (m + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq m 2
      _ = 3 * P.card.choose 3 := by rw [hPeq, mul_comm]
      _ ≤ 3 * (P.card * (𝒜 p₀).card) := Nat.mul_le_mul_left 3 hsum_le
      _ = (m + 1) * (3 * (𝒜 p₀).card) := by rw [hPeq]; ring) (Nat.succ_pos m)
    have hpas : P.card.choose 2 = m + m.choose 2 := by rw [hPeq, Nat.choose_succ_succ]; simp
    have hH_ncard : ({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard =
        ℋ.card := by
      rw [← Set.ncard_coe_finset ℋ]
      congr 1; ext S; simp [ℋ]
    have hR : (P.card.choose 2 : ℝ) ≤ 3 * (ℋ.card : ℝ) := by norm_cast; omega
    refine ⟨x, ?_, ?_⟩ <;> rw [hH_ncard]
    · omega
    · linarith

/-- **Proposition 4 (Selection theorem, nonempty `P`)**: variant of `selection_r23_of_nonempty`
without `[Nonempty X]`, assuming `P.Nonempty`. -/
theorem selection_r23_of_finset_nonempty {X : Type*} (C : Convex.ClosureSpace X)
    (hC : C.radonNumber 2 ≤ 3) {P : Finset X} (hP : P.Nonempty) :
    ∃ x : X,
      P.card.choose 2 + 2 * (P.card - 1) ≤
        3 * ({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard ∧
      (1 / 3 : ℝ) * (P.card.choose 2 : ℝ) ≤
        (({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard : ℝ) :=
  let : Nonempty X := ⟨hP.choose⟩; selection_r23_of_nonempty C hC P

/-- **Proposition 4 (Selection theorem, `eckhoff.tex:189-195`)**: if `C.radonNumber 2 = 3` and
`P : Finset X`, there exists `x : X` contained in `C.hull S` for at least `(1 / 3) * (#P).choose 2`
(in fact `3 * #ℋ ≥ (#P).choose 2 + 2 * (#P - 1)`) unordered pairs `S ∈ P.powersetCard 2`. -/
theorem selection_r23 {X : Type*} (C : Convex.ClosureSpace X)
    (hC : C.radonNumber 2 = 3) (P : Finset X) :
    ∃ x : X,
      P.card.choose 2 + 2 * (P.card - 1) ≤
        3 * ({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard ∧
      (1 / 3 : ℝ) * (P.card.choose 2 : ℝ) ≤
        (({S : Finset X | S ∈ P.powersetCard 2 ∧ x ∈ C.hull (S : Set X)}).ncard : ℝ) :=
  let : Nonempty X := C.nonempty_of_two_lt_radonNumber (by decide : 1 ≤ 2) (by rw [hC]; decide)
  selection_r23_of_nonempty C hC.le P

end Erratum10Selection

section Erratum11Jamison

private lemma isRadonThreeOn_restrict {X : Type*} [DecidableEq X] {C : Convex.ClosureSpace X}
    {Q Q' : Finset X} {ℱ : X → Finset (Finset X)} (hℱ : IsRadonThreeOn C Q ℱ) (hQQ' : Q' ⊆ Q) :
    IsRadonThreeOn C Q' (fun x ↦ (ℱ x).filter (· ⊆ Q')) := by
  obtain ⟨hsub, hnerve, hJ1, hJ2, hJ3⟩ := hℱ
  have hp : ∀ {a b : X}, a ∈ Q' → b ∈ Q' → ({a, b} : Finset X) ⊆ Q' :=
    fun ha hb ↦ Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  refine ⟨fun p hpQ S hS ↦ ⟨(Finset.mem_filter.mp hS).2,
      (hsub p (hQQ' hpQ) S (Finset.mem_filter.mp hS).1).2⟩,
    fun p hpQ ↦ let ⟨x, hx⟩ := hnerve p (hQQ' hpQ); ⟨x, Set.mem_iInter₂.mpr fun S hS ↦
      Set.mem_iInter₂.mp hx S (Finset.mem_filter.mp hS).1⟩,
    fun p hpQ ↦ Finset.mem_filter.mpr ⟨hJ1 p (hQQ' hpQ), Finset.singleton_subset_iff.mpr hpQ⟩,
    fun p h1 q h2 r h3 ↦ (hJ2 p (hQQ' h1) q (hQQ' h2) r (hQQ' h3)).elim
      (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨h, hp h1 h2⟩)) (·.elim
        (fun h' ↦ Or.inr (Or.inl (Finset.mem_filter.mpr ⟨h', hp h1 h3⟩)))
        (fun h' ↦ Or.inr (Or.inr (Finset.mem_filter.mpr ⟨h', hp h2 h3⟩)))),
    fun p h1 q h2 r h3 s h4 ha hb ↦ Finset.mem_filter.mpr ⟨hJ3 p (hQQ' h1) q (hQQ' h2) r (hQQ' h3)
      s (hQQ' h4) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1, hp h3 h4⟩⟩

private lemma exists_pair_mem_all_of_card_ge_two {X : Type*} [DecidableEq X]
    {C : Convex.ClosureSpace X} :
    ∀ (n : ℕ) (Q : Finset X) (ℱ : X → Finset (Finset X)),
      IsRadonThreeOn C Q ℱ → Q.card = n → 2 ≤ n →
      ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ ∀ r ∈ Q, r ≠ p → r ≠ q → ({p, q} : Finset X) ∈ ℱ r := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q ℱ hℱ hQcard hn2
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hQcard
      exact ⟨p, by simp, q, by simp, hpq, fun r hr hrp hrq ↦ by simp_all⟩
    · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hQcard
      rcases hℱ.2.2.2.1 p (by simp) q (by simp) r (by simp) with h | h | h
      exacts [⟨p, by simp, q, by simp, hpq, fun t ht htp htq ↦ by simp_all⟩,
        ⟨p, by simp, r, by simp, hpr, fun t ht htp htr ↦ by simp_all⟩,
        ⟨q, by simp, r, by simp, hqr, fun t ht htq htr ↦ by simp_all⟩]
    · obtain ⟨s, hsQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      obtain ⟨p, hpQ', q, hqQ', hpq, hPQ'⟩ :=
        ih (n - 1) (by omega) (Q.erase s) (fun x ↦ (ℱ x).filter (· ⊆ Q.erase s))
          (isRadonThreeOn_restrict hℱ (Finset.erase_subset s Q))
          (by rw [Finset.card_erase_of_mem hsQ, hQcard]) (by omega)
      have hpQ := Finset.mem_of_mem_erase hpQ'; have hqQ := Finset.mem_of_mem_erase hqQ'
      have hPQ : ∀ r ∈ Q, r ≠ p → r ≠ q → r ≠ s → ({p, q} : Finset X) ∈ ℱ r := fun r h1 h2 h3 h4 ↦
        (Finset.mem_filter.mp (hPQ' r (Finset.mem_erase.mpr ⟨h4, h1⟩) h2 h3)).1
      by_cases hpqs : ({p, q} : Finset X) ∈ ℱ s
      · exact ⟨p, hpQ, q, hqQ, hpq, fun r h1 h2 h3 ↦
          if h4 : r = s then h4 ▸ hpqs else hPQ r h1 h2 h3 h4⟩
      rcases hℱ.2.2.2.1 p hpQ q hqQ s hsQ with h | h | h
      · exact absurd h hpqs
      · exact ⟨p, hpQ, s, hsQ, Finset.ne_of_mem_erase hpQ', fun r hrQ hrp hrs ↦
          if hrq : r = q then hrq ▸ h else hℱ.2.2.2.2 r hrQ q hqQ p hpQ s hsQ
            (Finset.pair_comm p q ▸ hPQ r hrQ hrp hrq hrs) h⟩
      · exact ⟨q, hqQ, s, hsQ, Finset.ne_of_mem_erase hqQ', fun r hrQ hrq hrs ↦
          if hrp : r = p then hrp ▸ h else
            hℱ.2.2.2.2 r hrQ p hpQ q hqQ s hsQ (hPQ r hrQ hrp hrq hrs) h⟩

private lemma exists_disjoint_of_isRadonThreeOn {X : Type*} [DecidableEq X]
    {C : Convex.ClosureSpace X} :
    ∀ (m : ℕ) (Q : Finset X) (ℱ : X → Finset (Finset X)),
      IsRadonThreeOn C Q ℱ → Q.card = 2 * m + 1 →
      ∃ p ∈ Q, ∃ 𝒟 ⊆ ℱ p, 𝒟.card = m + 1 ∧ (𝒟 : Set (Finset X)).PairwiseDisjoint id := by
  intro m; induction m with
  | zero =>
    intro Q ℱ hℱ hQcard; obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hQcard
    exact ⟨p, Finset.mem_singleton_self p, {{p}},
      Finset.singleton_subset_iff.mpr (hℱ.2.2.1 p (by simp)), by simp, by simp⟩
  | succ m ih =>
    intro Q ℱ hℱ hQcard
    obtain ⟨p, hpQ, q, hqQ, hpq, hpair⟩ :=
      exists_pair_mem_all_of_card_ge_two (2 * (m + 1) + 1) Q ℱ hℱ hQcard (by omega)
    let Q' := (Q.erase p).erase q
    have hQ'card : Q'.card = 2 * m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqQ⟩),
        Finset.card_erase_of_mem hpQ, hQcard]; omega
    obtain ⟨r, hrQ', 𝒟', h𝒟'sub, h𝒟'card, h𝒟'disj⟩ := ih Q' (fun x ↦ (ℱ x).filter (· ⊆ Q'))
      (isRadonThreeOn_restrict hℱ ((Finset.erase_subset q _).trans (Finset.erase_subset p Q)))
      hQ'card
    have hrQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrQ')
    have hpqr : ({p, q} : Finset X) ∈ ℱ r := hpair r hrQ
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hrQ')) (Finset.ne_of_mem_erase hrQ')
    have hdisj_new : ∀ S ∈ 𝒟', Disjoint ({p, q} : Finset X) S := fun S hS ↦
      Finset.disjoint_left.mpr fun x hx hxS ↦ by
        have hxQ' : x ∈ Q' := (Finset.mem_filter.mp (h𝒟'sub hS)).2 hxS
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact Finset.notMem_erase x Q (Finset.mem_of_mem_erase hxQ')
        · rw [Finset.mem_singleton.mp h] at hxQ'; exact Finset.notMem_erase q _ hxQ'
    have hnotmem : ({p, q} : Finset X) ∉ 𝒟' := fun h ↦ Finset.disjoint_left.mp
      (hdisj_new _ h) (Finset.mem_insert_self p {q}) (Finset.mem_insert_self p {q})
    refine ⟨r, hrQ, insert {p, q} 𝒟',
      Finset.insert_subset hpqr (h𝒟'sub.trans (Finset.filter_subset _ _)),
      by rw [Finset.card_insert_of_notMem hnotmem, h𝒟'card], by
        rw [Finset.coe_insert]
        exact Set.pairwiseDisjoint_insert.mpr ⟨h𝒟'disj, fun S hS _ ↦ hdisj_new S hS⟩⟩

/-- **Theorem 14 (Jamison's theorem, `eckhoff.tex:606-629`)**: for `C : Convex.ClosureSpace X`
with `C.radonNumber 2 ≤ 3` and `1 ≤ k`, `C.radonNumber k ≤ 2 * (k - 1) + 1`. -/
theorem radonNumber_le_of_radonTwo_le_three {X : Type*} (C : Convex.ClosureSpace X)
    (hC : C.radonNumber 2 ≤ 3) {k : ℕ} (hk : 1 ≤ k) :
    C.radonNumber k ≤ ((2 * (k - 1) + 1 : ℕ) : ℕ∞) := by
  classical
  rw [C.radonNumber_le_iff_finset_eq hk]; intro P hPcard
  obtain ⟨ℱ, hℱ⟩ := exists_radonThreeFamily_finset C hC P
  obtain ⟨r, hrQ, 𝒟, h𝒟sub, h𝒟card, h𝒟disj⟩ :=
    exists_disjoint_of_isRadonThreeOn (k - 1) P ℱ hℱ (by omega)
  let 𝒢 : Finset (Set X) := 𝒟.image (fun S : Finset X ↦ (S : Set X))
  refine (nerve_isNerveDisjoint_iff C hk (P : Set X)).mpr (isNerveDisjoint_finset_iff.mpr
    ⟨𝒢, (mem_nerve_iff _ _ _).mpr ⟨fun S hS ↦ ?_, ?_⟩,
      by rw [Finset.card_image_of_injective _ Finset.coe_injective, h𝒟card]; omega, ?_⟩)
  · rw [Finset.mem_coe, Finset.mem_image] at hS; obtain ⟨T, hT, rfl⟩ := hS
    exact Finset.coe_subset.mpr (hℱ.1 r hrQ T (h𝒟sub hT)).1
  · obtain ⟨x, hx⟩ := hℱ.2.1 r hrQ; refine ⟨x, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_image] at hS; obtain ⟨T, hT, rfl⟩ := hS
    exact Set.mem_iInter₂.mp hx T (h𝒟sub hT)
  · intro S₁ hS₁ S₂ hS₂ hne; rw [Finset.mem_coe, Finset.mem_image] at hS₁ hS₂
    obtain ⟨T₁, hT₁, rfl⟩ := hS₁; obtain ⟨T₂, hT₂, rfl⟩ := hS₂
    exact Finset.disjoint_coe.mpr (h𝒟disj hT₁ hT₂ fun h ↦ hne (congrArg _ h))

/-- Specialization of `radonNumber_le_of_radonTwo_le_three` to `C.radonNumber 2 = 3`. -/
theorem radonNumber_le_of_radonTwo_eq_three {X : Type*} (C : Convex.ClosureSpace X)
    (hC : C.radonNumber 2 = 3) {k : ℕ} (hk : 1 ≤ k) :
    C.radonNumber k ≤ ((2 * (k - 1) + 1 : ℕ) : ℕ∞) :=
  radonNumber_le_of_radonTwo_le_three C hC.le hk

end Erratum11Jamison

end Papers.arxiv_1009_2384
