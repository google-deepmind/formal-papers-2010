module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.UniformQuotients
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Shared Isometries of Generating Families

This module formalizes Theorem 14 and Lemma 19 from
Section 4 of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of Groups"*
(`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms; the concrete Examples 15–18 and
Example 20 are formalized in `Papers.«arxiv-1005.5569».SharedIsometriesExamples`.

## Main declarations

- `Papers.«arxiv-1005.5569».asymSharedIsomMulEquiv`: Theorem 14(A),
  `G ≃* AsymSharedIsomSubgroup G (asymGenFamilies G)`.
- `Papers.«arxiv-1005.5569».IsBartholdiGenSet`,
  `Papers.«arxiv-1005.5569».sharedSymmIsomMulEquivOfBartholdi`: Theorem 14(B).
- `Papers.«arxiv-1005.5569».invMulAut`, `Papers.«arxiv-1005.5569».InvAction`,
  `Papers.«arxiv-1005.5569».sharedSymmIsomMulEquivOfCommNoTwoTorsion`: Theorem 14(C).
- `Papers.«arxiv-1005.5569».IsMinimalGenSet`,
  `Papers.«arxiv-1005.5569».sharedSymmIsomMulEquivOfOrderTwoGen`: Theorem 14(D).
- `Papers.«arxiv-1005.5569».sharedIsomSubgroup_mulEquiv_of_isometry_family`,
  `Papers.«arxiv-1005.5569».asymSharedIsomSubgroup_mulEquiv_of_isometry_family`,
  and the four transfer corollaries (A)–(D): Lemma 19.

## Source correspondence

- Theorem 14 (`main.tex`, lines 652–777): Theorem 14(A)–(D).
- Lemma 19 (`main.tex`, lines 867–897): Lemma 19 and corollaries.

## Formalization notes

None for Theorem 14 or Lemma 19; see `SharedIsometriesExamples.lean` and `README.md` for Example 18
(`main.tex`, lines 826–844). Theorem 14(C) adds `[Nontrivial G]`.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Theorem 14(A): Asymmetric Generating Families -/

section Theorem14A

/-- Canonical left-translation homomorphism `G →* AsymSharedIsomSubgroup G (asymGenFamilies G)`. -/
def asymMulLeftHom (G : Type*) [Group G] :
    G →* AsymSharedIsomSubgroup G (asymGenFamilies G) where
  toFun c := ⟨Equiv.mulLeft c, mulLeft_mem_asymSharedIsomSubgroup G (asymGenFamilies G) c⟩
  map_one' := Subtype.ext (Equiv.ext one_mul)
  map_mul' c₁ c₂ := Subtype.ext (Equiv.ext fun x ↦ mul_assoc c₁ c₂ x)

@[simp] lemma asymMulLeftHom_apply {G : Type*} [Group G] (c x : G) :
    (asymMulLeftHom G c).1 x = c * x := by rfl

private lemma asym_step_eq {G : Type*} [Group G] [Group.FG G]
    (e : AsymSharedIsomSubgroup G (asymGenFamilies G)) {s : G} (hs1 : s ≠ 1) (x : G) :
    e.1 (x * s) = e.1 x * s := by
  obtain ⟨S₀, hS₀⟩ := symmGenFamilies_nonempty G
  obtain ⟨hS₀_cl, hS₀_fin⟩ := mem_asymGenFamilies_iff.mp
    (symmGenFamilies_subset_asymGenFamilies G hS₀)
  let S : Set G := insert s S₀
  have hS_cl : Submonoid.closure S = ⊤ :=
    top_unique (hS₀_cl ▸ Submonoid.closure_mono (Set.subset_insert s S₀))
  have hS : S ∈ asymGenFamilies G := mem_asymGenFamilies_iff.mpr ⟨hS_cl, hS₀_fin.insert s⟩
  have hd1 : asymWordDist S x (x * s) = 1 :=
    (asymWordDist_eq_one_iff hS_cl).mpr ⟨fun h ↦ hs1 (by simpa using h.symm), by simp [S]⟩
  have hde1 : asymWordDist S (e.1 x) (e.1 (x * s)) = 1 :=
    ((mem_asymSharedIsomSubgroup_iff.mp e.2) S hS x (x * s)).trans hd1
  obtain ⟨_, hsx_mem⟩ := (asymWordDist_eq_one_iff hS_cl).mp hde1
  let sx := (e.1 x)⁻¹ * e.1 (x * s)
  have hsx_mem' : sx ∈ S := hsx_mem
  by_contra hne_s
  have hne_s' : sx ≠ s := fun h ↦ hne_s (eq_mul_of_inv_mul_eq h)
  let S' : Set G := (S \ {sx}) ∪ {s, s⁻¹ * sx}
  have hS'_cl : Submonoid.closure S' = ⊤ := by
    rw [eq_top_iff, ← hS_cl, Submonoid.closure_le]
    intro u hu
    by_cases hux : u = sx
    · subst hux
      rw [← mul_inv_cancel_left s sx]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inr (Or.inl rfl)))
        (Submonoid.subset_closure (Or.inr (Or.inr rfl)))
    · exact Submonoid.subset_closure (Or.inl ⟨hu, hux⟩)
  have hS' : S' ∈ asymGenFamilies G :=
    mem_asymGenFamilies_iff.mpr ⟨hS'_cl,
      (hS₀_fin.insert s).sdiff.union ((Set.finite_singleton _).insert s)⟩
  have hs_in_S' : s ∈ S' := Or.inr (Or.inl rfl)
  have hd1' : asymWordDist S' x (x * s) = 1 :=
    (asymWordDist_eq_one_iff hS'_cl).mpr
      ⟨fun h ↦ hs1 (by simpa using h.symm), by simpa using hs_in_S'⟩
  have hsx_in_S' : sx ∈ S' :=
    ((asymWordDist_eq_one_iff hS'_cl).mp
      (((mem_asymSharedIsomSubgroup_iff.mp e.2) S' hS' x (x * s)).trans hd1')).2
  rcases hsx_in_S' with ⟨_, hnot⟩ | hxs | hsinv
  · exact hnot rfl
  · exact hne_s' hxs
  · exact hs1 (inv_eq_one.mp (mul_right_cancel ((one_mul sx).trans hsinv)).symm)

/-- **Theorem 14(A)** (`THE_bartholdi` A): For any finitely generated group `G`, the shared
asymmetric isometry group `AsymSharedIsomSubgroup G (asymGenFamilies G)` is canonically
isomorphic to `G` via left translation. -/
def asymSharedIsomMulEquiv (G : Type*) [Group G] [Group.FG G] :
    G ≃* AsymSharedIsomSubgroup G (asymGenFamilies G) where
  toFun := asymMulLeftHom G
  invFun e := e.1 1
  left_inv c := by simp
  right_inv e := Subtype.ext (Equiv.ext fun x ↦ by
    by_cases hx : x = 1
    · subst hx; simp
    · simpa using (asym_step_eq e hx 1).symm)
  map_mul' := (asymMulLeftHom G).map_mul'

@[simp] lemma asymSharedIsomMulEquiv_apply {G : Type*} [Group G] [Group.FG G] (c x : G) :
    (asymSharedIsomMulEquiv G c).1 x = c * x := by rfl

@[simp] lemma asymSharedIsomMulEquiv_symm_apply {G : Type*} [Group G] [Group.FG G]
    (e : AsymSharedIsomSubgroup G (asymGenFamilies G)) :
    (asymSharedIsomMulEquiv G).symm e = e.1 1 := by rfl

end Theorem14A

/-! ### Shared Symmetric Step Helper and Theorem 14(B) -/

section SymmSharedHelpers

/-- Canonical left-translation homomorphism `G →* SharedIsomSubgroup G (symmGenFamilies G)`. -/
def symmMulLeftHom (G : Type*) [Group G] :
    G →* SharedIsomSubgroup G (symmGenFamilies G) where
  toFun c := ⟨Equiv.mulLeft c, mulLeft_mem_sharedIsomSubgroup G (symmGenFamilies G) c⟩
  map_one' := Subtype.ext (Equiv.ext one_mul)
  map_mul' c₁ c₂ := Subtype.ext (Equiv.ext fun x ↦ mul_assoc c₁ c₂ x)

@[simp] lemma symmMulLeftHom_apply {G : Type*} [Group G] (c x : G) :
    (symmMulLeftHom G c).1 x = c * x := by rfl

private lemma sdiff_pair_inv_symm {G : Type*} [Group G] {S : Set G} (hS : S⁻¹ = S) (t : G) :
    (S \ {t, t⁻¹})⁻¹ = S \ {t, t⁻¹} := by
  ext u
  simp only [Set.mem_inv, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨huS, hne⟩ ↦ ⟨?_, ?_⟩, fun ⟨huS, hne⟩ ↦ ⟨?_, ?_⟩⟩
  · rwa [← Set.mem_inv, hS] at huS
  · rintro (rfl | rfl)
    · exact hne (Or.inr rfl)
    · exact hne (Or.inl (inv_inv t))
  · exact Set.mem_inv.mp (hS.symm ▸ huS)
  · rintro (h | h)
    · exact hne (Or.inr (by rw [← inv_inv u, h]))
    · exact hne (Or.inl (by rw [← inv_inv u, h, inv_inv]))

private lemma symm_step_mul_mem_pair {G : Type*} [Group G]
    (e : SharedIsomSubgroup G (symmGenFamilies G))
    {S : Set G} (hS : S ∈ symmGenFamilies G) {s : G} (hs : s ∈ S) (hs1 : s ≠ 1) (x : G)
    (hne : ∀ t ∈ S, t ≠ s → t ≠ s⁻¹ → t ^ 2 ≠ s ∨ t ^ 2 ≠ s⁻¹) :
    (e.1 x)⁻¹ * e.1 (x * s) = s ∨ (e.1 x)⁻¹ * e.1 (x * s) = s⁻¹ := by
  obtain ⟨hS_cl, hS_fin, hS_symm⟩ := mem_symmGenFamilies_iff.mp hS
  have hd1 : wordDist S x (x * s) = 1 :=
    (wordDist_eq_one_iff_of_symm hS_cl hS_symm).mpr
      ⟨fun h ↦ hs1 (by simpa using h.symm), by simpa using hs⟩
  have hde1 : wordDist S (e.1 x) (e.1 (x * s)) = 1 :=
    ((mem_sharedIsomSubgroup_iff.mp e.2) S hS x (x * s)).trans hd1
  obtain ⟨_, ht_mem⟩ := (wordDist_eq_one_iff_of_symm hS_cl hS_symm).mp hde1
  let t := (e.1 x)⁻¹ * e.1 (x * s)
  have ht_mem' : t ∈ S := ht_mem
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hts, htsi⟩
  have hbase : ∀ (T : Set G), T⁻¹ = T → T.Finite → (∀ u ∈ S, u ∈ Subgroup.closure T) →
      s ∈ T → t ∉ T → False := fun T hT_symm hT_fin hT_cl hsT htT ↦ by
    have hT_top : Subgroup.closure T = ⊤ := by
      rw [eq_top_iff, ← hS_cl, Subgroup.closure_le]; exact hT_cl
    have hT_mem : T ∈ symmGenFamilies G := mem_symmGenFamilies_iff.mpr ⟨hT_top, hT_fin, hT_symm⟩
    have hd1' : wordDist T x (x * s) = 1 :=
      (wordDist_eq_one_iff_of_symm hT_top hT_symm).mpr
        ⟨fun h ↦ hs1 (by simpa using h.symm), by simpa using hsT⟩
    have ht_in : t ∈ T :=
      ((wordDist_eq_one_iff_of_symm hT_top hT_symm).mp
        (((mem_sharedIsomSubgroup_iff.mp e.2) T hT_mem x (x * s)).trans hd1')).2
    exact htT ht_in
  have hdiff_symm := sdiff_pair_inv_symm hS_symm t
  rcases hne t ht_mem' hts htsi with hsq1 | hsq2
  · let B : Set G := {s, s⁻¹, s⁻¹ * t, t⁻¹ * s}
    have hB_symm : B⁻¹ = B := by
      ext u; simp only [B, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h | h | h) <;>
          (have hi := congrArg Inv.inv h; simp only [inv_inv, mul_inv_rev] at hi; simp [hi])
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    let T := (S \ {t, t⁻¹}) ∪ B
    have hT_symm : T⁻¹ = T := by
      ext u; simp only [T, Set.mem_inv, Set.mem_union]
      change u ∈ (S \ {t, t⁻¹})⁻¹ ∨ u ∈ B⁻¹ ↔ _
      rw [hdiff_symm, hB_symm]
    have hsT : s ∈ T := Or.inr (Or.inl rfl)
    have hsitT : s⁻¹ * t ∈ T := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    refine hbase T hT_symm (hS_fin.sdiff.union (by simp [B])) (fun u hu ↦ ?_) hsT ?_
    · by_cases hut : u = t
      · subst hut
        rw [← mul_inv_cancel_left s t]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure hsT) (Subgroup.subset_closure hsitT)
      · by_cases huti : u = t⁻¹
        · subst huti
          refine Subgroup.inv_mem _ ?_
          rw [← mul_inv_cancel_left s t]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure hsT) (Subgroup.subset_closure hsitT)
        · exact Subgroup.subset_closure (Or.inl ⟨hu, by simp [hut, huti]⟩)
    · rintro (⟨_, hnot'⟩ | h | hsi | hsit | htis)
      · exact hnot' (Or.inl rfl)
      · exact hts h
      · exact htsi hsi
      · exact hs1 (inv_eq_one.mp (mul_right_cancel ((one_mul t).trans hsit)).symm)
      · exact hsq1 (by rw [sq]; exact (eq_mul_of_inv_mul_eq htis.symm).symm)
  · let B : Set G := {s, s⁻¹, s * t, t⁻¹ * s⁻¹}
    have hB_symm : B⁻¹ = B := by
      ext u; simp only [B, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h | h | h) <;>
          (have hi := congrArg Inv.inv h; simp only [inv_inv, mul_inv_rev] at hi; simp [hi])
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    let T := (S \ {t, t⁻¹}) ∪ B
    have hT_symm : T⁻¹ = T := by
      ext u; simp only [T, Set.mem_inv, Set.mem_union]
      change u ∈ (S \ {t, t⁻¹})⁻¹ ∨ u ∈ B⁻¹ ↔ _
      rw [hdiff_symm, hB_symm]
    have hsT : s ∈ T := Or.inr (Or.inl rfl)
    have hsiT : s⁻¹ ∈ T := Or.inr (Or.inr (Or.inl rfl))
    have hstT : s * t ∈ T := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    refine hbase T hT_symm (hS_fin.sdiff.union (by simp [B])) (fun u hu ↦ ?_) hsT ?_
    · by_cases hut : u = t
      · subst hut
        rw [← inv_mul_cancel_left s t]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure hsiT) (Subgroup.subset_closure hstT)
      · by_cases huti : u = t⁻¹
        · subst huti
          refine Subgroup.inv_mem _ ?_
          rw [← inv_mul_cancel_left s t]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure hsiT) (Subgroup.subset_closure hstT)
        · exact Subgroup.subset_closure (Or.inl ⟨hu, by simp [hut, huti]⟩)
    · rintro (⟨_, hnot'⟩ | h | hsi | hst | htisi)
      · exact hnot' (Or.inl rfl)
      · exact hts h
      · exact htsi hsi
      · exact hs1 (mul_right_cancel ((one_mul t).trans hst)).symm
      · exact hsq2 (by rw [sq]; exact (eq_mul_of_inv_mul_eq htisi.symm).symm)

end SymmSharedHelpers

section Theorem14B

/-- Bartholdi generating set conditions (Theorem 14(B)): a finite symmetric generating set `S₀`
containing no triangles (`s₁ * s₂ ≠ s₃`), no squares multiplying to `1` for non-inverse pairs,
no pair conjugating one to the other or its inverse, and at least two non-inverse elements. -/
def IsBartholdiGenSet {G : Type*} [Group G] (S₀ : Set G) : Prop :=
  S₀ ∈ symmGenFamilies G ∧
    (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, ∀ s₃ ∈ S₀, s₁ * s₂ ≠ s₃) ∧
    (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₁ ^ 2 * s₂ ^ 2 ≠ 1) ∧
    (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₂⁻¹ * s₁ * s₂ ≠ s₁⁻¹) ∧
    (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₂⁻¹ * s₁ * s₂ ≠ s₁) ∧
    (∃ s₁ ∈ S₀, ∃ s₂ ∈ S₀, s₁ ≠ s₂ ∧ s₁ ≠ s₂⁻¹)

lemma isBartholdiGenSet_def {G : Type*} [Group G] (S₀ : Set G) :
    IsBartholdiGenSet S₀ = (S₀ ∈ symmGenFamilies G ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, ∀ s₃ ∈ S₀, s₁ * s₂ ≠ s₃) ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₁ ^ 2 * s₂ ^ 2 ≠ 1) ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₂⁻¹ * s₁ * s₂ ≠ s₁⁻¹) ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₂⁻¹ * s₁ * s₂ ≠ s₁) ∧
      (∃ s₁ ∈ S₀, ∃ s₂ ∈ S₀, s₁ ≠ s₂ ∧ s₁ ≠ s₂⁻¹)) := by rfl

@[simp, grind =] lemma isBartholdiGenSet_iff {G : Type*} [Group G] {S₀ : Set G} :
    IsBartholdiGenSet S₀ ↔ S₀ ∈ symmGenFamilies G ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, ∀ s₃ ∈ S₀, s₁ * s₂ ≠ s₃) ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₁ ^ 2 * s₂ ^ 2 ≠ 1) ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₂⁻¹ * s₁ * s₂ ≠ s₁⁻¹) ∧
      (∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, s₁ ≠ s₂ → s₁ ≠ s₂⁻¹ → s₂⁻¹ * s₁ * s₂ ≠ s₁) ∧
      (∃ s₁ ∈ S₀, ∃ s₂ ∈ S₀, s₁ ≠ s₂ ∧ s₁ ≠ s₂⁻¹) := by rfl

private lemma bartholdi_step_eq {G : Type*} [Group G] {S₀ : Set G} (hS₀ : IsBartholdiGenSet S₀)
    (e : SharedIsomSubgroup G (symmGenFamilies G)) {s : G} (hs : s ∈ S₀) (x : G) :
    e.1 (x * s) = e.1 x * s := by
  obtain ⟨hS₀_fam, h1, h2, h3, h4, ⟨a₁, ha₁, a₂, ha₂, ha_ne, ha_inv⟩⟩ :=
    isBartholdiGenSet_iff.mp hS₀
  obtain ⟨hS₀_cl, hS₀_fin, hS₀_symm⟩ := mem_symmGenFamilies_iff.mp hS₀_fam
  have one_notMem : (1 : G) ∉ S₀ := fun h ↦ h1 1 h 1 h 1 h (mul_one 1)
  have hstep : ∀ y : G, ∀ u ∈ S₀, (e.1 y)⁻¹ * e.1 (y * u) = u ∨
      (e.1 y)⁻¹ * e.1 (y * u) = u⁻¹ := fun y u hu ↦
    symm_step_mul_mem_pair e hS₀_fam hu (fun h ↦ one_notMem (h ▸ hu)) y
      (fun t ht _ _ ↦ Or.inl (by rw [sq]; exact h1 t ht t ht u hu))
  have hr_ex : ∃ r ∈ S₀, r ≠ s ∧ r ≠ s⁻¹ := by
    by_cases h_eq : s = a₁ ∨ s = a₁⁻¹
    · refine ⟨a₂, ha₂, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h_eq with rfl | rfl
        · exact ha_ne h.symm
        · exact ha_inv (by have := congrArg Inv.inv h; simpa using this.symm)
      · rcases h_eq with rfl | rfl
        · exact ha_inv (by have := congrArg Inv.inv h; simpa using this.symm)
        · exact ha_ne (by rw [inv_inv] at h; exact h.symm)
    · push Not at h_eq
      exact ⟨a₁, ha₁, h_eq.1.symm, fun h ↦ h_eq.2 (by rw [h, inv_inv])⟩
  obtain ⟨r, hr, hrs, hrsi⟩ := hr_ex
  let S'₀ : Set G := S₀ ∪ {s * r, (s * r)⁻¹}
  have hS'₀_cl : Subgroup.closure S'₀ = ⊤ :=
    top_unique (hS₀_cl ▸ Subgroup.closure_mono Set.subset_union_left)
  have hS'₀_symm : S'₀⁻¹ = S'₀ := by
    ext u
    simp only [S'₀, Set.mem_inv, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h | h)
    · rw [← Set.mem_inv, hS₀_symm] at h; exact Or.inl h
    · exact Or.inr (Or.inr (by rw [← inv_inv u, h]))
    · exact Or.inr (Or.inl (by rw [← inv_inv u, h, inv_inv]))
    · rw [← hS₀_symm] at h; exact Or.inl h
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inr (Or.inl (by rw [h, inv_inv]))
  have hS'₀ : S'₀ ∈ symmGenFamilies G :=
    mem_symmGenFamilies_iff.mpr ⟨hS'₀_cl, hS₀_fin.union (by simp), hS'₀_symm⟩
  have hsr1 : s * r ≠ 1 := fun h ↦ hrsi (eq_inv_of_mul_eq_one_right h)
  have hd1 : wordDist S'₀ x (x * (s * r)) = 1 :=
    (wordDist_eq_one_iff_of_symm hS'₀_cl hS'₀_symm).mpr
      ⟨fun h ↦ hsr1 (by simpa using h.symm), by simp [S'₀]⟩
  have hde1 : wordDist S'₀ (e.1 x) (e.1 (x * (s * r))) = 1 :=
    ((mem_sharedIsomSubgroup_iff.mp e.2) S'₀ hS'₀ x (x * (s * r))).trans hd1
  obtain ⟨_, hprod_mem⟩ := (wordDist_eq_one_iff_of_symm hS'₀_cl hS'₀_symm).mp hde1
  let sx := (e.1 x)⁻¹ * e.1 (x * s)
  let rxs := (e.1 (x * s))⁻¹ * e.1 ((x * s) * r)
  have hprod_eq : (e.1 x)⁻¹ * e.1 (x * (s * r)) = sx * rxs := by
    simp [sx, rxs, mul_assoc]
  have hsx_pair : sx = s ∨ sx = s⁻¹ := hstep x s hs
  have hrxs_pair : rxs = r ∨ rxs = r⁻¹ := hstep (x * s) r hr
  have hs_inv : s⁻¹ ∈ S₀ := by rw [← hS₀_symm]; simpa using hs
  have hr_inv : r⁻¹ ∈ S₀ := by rw [← hS₀_symm]; simpa using hr
  have hsx_in : sx ∈ S₀ := hsx_pair.elim (fun h ↦ h ▸ hs) (fun h ↦ h ▸ hs_inv)
  have hrxs_in : rxs ∈ S₀ := hrxs_pair.elim (fun h ↦ h ▸ hr) (fun h ↦ h ▸ hr_inv)
  have hprod_mem' : sx * rxs ∈ S'₀ := hprod_eq ▸ hprod_mem
  have hnot_S₀ : sx * rxs ∉ S₀ := fun hmem ↦ h1 sx hsx_in rxs hrxs_in (sx * rxs) hmem rfl
  rcases hprod_mem' with h_in | h_sr | h_sri
  · exact absurd h_in hnot_S₀
  · rcases hsx_pair with hsx_eq | hsx_eq
    · exact eq_mul_of_inv_mul_eq hsx_eq
    · rcases hrxs_pair with hrxs_eq | hrxs_eq
      · have hs2 : s⁻¹ = s := by
          have h' : sx * rxs = s * r := h_sr
          rw [hsx_eq, hrxs_eq] at h'; exact mul_right_cancel h'
        exact eq_mul_of_inv_mul_eq (hsx_eq.trans hs2)
      · exfalso
        refine h2 s hs r hr hrs.symm (fun h ↦ hrsi (by rw [h, inv_inv])) ?_
        have h' : sx * rxs = s * r := h_sr
        rw [hsx_eq, hrxs_eq] at h'
        rw [sq, sq]
        calc s * s * (r * r) = s * (s * r) * r := by simp [mul_assoc]
          _ = s * (s⁻¹ * r⁻¹) * r := by rw [← h']
          _ = 1 := by simp
  · have h_sri' : sx * rxs = r⁻¹ * s⁻¹ := by
      have := h_sri; rw [Set.mem_singleton_iff, mul_inv_rev] at this; exact this
    rcases hsx_pair with hsx_eq | hsx_eq
    · rcases hrxs_pair with hrxs_eq | hrxs_eq
      · exact eq_mul_of_inv_mul_eq hsx_eq
      · exfalso
        refine h3 s hs r⁻¹ hr_inv (fun h ↦ hrsi (by rw [h, inv_inv]))
          (by rw [inv_inv]; exact hrs.symm) ?_
        have h' : sx * rxs = r⁻¹ * s⁻¹ := h_sri'
        rw [hsx_eq, hrxs_eq] at h'
        calc (r⁻¹)⁻¹ * s * r⁻¹ = r * (s * r⁻¹) := by rw [inv_inv, mul_assoc]
          _ = r * (r⁻¹ * s⁻¹) := by rw [h']
          _ = s⁻¹ := by simp
    · rcases hrxs_pair with hrxs_eq | hrxs_eq
      · exfalso
        refine h3 r hr s hs hrs hrsi ?_
        have h' : sx * rxs = r⁻¹ * s⁻¹ := h_sri'
        rw [hsx_eq, hrxs_eq] at h'
        calc s⁻¹ * r * s = (r⁻¹ * s⁻¹) * s := by rw [h']
          _ = r⁻¹ := by simp
      · exfalso
        refine h4 r hr s hs hrs hrsi ?_
        have h' : sx * rxs = r⁻¹ * s⁻¹ := h_sri'
        rw [hsx_eq, hrxs_eq] at h'
        have h'' := congrArg Inv.inv h'
        simp only [mul_inv_rev, inv_inv] at h''
        calc s⁻¹ * r * s = s⁻¹ * (s * r) := by rw [mul_assoc, h'']
          _ = r := by simp

/-- **Theorem 14(B)** (`THE_bartholdi` B): If `G` admits a Bartholdi generating set `S₀`, then
`SharedIsomSubgroup G (symmGenFamilies G)` is canonically isomorphic to `G`. -/
def sharedSymmIsomMulEquivOfBartholdi {G : Type*} [Group G] {S₀ : Set G}
    (hS₀ : IsBartholdiGenSet S₀) :
    G ≃* SharedIsomSubgroup G (symmGenFamilies G) where
  toFun := symmMulLeftHom G
  invFun e := e.1 1
  left_inv c := by simp
  right_inv e := Subtype.ext (Equiv.ext fun x ↦ by
    have hcl : x ∈ Subgroup.closure S₀ :=
      (mem_symmGenFamilies_iff.mp (isBartholdiGenSet_iff.mp hS₀).1).1 ▸ Subgroup.mem_top x
    have hind : ∀ y ∈ Subgroup.closure S₀, ∀ z : G, e.1 (z * y) = e.1 z * y := fun y hy ↦ by
      induction hy using Subgroup.closure_induction with
      | mem u hu => exact fun z ↦ bartholdi_step_eq hS₀ e hu z
      | one => intro z; simp
      | mul a b _ _ iha ihb => intro z; rw [← mul_assoc, ihb, iha, mul_assoc]
      | inv a _ iha =>
        intro z
        have h := iha (z * a⁻¹)
        rw [mul_assoc, inv_mul_cancel, mul_one] at h
        exact eq_mul_inv_of_mul_eq h.symm
    simpa using (hind x hcl 1).symm)
  map_mul' := (symmMulLeftHom G).map_mul'

@[simp] lemma sharedSymmIsomMulEquivOfBartholdi_apply {G : Type*} [Group G] {S₀ : Set G}
    (hS₀ : IsBartholdiGenSet S₀) (c x : G) :
    (sharedSymmIsomMulEquivOfBartholdi hS₀ c).1 x = c * x := by rfl

@[simp] lemma sharedSymmIsomMulEquivOfBartholdi_symm_apply {G : Type*} [Group G] {S₀ : Set G}
    (hS₀ : IsBartholdiGenSet S₀) (e : SharedIsomSubgroup G (symmGenFamilies G)) :
    (sharedSymmIsomMulEquivOfBartholdi hS₀).symm e = e.1 1 := by rfl

end Theorem14B

/-! ### Theorem 14(C): Abelian Groups without 2-Torsion -/

section Theorem14C

private lemma zmod_two_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- Inversion action of `Multiplicative (ZMod 2)` on a commutative group `G`. -/
def invMulAut (G : Type*) [CommGroup G] : Multiplicative (ZMod 2) →* MulAut G where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else MulEquiv.inv G
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    rcases zmod_two_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod_two_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      simp only [ha, hb, add_zero, zero_add]
    · simp
    · simp
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]; ext x; simp

lemma invMulAut_apply_one (G : Type*) [CommGroup G] (x : G) :
    invMulAut G 1 x = x := by simp [invMulAut]

@[simp] lemma invMulAut_apply_ofAdd_one (G : Type*) [CommGroup G] (x : G) :
    invMulAut G (Multiplicative.ofAdd 1) x = x⁻¹ := by simp [invMulAut]

/-- Semidirect product `G ⋊ C₂` where `C₂` acts by inversion on the abelian group `G`. -/
abbrev InvAction (G : Type*) [CommGroup G] : Type _ :=
  SemidirectProduct G (Multiplicative (ZMod 2)) (invMulAut G)

/-- Canonical homomorphism `InvAction G →* SharedIsomSubgroup G (symmGenFamilies G)`. -/
def invActionHom (G : Type*) [CommGroup G] :
    InvAction G →* SharedIsomSubgroup G (symmGenFamilies G) where
  toFun p :=
    ⟨(invMulAut G p.right).toEquiv.trans (Equiv.mulLeft p.left),
     mem_sharedIsomSubgroup_iff.mpr fun S _ x y ↦ by
      simp only [Equiv.trans_apply, Equiv.coe_mulLeft, wordDist_mul_left]
      rcases zmod_two_zero_or_one (Multiplicative.toAdd p.right) with h0 | h1
      · have hp1 : p.right = 1 := Multiplicative.toAdd.injective h0
        simp [hp1]
      · have hp1 : p.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
        rw [hp1]
        change wordDist S (invMulAut G (Multiplicative.ofAdd 1) x)
          (invMulAut G (Multiplicative.ofAdd 1) y) = wordDist S x y
        rw [invMulAut_apply_ofAdd_one, invMulAut_apply_ofAdd_one, wordDist_def, wordDist_def,
          inv_inv, mul_comm x y⁻¹, ← wordLength_inv, mul_inv_rev, inv_inv]⟩
  map_one' := Subtype.ext (Equiv.ext fun x ↦ by simp)
  map_mul' p q := Subtype.ext (Equiv.ext fun x ↦ by
    change (p * q).left * invMulAut G (p * q).right x =
      p.left * invMulAut G p.right (q.left * invMulAut G q.right x)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul, mul_assoc]
    rfl)

@[simp] lemma invActionHom_apply {G : Type*} [CommGroup G] (p : InvAction G) (x : G) :
    (invActionHom G p).1 x = p.left * invMulAut G p.right x := by rfl

private lemma comm_no_two_torsion_step {G : Type*} [CommGroup G] [Group.FG G]
    (hno2 : ∀ x : G, x ^ 2 = 1 → x = 1) (e : SharedIsomSubgroup G (symmGenFamilies G))
    (y x : G) : e.1 (y * x) = e.1 y * x ∨ e.1 (y * x) = e.1 y * x⁻¹ := by
  by_cases hx1 : x = 1
  · subst hx1; exact Or.inl (by simp)
  · obtain ⟨S₀, hS₀⟩ := symmGenFamilies_nonempty G
    obtain ⟨hS₀_cl, hS₀_fin, hS₀_symm⟩ := mem_symmGenFamilies_iff.mp hS₀
    let S : Set G := insert x (insert x⁻¹ S₀)
    have hS_cl : Subgroup.closure S = ⊤ :=
      top_unique (hS₀_cl ▸ Subgroup.closure_mono (fun u hu ↦ Or.inr (Or.inr hu)))
    have hS_symm : S⁻¹ = S := by
      ext u; simp only [S, Set.mem_inv, Set.mem_insert_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h1 | h2 | h3
        · exact Or.inr (Or.inl (by have := congrArg Inv.inv h1; simpa using this))
        · exact Or.inl (by rw [← inv_inv u, h2, inv_inv])
        · rw [← Set.mem_inv, hS₀_symm] at h3; exact Or.inr (Or.inr h3)
      · rcases h with rfl | rfl | h3
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (inv_inv x)
        · rw [← hS₀_symm] at h3; exact Or.inr (Or.inr h3)
    have hS : S ∈ symmGenFamilies G :=
      mem_symmGenFamilies_iff.mpr ⟨hS_cl, (hS₀_fin.insert _).insert _, hS_symm⟩
    have hx_ne_inv : x ≠ x⁻¹ := fun h ↦
      hx1 (hno2 x (by rw [pow_two]; nth_rw 2 [h]; rw [mul_inv_cancel]))
    have hstep := symm_step_mul_mem_pair e hS (Or.inl rfl) hx1 y fun t _ _ _ ↦ by
      by_cases ht : t ^ 2 = x
      · exact Or.inr (ht ▸ hx_ne_inv)
      · exact Or.inl ht
    rcases hstep with h | h
    · exact Or.inl (eq_mul_of_inv_mul_eq h)
    · exact Or.inr (eq_mul_of_inv_mul_eq h)

private lemma comm_no_two_torsion_classify {G : Type*} [CommGroup G] [Group.FG G]
    (hno2 : ∀ x : G, x ^ 2 = 1 → x = 1) (f : SharedIsomSubgroup G (symmGenFamilies G))
    (hf1 : f.1 1 = 1) : (∀ x : G, f.1 x = x) ∨ (∀ x : G, f.1 x = x⁻¹) := by
  by_cases hall : ∀ x : G, f.1 x = x
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have hpair : ∀ y x : G, f.1 (y * x) = f.1 y * x ∨ f.1 (y * x) = f.1 y * x⁻¹ :=
      comm_no_two_torsion_step hno2 f
    have h1x : ∀ x : G, f.1 x = x ∨ f.1 x = x⁻¹ := fun x ↦ by
      simpa [hf1] using hpair 1 x
    have hx₀_inv : f.1 x₀ = x₀⁻¹ := (h1x x₀).resolve_left hx₀
    have hx₀_ne1 : x₀ ≠ 1 := fun h ↦ hx₀ (by rw [h, hf1])
    have hx₀_ne_inv : x₀ ≠ x₀⁻¹ :=
      fun h ↦ hx₀_ne1 (hno2 x₀ (by rw [pow_two]; nth_rw 2 [h]; rw [mul_inv_cancel]))
    refine Or.inr fun z ↦ ?_
    by_cases hz1 : z = 1
    · subst hz1; simp [hf1]
    have hz_ne_inv : z ≠ z⁻¹ :=
      fun h ↦ hz1 (hno2 z (by rw [pow_two]; nth_rw 2 [h]; rw [mul_inv_cancel]))
    by_cases hzi : z = x₀⁻¹
    · subst hzi
      rcases h1x x₀⁻¹ with hz | hz
      · exact absurd (f.1.injective (hz.trans hx₀_inv.symm)) hx₀_ne_inv.symm
      · exact hz
    by_cases hz_sq : z = x₀ ^ 2
    · subst hz_sq
      rcases hpair x₀ x₀ with h | h
      · exfalso
        have h' : f.1 (x₀ * x₀) = f.1 1 := by rw [h, hx₀_inv, inv_mul_cancel, hf1]
        exact hx₀_ne1 (hno2 x₀ (by rw [pow_two]; exact f.1.injective h'))
      · rw [hx₀_inv, ← mul_inv_rev, ← pow_two] at h; exact h
    by_cases hx_sq : x₀ = z ^ 2
    · by_contra hfz
      have hfz_eq : f.1 z = z := (h1x z).resolve_right hfz
      rcases hpair z z with h | h
      · rw [hfz_eq, ← pow_two, ← hx_sq, hx₀_inv, hx_sq] at h
        have h4 : (z ^ 2) ^ 2 = 1 := by
          rw [pow_two]; nth_rw 2 [← h]; rw [mul_inv_cancel]
        exact hx₀_ne1 (hx_sq ▸ hno2 _ h4)
      · rw [hfz_eq, mul_inv_cancel, ← pow_two, ← hx_sq, ← hf1] at h
        exact hx₀_ne1 (f.1.injective h)
    by_contra hfz
    have hfz_eq : f.1 z = z := (h1x z).resolve_right hfz
    have hmul_eq : f.1 (x₀ * z) = x₀⁻¹ * z := by
      have hA := hpair x₀ z
      have hB := hpair z x₀
      rw [hx₀_inv] at hA
      rw [mul_comm z x₀, hfz_eq] at hB
      rcases hA with h | h
      · exact h
      · exfalso; rcases hB with hb | hb
        · have hxz : (x₀ * z) ^ 2 = 1 := by
            have heq : x₀ * z = x₀⁻¹ * z⁻¹ := by rw [mul_comm x₀ z, ← hb, h]
            rw [pow_two]; nth_rw 2 [heq]; simp [mul_assoc]
          exact hzi (eq_inv_of_mul_eq_one_right (hno2 (x₀ * z) hxz))
        · exact hz_ne_inv ((by
            have := congrArg (fun u ↦ x₀ * u) (h.symm.trans hb)
            simpa [mul_comm z x₀] using this : z⁻¹ = z).symm)
    obtain ⟨S₀, hS₀⟩ := symmGenFamilies_nonempty G
    obtain ⟨hS₀_cl, hS₀_fin, hS₀_symm⟩ := mem_symmGenFamilies_iff.mp hS₀
    let w := x₀⁻¹ * z
    let P : Set G := {x₀, x₀⁻¹, z, z⁻¹, x₀ * z, (x₀ * z)⁻¹}
    let S₁ : Set G := P ∪ S₀
    let S' : Set G := S₁ \ {w, w⁻¹}
    have hP_symm : P⁻¹ = P := by
      ext u; simp only [P, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h | h | h | h | h) <;>
          (have hi := congrArg Inv.inv h; simp only [inv_inv] at hi; simp [hi])
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hS₁_symm : S₁⁻¹ = S₁ := by
      ext u; simp only [S₁, Set.mem_inv, Set.mem_union]
      change u ∈ P⁻¹ ∨ u ∈ S₀⁻¹ ↔ _
      rw [hP_symm, hS₀_symm]
    have hdiff_symm := sdiff_pair_inv_symm hS₁_symm w
    have hx₀_S' : x₀ ∈ S' := ⟨Or.inl (Or.inl rfl), by
      rintro (h | h)
      · exact hz_sq (by dsimp only [w] at h; rw [sq]; exact eq_mul_of_inv_mul_eq h.symm)
      · dsimp only [w] at h; rw [mul_inv_rev, inv_inv] at h
        exact hz1 (by simpa [mul_comm z⁻¹ x₀] using h.symm)⟩
    have hz_S' : z ∈ S' := ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), by
      rintro (h | h)
      · exact hx₀_ne1 (inv_eq_one.mp (by dsimp only [w] at h; simpa using h.symm))
      · dsimp only [w] at h; rw [mul_inv_rev, inv_inv, mul_comm z⁻¹ x₀] at h
        exact hx_sq (by rw [sq]; exact eq_mul_of_mul_inv_eq h.symm)⟩
    have hxz_S' : x₀ * z ∈ S' := ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by
      rintro (h | h)
      · exact hx₀_ne_inv (mul_right_cancel h)
      · dsimp only [w] at h; rw [mul_inv_rev, inv_inv, mul_comm z⁻¹ x₀] at h
        exact hz_ne_inv (mul_left_cancel h)⟩
    have hS'_cl : Subgroup.closure S' = ⊤ := by
      rw [eq_top_iff, ← hS₀_cl, Subgroup.closure_le]
      intro u hu
      by_cases huw : u = w
      · subst huw; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hx₀_S'))
          (Subgroup.subset_closure hz_S')
      · by_cases huwi : u = w⁻¹
        · rw [huwi]
          exact Subgroup.inv_mem _ (Subgroup.mul_mem _
            (Subgroup.inv_mem _ (Subgroup.subset_closure hx₀_S')) (Subgroup.subset_closure hz_S'))
        · exact Subgroup.subset_closure ⟨Or.inr hu, by simp [huw, huwi]⟩
    have hS' : S' ∈ symmGenFamilies G :=
      mem_symmGenFamilies_iff.mpr ⟨hS'_cl, ((by simp [P] : P.Finite).union hS₀_fin).sdiff,
        hdiff_symm⟩
    have hxz1 : x₀ * z ≠ 1 := fun h ↦ hzi (eq_inv_of_mul_eq_one_right h)
    have hd1 : wordDist S' 1 (x₀ * z) = 1 :=
      (wordDist_eq_one_iff_of_symm hS'_cl hdiff_symm).mpr
        ⟨hxz1.symm, by rw [inv_one, one_mul]; exact hxz_S'⟩
    have hde1 : wordDist S' 1 w = 1 := by
      have := ((mem_sharedIsomSubgroup_iff.mp f.2) S' hS' 1 (x₀ * z)).trans hd1
      rwa [hf1, hmul_eq] at this
    have hw_in : w ∈ S' := by
      have h' := ((wordDist_eq_one_iff_of_symm hS'_cl hdiff_symm).mp hde1).2
      rwa [inv_one, one_mul] at h'
    exact hw_in.2 (Or.inl rfl)

/-- **Theorem 14(C)** (`THE_bartholdi` C): For a finitely generated nontrivial abelian group `G`
without 2-torsion, `SharedIsomSubgroup G (symmGenFamilies G)` is canonically isomorphic to
`InvAction G = G ⋊ C₂`. -/
noncomputable def sharedSymmIsomMulEquivOfCommNoTwoTorsion {G : Type*} [CommGroup G] [Group.FG G]
    [Nontrivial G] (hno2 : ∀ x : G, x ^ 2 = 1 → x = 1) :
    InvAction G ≃* SharedIsomSubgroup G (symmGenFamilies G) := by
  classical
  refine
    { toFun := invActionHom G
      invFun := fun e ↦ ⟨e.1 1, if ∀ x : G, e.1 x = e.1 1 * x then 1 else Multiplicative.ofAdd 1⟩
      left_inv := fun p ↦ ?_
      right_inv := fun e ↦ ?_
      map_mul' := (invActionHom G).map_mul' }
  · ext
    · simp
    · simp only [invActionHom_apply]
      rcases zmod_two_zero_or_one (Multiplicative.toAdd p.right) with h0 | h1
      · have hp1 : p.right = 1 := Multiplicative.toAdd.injective h0
        simp [hp1]
      · have hp1 : p.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
        rw [hp1]
        have hnot : ¬ ∀ x : G, x⁻¹ = x := by
          obtain ⟨x, hx⟩ := exists_ne (1 : G)
          intro hall
          exact hx (hno2 x (by rw [pow_two]; nth_rw 1 [← hall x]; rw [inv_mul_cancel]))
        simp [hnot]
  · let c := e.1 1
    let f : SharedIsomSubgroup G (symmGenFamilies G) := (invActionHom G ⟨c, 1⟩)⁻¹ * e
    have hcinv : ∀ y : G, ((invActionHom G ⟨c, 1⟩).1)⁻¹ y = c⁻¹ * y := fun y ↦ by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      change y = c * invMulAut G 1 (c⁻¹ * y)
      simp
    have hf1 : f.1 1 = 1 := by
      change ((invActionHom G ⟨c, 1⟩).1)⁻¹ (e.1 1) = 1
      rw [hcinv]; simp [c]
    rcases comm_no_two_torsion_classify hno2 f hf1 with hid | hinv
    · have hall : ∀ x : G, e.1 x = e.1 1 * x := fun x ↦ by
        have hx := hid x
        change ((invActionHom G ⟨c, 1⟩).1)⁻¹ (e.1 x) = x at hx
        rw [hcinv] at hx
        exact eq_mul_of_inv_mul_eq hx
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
      ext x; simp [hall x]
    · have hex : ¬ ∀ x : G, e.1 x = e.1 1 * x := by
        obtain ⟨x, hx⟩ := exists_ne (1 : G)
        intro hall
        have h1 := hall x
        have h2 := hinv x
        change ((invActionHom G ⟨c, 1⟩).1)⁻¹ (e.1 x) = x⁻¹ at h2
        rw [hcinv] at h2
        have h2' := eq_mul_of_inv_mul_eq h2
        have heq : x = x⁻¹ := mul_left_cancel (h1.symm.trans h2')
        exact hx (hno2 x (by rw [pow_two]; nth_rw 2 [heq]; rw [mul_inv_cancel]))
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
      ext x
      have hx := hinv x
      change ((invActionHom G ⟨c, 1⟩).1)⁻¹ (e.1 x) = x⁻¹ at hx
      rw [hcinv] at hx
      simpa [invActionHom_apply] using (eq_mul_of_inv_mul_eq hx).symm

@[simp] lemma sharedSymmIsomMulEquivOfCommNoTwoTorsion_apply {G : Type*} [CommGroup G]
    [Group.FG G] [Nontrivial G] (hno2 : ∀ x : G, x ^ 2 = 1 → x = 1) (p : InvAction G) (x : G) :
    (sharedSymmIsomMulEquivOfCommNoTwoTorsion hno2 p).1 x = p.left * invMulAut G p.right x := by rfl

end Theorem14C

/-! ### Theorem 14(D): Minimal Order-2 Generating Sets -/

section Theorem14D

/-- A finite symmetric generating set `S₀` is minimal if removing any element yields a proper
subgroup. -/
def IsMinimalGenSet {G : Type*} [Group G] (S₀ : Set G) : Prop :=
  S₀ ∈ symmGenFamilies G ∧ ∀ s ∈ S₀, Subgroup.closure (S₀ \ {s}) ≠ ⊤

lemma isMinimalGenSet_def {G : Type*} [Group G] (S₀ : Set G) :
    IsMinimalGenSet S₀ = (S₀ ∈ symmGenFamilies G ∧ ∀ s ∈ S₀, Subgroup.closure (S₀ \ {s}) ≠ ⊤) :=
  by rfl

@[simp, grind =] lemma isMinimalGenSet_iff {G : Type*} [Group G] {S₀ : Set G} :
    IsMinimalGenSet S₀ ↔ S₀ ∈ symmGenFamilies G ∧ ∀ s ∈ S₀, Subgroup.closure (S₀ \ {s}) ≠ ⊤ :=
  by rfl

/-- **Theorem 14(D)** (`THE_bartholdi` D): If `G` admits a minimal symmetric generating set `S₀`
whose elements all have order 2, then `SharedIsomSubgroup G (symmGenFamilies G)` is canonically
isomorphic to `G`. -/
def sharedSymmIsomMulEquivOfOrderTwoGen {G : Type*} [Group G] {S₀ : Set G}
    (hmin : IsMinimalGenSet S₀) (hord : ∀ s ∈ S₀, s ^ 2 = 1) :
    G ≃* SharedIsomSubgroup G (symmGenFamilies G) where
  toFun := symmMulLeftHom G
  invFun e := e.1 1
  left_inv c := by simp
  right_inv e := by
    obtain ⟨hS₀_fam, hS₀_min⟩ := isMinimalGenSet_iff.mp hmin
    obtain ⟨hS₀_cl, _, _⟩ := mem_symmGenFamilies_iff.mp hS₀_fam
    have hone : (1 : G) ∉ S₀ := fun h ↦ by
      refine hS₀_min 1 h ?_
      rw [eq_top_iff, ← hS₀_cl, Subgroup.closure_le]
      intro u hu
      by_cases hu1 : u = 1
      · subst hu1; exact Subgroup.one_mem _
      · exact Subgroup.subset_closure ⟨hu, hu1⟩
    have hstep : ∀ s ∈ S₀, ∀ z : G, e.1 (z * s) = e.1 z * s := fun s hs z ↦ by
      have hs1 : s ≠ 1 := fun h ↦ hone (h ▸ hs)
      have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (pow_two s ▸ hord s hs)
      have hpair := symm_step_mul_mem_pair e hS₀_fam hs hs1 z
        (fun t ht _ _ ↦ Or.inl (by rw [hord t ht]; exact hs1.symm))
      rw [hsinv, or_self] at hpair
      exact eq_mul_of_inv_mul_eq hpair
    refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    have hcl : x ∈ Subgroup.closure S₀ := hS₀_cl ▸ Subgroup.mem_top x
    have hind : ∀ y ∈ Subgroup.closure S₀, ∀ z : G, e.1 (z * y) = e.1 z * y := fun y hy ↦ by
      induction hy using Subgroup.closure_induction with
      | mem u hu => exact hstep u hu
      | one => intro z; simp
      | mul a b _ _ iha ihb => intro z; rw [← mul_assoc, ihb, iha, mul_assoc]
      | inv a _ iha =>
        intro z
        have h := iha (z * a⁻¹)
        rw [mul_assoc, inv_mul_cancel, mul_one] at h
        exact eq_mul_inv_of_mul_eq h.symm
    simpa using (hind x hcl 1).symm
  map_mul' := (symmMulLeftHom G).map_mul'

@[simp] lemma sharedSymmIsomMulEquivOfOrderTwoGen_apply {G : Type*} [Group G] {S₀ : Set G}
    (hmin : IsMinimalGenSet S₀) (hord : ∀ s ∈ S₀, s ^ 2 = 1) (c x : G) :
    (sharedSymmIsomMulEquivOfOrderTwoGen hmin hord c).1 x = c * x := by rfl

@[simp] lemma sharedSymmIsomMulEquivOfOrderTwoGen_symm_apply {G : Type*} [Group G] {S₀ : Set G}
    (hmin : IsMinimalGenSet S₀) (hord : ∀ s ∈ S₀, s ^ 2 = 1)
    (e : SharedIsomSubgroup G (symmGenFamilies G)) :
    (sharedSymmIsomMulEquivOfOrderTwoGen hmin hord).symm e = e.1 1 := by rfl

end Theorem14D

/-! ### Lemma 19: Fine Isometry Transfer -/

section Lemma19

/-- **Lemma 19** (Lemma 19): A bijection `η : G ≃ H` inducing bidirectional `wordDist`
isometries across generating families `𝔖_G` and `𝔖_H` induces a group isomorphism
`SharedIsomSubgroup G 𝔖_G ≃* SharedIsomSubgroup H 𝔖_H`. -/
def sharedIsomSubgroup_mulEquiv_of_isometry_family {G H : Type*} [Group G] [Group H]
    {𝔖_G : GeneratingFamily G} {𝔖_H : GeneratingFamily H} (η : G ≃ H)
    (hfwd : ∀ S_G ∈ 𝔖_G, ∃ S_H ∈ 𝔖_H,
      ∀ x y : G, wordDist S_H (η x) (η y) = wordDist S_G x y)
    (hbwd : ∀ S_H ∈ 𝔖_H, ∃ S_G ∈ 𝔖_G,
      ∀ x y : H, wordDist S_G (η.symm x) (η.symm y) = wordDist S_H x y) :
    SharedIsomSubgroup G 𝔖_G ≃* SharedIsomSubgroup H 𝔖_H where
  toFun φ :=
    ⟨η.symm.trans (φ.1.trans η), mem_sharedIsomSubgroup_iff.mpr fun S_H hSH x y ↦ by
      obtain ⟨S_G, hSG, hisom⟩ := hbwd S_H hSH
      simp only [Equiv.trans_apply]
      calc wordDist S_H (η (φ.1 (η.symm x))) (η (φ.1 (η.symm y)))
          = wordDist S_G (η.symm (η (φ.1 (η.symm x)))) (η.symm (η (φ.1 (η.symm y)))) :=
            (hisom _ _).symm
        _ = wordDist S_G (φ.1 (η.symm x)) (φ.1 (η.symm y)) := by simp
        _ = wordDist S_G (η.symm x) (η.symm y) := (mem_sharedIsomSubgroup_iff.mp φ.2) S_G hSG _ _
        _ = wordDist S_H x y := hisom x y⟩
  invFun ψ :=
    ⟨η.trans (ψ.1.trans η.symm), mem_sharedIsomSubgroup_iff.mpr fun S_G hSG x y ↦ by
      obtain ⟨S_H, hSH, hisom⟩ := hfwd S_G hSG
      simp only [Equiv.trans_apply]
      calc wordDist S_G (η.symm (ψ.1 (η x))) (η.symm (ψ.1 (η y)))
          = wordDist S_H (η (η.symm (ψ.1 (η x)))) (η (η.symm (ψ.1 (η y)))) := (hisom _ _).symm
        _ = wordDist S_H (ψ.1 (η x)) (ψ.1 (η y)) := by simp
        _ = wordDist S_H (η x) (η y) := (mem_sharedIsomSubgroup_iff.mp ψ.2) S_H hSH _ _
        _ = wordDist S_G x y := hisom x y⟩
  left_inv φ := Subtype.ext (Equiv.ext fun x ↦ by simp)
  right_inv ψ := Subtype.ext (Equiv.ext fun y ↦ by simp)
  map_mul' φ₁ φ₂ := Subtype.ext (Equiv.ext fun y ↦ by simp)

/-- Asymmetric counterpart of Lemma 19 for `AsymSharedIsomSubgroup`. -/
def asymSharedIsomSubgroup_mulEquiv_of_isometry_family {G H : Type*} [Group G] [Group H]
    {𝔖_G : GeneratingFamily G} {𝔖_H : GeneratingFamily H} (η : G ≃ H)
    (hfwd : ∀ S_G ∈ 𝔖_G, ∃ S_H ∈ 𝔖_H,
      ∀ x y : G, asymWordDist S_H (η x) (η y) = asymWordDist S_G x y)
    (hbwd : ∀ S_H ∈ 𝔖_H, ∃ S_G ∈ 𝔖_G,
      ∀ x y : H, asymWordDist S_G (η.symm x) (η.symm y) = asymWordDist S_H x y) :
    AsymSharedIsomSubgroup G 𝔖_G ≃* AsymSharedIsomSubgroup H 𝔖_H where
  toFun φ :=
    ⟨η.symm.trans (φ.1.trans η), mem_asymSharedIsomSubgroup_iff.mpr fun S_H hSH x y ↦ by
      obtain ⟨S_G, hSG, hisom⟩ := hbwd S_H hSH
      simp only [Equiv.trans_apply]
      calc asymWordDist S_H (η (φ.1 (η.symm x))) (η (φ.1 (η.symm y)))
          = asymWordDist S_G (η.symm (η (φ.1 (η.symm x)))) (η.symm (η (φ.1 (η.symm y)))) :=
            (hisom _ _).symm
        _ = asymWordDist S_G (φ.1 (η.symm x)) (φ.1 (η.symm y)) := by simp
        _ = asymWordDist S_G (η.symm x) (η.symm y) :=
            (mem_asymSharedIsomSubgroup_iff.mp φ.2) S_G hSG _ _
        _ = asymWordDist S_H x y := hisom x y⟩
  invFun ψ :=
    ⟨η.trans (ψ.1.trans η.symm), mem_asymSharedIsomSubgroup_iff.mpr fun S_G hSG x y ↦ by
      obtain ⟨S_H, hSH, hisom⟩ := hfwd S_G hSG
      simp only [Equiv.trans_apply]
      calc asymWordDist S_G (η.symm (ψ.1 (η x))) (η.symm (ψ.1 (η y)))
          = asymWordDist S_H (η (η.symm (ψ.1 (η x)))) (η (η.symm (ψ.1 (η y)))) :=
            (hisom _ _).symm
        _ = asymWordDist S_H (ψ.1 (η x)) (ψ.1 (η y)) := by simp
        _ = asymWordDist S_H (η x) (η y) :=
            (mem_asymSharedIsomSubgroup_iff.mp ψ.2) S_H hSH _ _
        _ = asymWordDist S_G x y := hisom x y⟩
  left_inv φ := Subtype.ext (Equiv.ext fun x ↦ by simp)
  right_inv ψ := Subtype.ext (Equiv.ext fun y ↦ by simp)
  map_mul' φ₁ φ₂ := Subtype.ext (Equiv.ext fun y ↦ by simp)

/-- Lemma 19, Corollary (A): Groups admitting a bidirectional asymmetric isometry family
bijection are isomorphic. -/
def mulEquiv_of_asym_isometry_family {G H : Type*} [Group G] [Group H]
    [Group.FG G] [Group.FG H] (η : G ≃ H)
    (hfwd : ∀ S_G ∈ asymGenFamilies G, ∃ S_H ∈ asymGenFamilies H,
      ∀ x y : G, asymWordDist S_H (η x) (η y) = asymWordDist S_G x y)
    (hbwd : ∀ S_H ∈ asymGenFamilies H, ∃ S_G ∈ asymGenFamilies G,
      ∀ x y : H, asymWordDist S_G (η.symm x) (η.symm y) = asymWordDist S_H x y) :
    G ≃* H :=
  (asymSharedIsomMulEquiv G).trans
    ((asymSharedIsomSubgroup_mulEquiv_of_isometry_family η hfwd hbwd).trans
      (asymSharedIsomMulEquiv H).symm)

/-- Lemma 19, Corollary (B): Bartholdi groups admitting a bidirectional symmetric isometry family
bijection are isomorphic. -/
def mulEquiv_of_bartholdi_isometry_family {G H : Type*} [Group G] [Group H]
    {S_G : Set G} {S_H : Set H} (hSG : IsBartholdiGenSet S_G) (hSH : IsBartholdiGenSet S_H)
    (η : G ≃ H)
    (hfwd : ∀ S ∈ symmGenFamilies G, ∃ S' ∈ symmGenFamilies H,
      ∀ x y : G, wordDist S' (η x) (η y) = wordDist S x y)
    (hbwd : ∀ S' ∈ symmGenFamilies H, ∃ S ∈ symmGenFamilies G,
      ∀ x y : H, wordDist S (η.symm x) (η.symm y) = wordDist S' x y) :
    G ≃* H :=
  (sharedSymmIsomMulEquivOfBartholdi hSG).trans
    ((sharedIsomSubgroup_mulEquiv_of_isometry_family η hfwd hbwd).trans
      (sharedSymmIsomMulEquivOfBartholdi hSH).symm)

/-- Lemma 19, Corollary (D): Groups with minimal order-2 generating sets admitting a
bidirectional symmetric isometry family bijection are isomorphic. -/
def mulEquiv_of_orderTwoGen_isometry_family {G H : Type*} [Group G] [Group H]
    {S_G : Set G} {S_H : Set H}
    (hminG : IsMinimalGenSet S_G) (hordG : ∀ s ∈ S_G, s ^ 2 = 1)
    (hminH : IsMinimalGenSet S_H) (hordH : ∀ s ∈ S_H, s ^ 2 = 1)
    (η : G ≃ H)
    (hfwd : ∀ S ∈ symmGenFamilies G, ∃ S' ∈ symmGenFamilies H,
      ∀ x y : G, wordDist S' (η x) (η y) = wordDist S x y)
    (hbwd : ∀ S' ∈ symmGenFamilies H, ∃ S ∈ symmGenFamilies G,
      ∀ x y : H, wordDist S (η.symm x) (η.symm y) = wordDist S' x y) :
    G ≃* H :=
  (sharedSymmIsomMulEquivOfOrderTwoGen hminG hordG).trans
    ((sharedIsomSubgroup_mulEquiv_of_isometry_family η hfwd hbwd).trans
      (sharedSymmIsomMulEquivOfOrderTwoGen hminH hordH).symm)

private lemma right_eq_one_iff_of_commNoTwoTorsion {G : Type*} [CommGroup G]
    (hno2 : ∀ x : G, x ^ 2 = 1 → x = 1) (p : InvAction G) :
    p.right = 1 ↔ p ^ 2 ≠ 1 ∨ p = 1 := by
  rcases zmod_two_zero_or_one (Multiplicative.toAdd p.right) with h0 | h1
  · have hr1 : p.right = 1 := Multiplicative.toAdd.injective h0
    refine ⟨fun _ ↦ ?_, fun _ ↦ hr1⟩
    by_cases hp1 : p.left = 1
    · exact Or.inr (SemidirectProduct.ext hp1 hr1)
    · refine Or.inl fun hsq ↦ hp1 (hno2 p.left ?_)
      have h := congrArg SemidirectProduct.left hsq
      simpa [pow_two, hr1] using h
  · have hr1 : p.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exfalso
      have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (hr1.symm.trans h)
      exact absurd h0 (by decide)
    · exfalso
      rcases h with hsq | hp1
      · apply hsq
        ext
        · simp [pow_two, hr1]
        · apply Multiplicative.toAdd.injective
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [pow_two, hr1, h11]
      · have h0 : (1 : ZMod 2) = 0 :=
          Multiplicative.ofAdd.injective (hr1.symm.trans (congrArg (·.right) hp1))
        exact absurd h0 (by decide)

/-- Extracting an isomorphism `G ≃* H` from `InvAction G ≃* InvAction H` when `G` and `H` are
commutative groups without 2-torsion. -/
def mulEquivOfInvActionMulEquiv {G H : Type*} [CommGroup G] [CommGroup H]
    (hno2G : ∀ x : G, x ^ 2 = 1 → x = 1) (hno2H : ∀ y : H, y ^ 2 = 1 → y = 1)
    (e : InvAction G ≃* InvAction H) : G ≃* H where
  toFun g := (e (SemidirectProduct.inl g)).left
  invFun h := (e.symm (SemidirectProduct.inl h)).left
  left_inv g := by
    dsimp only
    have hr : (e (SemidirectProduct.inl g)).right = 1 := by
      rw [right_eq_one_iff_of_commNoTwoTorsion hno2H]
      have hg := (right_eq_one_iff_of_commNoTwoTorsion hno2G (SemidirectProduct.inl g)).mp rfl
      rcases hg with hsq | h1
      · exact Or.inl fun h ↦ hsq (e.injective (by simpa using h))
      · exact Or.inr (by simp [SemidirectProduct.inl_inj.mp h1])
    have heq : SemidirectProduct.inl (e (SemidirectProduct.inl g)).left =
        e (SemidirectProduct.inl g) := by
      ext <;> simp [hr]
    rw [heq]; simp
  right_inv h := by
    dsimp only
    have hr : (e.symm (SemidirectProduct.inl h)).right = 1 := by
      rw [right_eq_one_iff_of_commNoTwoTorsion hno2G]
      have hh := (right_eq_one_iff_of_commNoTwoTorsion hno2H (SemidirectProduct.inl h)).mp rfl
      rcases hh with hsq | h1
      · exact Or.inl fun h' ↦ hsq (e.symm.injective (by simpa using h'))
      · exact Or.inr (by simp [SemidirectProduct.inl_inj.mp h1])
    have heq : SemidirectProduct.inl (e.symm (SemidirectProduct.inl h)).left =
        e.symm (SemidirectProduct.inl h) := by
      ext <;> simp [hr]
    rw [heq]; simp
  map_mul' g₁ g₂ := by
    have hr : (e (SemidirectProduct.inl g₁)).right = 1 := by
      rw [right_eq_one_iff_of_commNoTwoTorsion hno2H]
      have hg := (right_eq_one_iff_of_commNoTwoTorsion hno2G (SemidirectProduct.inl g₁)).mp rfl
      rcases hg with hsq | h1
      · exact Or.inl fun h ↦ hsq (e.injective (by simpa using h))
      · exact Or.inr (by simp [SemidirectProduct.inl_inj.mp h1])
    simp [map_mul, SemidirectProduct.mul_left, hr]

/-- Lemma 19, Corollary (C): Finitely generated abelian groups without 2-torsion
admitting a bidirectional symmetric isometry family bijection are isomorphic. -/
noncomputable def mulEquiv_of_commNoTwoTorsion_isometry_family {G H : Type*} [CommGroup G]
    [CommGroup H] [Group.FG G] [Group.FG H]
    (hno2G : ∀ x : G, x ^ 2 = 1 → x = 1) (hno2H : ∀ y : H, y ^ 2 = 1 → y = 1)
    (η : G ≃ H)
    (hfwd : ∀ S ∈ symmGenFamilies G, ∃ S' ∈ symmGenFamilies H,
      ∀ x y : G, wordDist S' (η x) (η y) = wordDist S x y)
    (hbwd : ∀ S' ∈ symmGenFamilies H, ∃ S ∈ symmGenFamilies G,
      ∀ x y : H, wordDist S (η.symm x) (η.symm y) = wordDist S' x y) :
    G ≃* H := by
  classical
  by_cases hG : Nontrivial G
  · have : Nontrivial H := η.injective.nontrivial
    exact mulEquivOfInvActionMulEquiv hno2G hno2H
      ((sharedSymmIsomMulEquivOfCommNoTwoTorsion hno2G).trans
        ((sharedIsomSubgroup_mulEquiv_of_isometry_family η hfwd hbwd).trans
          (sharedSymmIsomMulEquivOfCommNoTwoTorsion hno2H).symm))
  · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hG
    have : Subsingleton H := η.symm.injective.subsingleton
    exact
      { toFun := η
        invFun := η.symm
        left_inv := η.left_inv
        right_inv := η.right_inv
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }

end Lemma19

end Papers.arxiv_1005_5569

end
