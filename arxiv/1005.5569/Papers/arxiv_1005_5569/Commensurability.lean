module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import Papers.arxiv_1005_5569.CoarseGeometry

import Mathlib.GroupTheory.IndexNormal

/-!
# Commensurability and Commensurability up to Finite Kernels

This module formalizes Section 1.2 of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of
Groups"* (`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms, establishing abstract
commensurability, zig-zag commensurability up to finite kernels, equivalence of the two notions
for residually finite groups, and the bridge between quasi-isometric group homomorphisms,
commensurability up to finite kernels, and word-metric quasi-isometry of finitely generated
groups.

## Main declarations

- `Papers.«arxiv-1005.5569».AreCommensurable`,
  `Papers.«arxiv-1005.5569».IsFiniteKernelFiniteIndexHom`,
  `Papers.«arxiv-1005.5569».CommensurableZigZagStep`,
  `Papers.«arxiv-1005.5569».CommensurableZigZag`,
  `Papers.«arxiv-1005.5569».CommensurableUpToFiniteKernels`,
  `Papers.«arxiv-1005.5569».AlternatingCommensurableChain`,
  `Papers.«arxiv-1005.5569».commensurableUpToFiniteKernels_iff_alternatingCommensurableChain`:
  abstract commensurability and zig-zag commensurability up to finite kernels.
- `Papers.«arxiv-1005.5569».profiniteKernel`,
  `Papers.«arxiv-1005.5569».residuallyFinite_iff_profiniteKernel_eq_bot`,
  `Papers.«arxiv-1005.5569».areCommensurable_iff_commensurableUpToFiniteKernels`: equivalence of
  commensurability and commensurability up to finite kernels for residually finite groups.
- `Papers.«arxiv-1005.5569».commensurableUpToFiniteKernels_of_isQuasiIsometry`,
  `Papers.«arxiv-1005.5569».areQuasiIsometric_withWordDist_of_commensurableUpToFiniteKernels`:
  quasi-isometric homomorphisms imply commensurability up to finite kernels, and
  commensurability up to finite kernels implies word-metric quasi-isometry on finitely generated
  groups.

## Source correspondence

- Definition 4 (`main.tex`, lines 259–281): `AreCommensurable`,
  `CommensurableUpToFiniteKernels`, `AlternatingCommensurableChain`,
  `commensurableUpToFiniteKernels_iff_alternatingCommensurableChain`,
  `AreCommensurable.commensurableUpToFiniteKernels`,
  `areQuasiIsometric_withWordDist_of_commensurableUpToFiniteKernels`.
- Proposition 5 (`main.tex`, lines 284–287):
  `areCommensurable_iff_commensurableUpToFiniteKernels`.
- Proposition 6 (`main.tex`, lines 289–301):
  `commensurableUpToFiniteKernels_of_isQuasiIsometry`,
  `commensurableUpToFiniteKernels_of_isQuasiIsometricPair`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

universe u

/-- Two groups `G` and `H` are commensurable (`AreCommensurable G H`) if there exist finite-index
subgroups `G' ≤ G` and `H' ≤ H` that are isomorphic (`Group.IsAbstractlyCommensurable`). -/
def AreCommensurable (G : Type*) [Group G] (H : Type*) [Group H] : Prop :=
  IsAbstractlyCommensurable G H

lemma areCommensurable_def (G : Type*) [Group G] (H : Type*) [Group H] :
    AreCommensurable G H = IsAbstractlyCommensurable G H := by rfl

@[simp, grind =] lemma areCommensurable_iff_isAbstractlyCommensurable
    {G : Type*} [Group G] {H : Type*} [Group H] :
    AreCommensurable G H ↔ IsAbstractlyCommensurable G H := by rfl

/-- Reflexivity of `AreCommensurable`. -/
theorem AreCommensurable.refl (G : Type*) [Group G] : AreCommensurable G G :=
  IsAbstractlyCommensurable.refl G

/-- Symmetry of `AreCommensurable`. -/
theorem AreCommensurable.symm {G H : Type*} [Group G] [Group H]
    (h : AreCommensurable G H) : AreCommensurable H G :=
  IsAbstractlyCommensurable.symm h

/-- Transitivity of `AreCommensurable`. -/
theorem AreCommensurable.trans {G Γ H : Type*} [Group G] [Group Γ] [Group H]
    (h₁ : AreCommensurable G Γ) (h₂ : AreCommensurable Γ H) : AreCommensurable G H :=
  IsAbstractlyCommensurable.trans h₁ h₂

/-- A group homomorphism `f : A →* B` has finite kernel and finite-index image, forming a single
link in a zig-zag witnessing commensurability up to finite kernels. -/
def IsFiniteKernelFiniteIndexHom {A B : Type*} [Group A] [Group B] (f : A →* B) : Prop :=
  Finite f.ker ∧ f.range.FiniteIndex

lemma isFiniteKernelFiniteIndexHom_def {A B : Type*} [Group A] [Group B] (f : A →* B) :
    IsFiniteKernelFiniteIndexHom f = (Finite f.ker ∧ f.range.FiniteIndex) := by rfl

@[simp, grind =] lemma isFiniteKernelFiniteIndexHom_iff {A B : Type*} [Group A] [Group B]
    {f : A →* B} : IsFiniteKernelFiniteIndexHom f ↔ Finite f.ker ∧ f.range.FiniteIndex := by rfl

/-- The identity homomorphism on any group `A` has trivial kernel and top range. -/
theorem IsFiniteKernelFiniteIndexHom.id (A : Type*) [Group A] :
    IsFiniteKernelFiniteIndexHom (MonoidHom.id A) := by
  refine ⟨by rw [MonoidHom.ker_id]; exact inferInstance, ?_⟩
  rw [show (MonoidHom.id A).range = ⊤ from eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩]
  exact inferInstance

/-- Single zig-zag step connecting groups `A` and `B` either via a direct homomorphism `A →* B` or
a reverse homomorphism `B →* A` with finite kernel and finite-index image. -/
inductive CommensurableZigZagStep :
    ∀ {A : Type u} [Group A] {B : Type u} [Group B], Prop
  /-- Forward finite-kernel, finite-index-image homomorphism `A →* B`. -/
  | fwd {A B : Type u} [Group A] [Group B] (f : A →* B)
      (hf : IsFiniteKernelFiniteIndexHom f) : CommensurableZigZagStep (A := A) (B := B)
  /-- Backward finite-kernel, finite-index-image homomorphism `B →* A`. -/
  | bwd {A B : Type u} [Group A] [Group B] (f : B →* A)
      (hf : IsFiniteKernelFiniteIndexHom f) : CommensurableZigZagStep (A := A) (B := B)

/-- Inductive zig-zag chain `G — Γ₁ — ⋯ — H` of finite-kernel, finite-index-image group
homomorphisms in universe `u`. -/
inductive CommensurableZigZag :
    ∀ (G : Type u) [Group G] (H : Type u) [Group H], Prop
  /-- Trivial zero-step zig-zag on `G`. -/
  | refl (G : Type u) [Group G] : CommensurableZigZag G G
  /-- Prepend a single zig-zag step `G — Γ` to a zig-zag chain `Γ — ⋯ — H`. -/
  | step {G Γ H : Type u} [Group G] [Group Γ] [Group H]
      (h₁ : CommensurableZigZagStep (A := G) (B := Γ))
      (h₂ : CommensurableZigZag Γ H) : CommensurableZigZag G H

/-- Two groups `G, H : Type u` are commensurable up to finite kernels if they are connected by a
finite zig-zag sequence of homomorphisms with finite kernels and finite-index images. -/
def CommensurableUpToFiniteKernels (G : Type u) [Group G] (H : Type u) [Group H] : Prop :=
  CommensurableZigZag.{u} G H

lemma commensurableUpToFiniteKernels_def (G : Type u) [Group G] (H : Type u) [Group H] :
    CommensurableUpToFiniteKernels G H = CommensurableZigZag G H := by rfl

@[simp, grind =] lemma commensurableUpToFiniteKernels_iff {G H : Type u} [Group G] [Group H] :
    CommensurableUpToFiniteKernels G H ↔ CommensurableZigZag G H := by rfl

/-- Strict alternating diagram `G →* Γ₁ ←* Γ₂ →* ⋯ →* Γ_N ←* H` of homomorphisms with finite
kernels and finite-index images. -/
inductive AlternatingCommensurableChain :
    ∀ (G : Type u) [Group G] (H : Type u) [Group H], Prop
  /-- Single cospan `G →* Γ ←* H` of finite-kernel, finite-index-image homomorphisms. -/
  | single {G Γ H : Type u} [Group G] [Group Γ] [Group H] (h₀ : G →* Γ) (h₁ : H →* Γ)
      (hh₀ : IsFiniteKernelFiniteIndexHom h₀) (hh₁ : IsFiniteKernelFiniteIndexHom h₁) :
      AlternatingCommensurableChain G H
  /-- Prepend a cospan `G →* Γ₁ ←* Γ₂` to an alternating chain from `Γ₂` to `H`. -/
  | cons {G Γ₁ Γ₂ H : Type u} [Group G] [Group Γ₁] [Group Γ₂] [Group H]
      (h₀ : G →* Γ₁) (h₁ : Γ₂ →* Γ₁)
      (hh₀ : IsFiniteKernelFiniteIndexHom h₀) (hh₁ : IsFiniteKernelFiniteIndexHom h₁)
      (rest : AlternatingCommensurableChain Γ₂ H) :
      AlternatingCommensurableChain G H

/-- `CommensurableUpToFiniteKernels G H` holds if and only if `G` and `H` are connected by a
strict alternating sequence `G →* Γ₁ ←* Γ₂ →* ⋯ →* Γ_N ←* H` of finite-kernel, finite-index-image
homomorphisms. -/
theorem commensurableUpToFiniteKernels_iff_alternatingCommensurableChain
    {G H : Type u} [Group G] [Group H] :
    CommensurableUpToFiniteKernels G H ↔ AlternatingCommensurableChain G H := by
  rw [commensurableUpToFiniteKernels_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl A => exact .single (.id A) (.id A) (.id A) (.id A)
    | step h₁ _ ih =>
      cases h₁ with
      | fwd f hf => exact .cons f (.id _) hf (.id _) ih
      | bwd f hf => exact .cons (.id _) f (.id _) hf ih
  · induction h with
    | single h₀ h₁ hh₀ hh₁ => exact .step (.fwd h₀ hh₀) (.step (.bwd h₁ hh₁) (.refl _))
    | cons h₀ h₁ hh₀ hh₁ _ ih => exact .step (.fwd h₀ hh₀) (.step (.bwd h₁ hh₁) ih)

/-- Reflexivity of `CommensurableUpToFiniteKernels`. -/
theorem CommensurableUpToFiniteKernels.refl (G : Type u) [Group G] :
    CommensurableUpToFiniteKernels G G :=
  commensurableUpToFiniteKernels_iff.mpr (CommensurableZigZag.refl G)

private lemma commensurableZigZag_snoc {A B Γ : Type u} [Group A] [Group B] [Group Γ]
    (hAB : CommensurableZigZag A B) (hBΓ : CommensurableZigZagStep (A := B) (B := Γ)) :
    CommensurableZigZag A Γ := by
  induction hAB with
  | refl _ => exact CommensurableZigZag.step hBΓ (CommensurableZigZag.refl _)
  | step s _ ih => exact CommensurableZigZag.step s (ih hBΓ)

/-- Symmetry of `CommensurableUpToFiniteKernels`. -/
theorem CommensurableUpToFiniteKernels.symm {G H : Type u} [Group G] [Group H]
    (h : CommensurableUpToFiniteKernels G H) : CommensurableUpToFiniteKernels H G := by
  rw [commensurableUpToFiniteKernels_iff] at h ⊢
  induction h with
  | refl _ => exact CommensurableZigZag.refl _
  | step h₁ _ ih =>
    cases h₁ with
    | fwd f hf => exact commensurableZigZag_snoc ih (CommensurableZigZagStep.bwd f hf)
    | bwd f hf => exact commensurableZigZag_snoc ih (CommensurableZigZagStep.fwd f hf)

/-- Transitivity of `CommensurableUpToFiniteKernels`. -/
theorem CommensurableUpToFiniteKernels.trans {G Γ H : Type u} [Group G] [Group Γ] [Group H]
    (h₁ : CommensurableUpToFiniteKernels G Γ) (h₂ : CommensurableUpToFiniteKernels Γ H) :
    CommensurableUpToFiniteKernels G H := by
  rw [commensurableUpToFiniteKernels_iff] at h₁ h₂ ⊢
  induction h₁ with
  | refl _ => exact h₂
  | step s _ ih => exact CommensurableZigZag.step s (ih h₂)

/-- Construct `CommensurableUpToFiniteKernels G H` from a single homomorphism `f : G →* H` with
finite kernel and finite-index image. -/
theorem IsFiniteKernelFiniteIndexHom.commensurableUpToFiniteKernels {G H : Type u}
    [Group G] [Group H] {f : G →* H} (hf : IsFiniteKernelFiniteIndexHom f) :
    CommensurableUpToFiniteKernels G H :=
  commensurableUpToFiniteKernels_iff.mpr
    (CommensurableZigZag.step (CommensurableZigZagStep.fwd f hf) (CommensurableZigZag.refl H))

/-- Commensurable groups are commensurable up to finite kernels. -/
theorem AreCommensurable.commensurableUpToFiniteKernels {G H : Type u} [Group G] [Group H]
    (h : AreCommensurable G H) : CommensurableUpToFiniteKernels G H := by
  obtain ⟨G', H', hG', hH', ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp
    (areCommensurable_iff_isAbstractlyCommensurable.mp h)
  have hf₁ : IsFiniteKernelFiniteIndexHom G'.subtype := by
    refine isFiniteKernelFiniteIndexHom_iff.mpr ⟨?_, by rwa [Subgroup.range_subtype]⟩
    rw [(MonoidHom.ker_eq_bot_iff _).mpr G'.subtype_injective]
    exact inferInstance
  have hf₂ : IsFiniteKernelFiniteIndexHom (H'.subtype.comp e.toMonoidHom) := by
    refine isFiniteKernelFiniteIndexHom_iff.mpr ⟨?_, ?_⟩
    · have hinj : Function.Injective (H'.subtype.comp e.toMonoidHom) :=
        H'.subtype_injective.comp e.injective
      rw [(MonoidHom.ker_eq_bot_iff _).mpr hinj]
      exact inferInstance
    · have hrange : (H'.subtype.comp e.toMonoidHom).range = H' := by
        ext y
        simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply,
          Subgroup.coe_subtype]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
      rwa [hrange]
  exact commensurableUpToFiniteKernels_iff.mpr
    (CommensurableZigZag.step (CommensurableZigZagStep.bwd G'.subtype hf₁)
      (commensurableUpToFiniteKernels_iff.mp hf₂.commensurableUpToFiniteKernels))

/-- For a group `A`, the profinite kernel `profiniteKernel A` is the intersection of all
finite-index subgroups of `A`. -/
def profiniteKernel (A : Type u) [Group A] : Subgroup A :=
  ⨅ (N : Subgroup A) (_ : N.FiniteIndex), N

lemma profiniteKernel_def (A : Type u) [Group A] :
    profiniteKernel A = ⨅ (N : Subgroup A) (_ : N.FiniteIndex), N := by rfl

@[simp, grind =] lemma mem_profiniteKernel_iff {A : Type u} [Group A] {x : A} :
    x ∈ profiniteKernel A ↔ ∀ N : Subgroup A, N.FiniteIndex → x ∈ N := by
  simp [profiniteKernel, Subgroup.mem_iInf]

/-- `profiniteKernel A` is a normal subgroup of `A`. -/
instance instNormalProfiniteKernel (A : Type u) [Group A] : (profiniteKernel A).Normal where
  conj_mem x hx g := mem_profiniteKernel_iff.mpr fun N _ ↦ by
    simpa [MulAut.conj_apply] using
      (mem_profiniteKernel_iff.mp hx) (N.comap (MulAut.conj g).toMonoidHom) inferInstance

/-- A group `A` is residually finite if and only if `profiniteKernel A = ⊥`. -/
theorem residuallyFinite_iff_profiniteKernel_eq_bot (A : Type u) [Group A] :
    Group.ResiduallyFinite A ↔ profiniteKernel A = ⊥ := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup, eq_bot_iff]
  refine ⟨fun h x hx ↦ Subgroup.mem_bot.mpr
      (h x fun N ↦ (mem_profiniteKernel_iff.mp hx) N.toSubgroup inferInstance),
    fun h x hx ↦ ?_⟩
  have hmem : x ∈ profiniteKernel A := mem_profiniteKernel_iff.mpr fun K hK ↦ by
    have : K.normalCore.FiniteIndex := K.finiteIndex_normalCore
    exact K.normalCore_le (hx ⟨K.normalCore, K.normalCore_normal, this⟩)
  exact Subgroup.mem_bot.mp (h hmem)

private lemma finiteIndex_map_of_finiteIndex_range {A B : Type u} [Group A] [Group B]
    (f : A →* B) [hf : f.range.FiniteIndex] (K : Subgroup A) [K.FiniteIndex] :
    (K.map f).FiniteIndex := by
  have : (K.map f.rangeRestrict).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective K f.rangeRestrict_surjective
  have hmap : (K.map f).subgroupOf f.range = K.map f.rangeRestrict := by
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, Subtype.ext hfx⟩,
      fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, congrArg Subtype.val hfx⟩⟩
  have hrel : (K.map f).relIndex f.range ≠ 0 := by
    rw [Subgroup.relIndex, hmap]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hle : K.map f ≤ f.range := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hidx : (K.map f).index = (K.map f).relIndex f.range * f.range.index :=
    (Subgroup.relIndex_mul_index hle).symm
  exact ⟨by rw [hidx]; exact mul_ne_zero hrel hf.index_ne_zero⟩

private lemma profiniteKernel_map_eq {A B : Type u} [Group A] [Group B]
    {f : A →* B} (hf : IsFiniteKernelFiniteIndexHom f) :
    (profiniteKernel A).map f = profiniteKernel B := by
  obtain ⟨hker, hrange⟩ := isFiniteKernelFiniteIndexHom_iff.mp hf
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_profiniteKernel_iff.mpr fun M _ ↦ (mem_profiniteKernel_iff.mp ha) (M.comap f)
      inferInstance
  · intro b hb
    obtain ⟨a₀, ha₀⟩ : b ∈ f.range := (mem_profiniteKernel_iff.mp hb) f.range hrange
    let S : Set A := f ⁻¹' {b}
    have hS_fin : S.Finite := by
      have hS_eq : S = Set.range (fun x : f.ker ↦ a₀ * (x : A)) := by
        ext a
        simp only [S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, Subtype.exists,
          MonoidHom.mem_ker]
        exact ⟨fun hfa ↦ ⟨a₀⁻¹ * a, by simp [ha₀, hfa], by simp⟩,
          fun ⟨k, hk, hka⟩ ↦ by rw [← hka, map_mul, hk, mul_one, ha₀]⟩
      exact hS_eq ▸ Set.finite_range _
    by_contra hb_not_map
    have hsep : ∀ a : S, ∃ N : Subgroup A, N.FiniteIndex ∧ (a : A) ∉ N := fun a ↦ by
      have ha : (a : A) ∉ profiniteKernel A := fun hkerA ↦ hb_not_map ⟨a, hkerA, a.2⟩
      rw [mem_profiniteKernel_iff, not_forall] at ha
      obtain ⟨M, hM⟩ := ha
      rw [not_imp] at hM
      exact ⟨M, hM⟩
    choose N hN_fin hN_nmem using hsep
    let K : Subgroup A := ⨅ a : S, N a
    have : Finite S := hS_fin.to_subtype
    have : K.FiniteIndex := Subgroup.finiteIndex_iInf hN_fin
    have hM_B_fin : (K.map f).FiniteIndex := finiteIndex_map_of_finiteIndex_range f K
    obtain ⟨a, haK, hfa⟩ : b ∈ K.map f := (mem_profiniteKernel_iff.mp hb) (K.map f) hM_B_fin
    exact hN_nmem ⟨a, hfa⟩ (Subgroup.mem_iInf.mp haK ⟨a, hfa⟩)

private lemma residuallyFinite_quotient_profiniteKernel (A : Type u) [Group A] :
    Group.ResiduallyFinite (A ⧸ profiniteKernel A) := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro q hq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  by_contra ha1
  have ha : a ∉ profiniteKernel A := fun haK ↦ ha1 ((QuotientGroup.eq_one_iff a).mpr haK)
  rw [mem_profiniteKernel_iff, not_forall] at ha
  obtain ⟨N, hN⟩ := ha
  rw [not_imp] at hN
  obtain ⟨hN_fin, ha_nmem⟩ := hN
  let N₀ := N.normalCore
  have hN₀_norm : N₀.Normal := N.normalCore_normal
  have hN₀_fin : N₀.FiniteIndex := N.finiteIndex_normalCore
  have hle : profiniteKernel A ≤ N₀ := fun x hx ↦ (mem_profiniteKernel_iff.mp hx) N₀ hN₀_fin
  let Q₀ : Subgroup (A ⧸ profiniteKernel A) := N₀.map (QuotientGroup.mk' (profiniteKernel A))
  have hQ₀_norm : Q₀.Normal :=
    hN₀_norm.map (QuotientGroup.mk' (profiniteKernel A))
      (QuotientGroup.mk'_surjective (profiniteKernel A))
  have hQ₀_fin : Q₀.FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective N₀ (QuotientGroup.mk'_surjective _)
  obtain ⟨x, hxN₀, hxq⟩ : (a : A ⧸ profiniteKernel A) ∈ Q₀ := hq ⟨Q₀, hQ₀_norm, hQ₀_fin⟩
  have hdiff : x⁻¹ * a ∈ profiniteKernel A := QuotientGroup.eq.mp hxq
  have ha_mem : a ∈ N₀ := by
    rw [show a = x * (x⁻¹ * a) by simp]
    exact N₀.mul_mem hxN₀ (hle hdiff)
  exact ha_nmem (N.normalCore_le ha_mem)

private lemma areCommensurable_quotient_of_hom {A B : Type u} [Group A] [Group B]
    {f : A →* B} (hf : IsFiniteKernelFiniteIndexHom f) :
    AreCommensurable (A ⧸ profiniteKernel A) (B ⧸ profiniteKernel B) := by
  obtain ⟨hker, hrange⟩ := isFiniteKernelFiniteIndexHom_iff.mp hf
  let qA := QuotientGroup.mk' (profiniteKernel A)
  let qB := QuotientGroup.mk' (profiniteKernel B)
  have hqA_surj : Function.Surjective qA := QuotientGroup.mk'_surjective _
  have hqB_surj : Function.Surjective qB := QuotientGroup.mk'_surjective _
  have hle : profiniteKernel A ≤ (qB.comp f).ker := fun a ha ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, ← profiniteKernel_map_eq hf]
    exact ⟨a, ha, rfl⟩
  let φ : A ⧸ profiniteKernel A →* B ⧸ profiniteKernel B :=
    QuotientGroup.lift (profiniteKernel A) (qB.comp f) hle
  have hφ_ker_eq : φ.ker = f.ker.map qA := by
    ext z
    obtain ⟨a, rfl⟩ := hqA_surj z
    rw [MonoidHom.mem_ker]
    change qB (f a) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← profiniteKernel_map_eq hf]
    refine ⟨?_, ?_⟩
    · rintro ⟨a', ha', ha'fa⟩
      refine ⟨a * a'⁻¹, ?_, ?_⟩
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, ha'fa, mul_inv_cancel]
      · rw [map_mul, map_inv, show qA a' = 1 from (QuotientGroup.eq_one_iff a').mpr ha',
          inv_one, mul_one]
    · rintro ⟨k, hk, hka⟩
      refine ⟨k⁻¹ * a, QuotientGroup.eq.mp hka, ?_⟩
      rw [map_mul, map_inv, MonoidHom.mem_ker.mp hk, inv_one, one_mul]
  have : Finite φ.ker :=
    hφ_ker_eq ▸ Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp inferInstance).image qA)
  have : Group.ResiduallyFinite (A ⧸ profiniteKernel A) :=
    residuallyFinite_quotient_profiniteKernel A
  have hsep : ∀ z : { z : φ.ker // (z : A ⧸ profiniteKernel A) ≠ 1 },
      ∃ N : Subgroup (A ⧸ profiniteKernel A), N.FiniteIndex ∧ (z : A ⧸ profiniteKernel A) ∉ N := by
    rintro ⟨⟨z, _⟩, hz⟩
    obtain ⟨N, hzN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem z hz
    exact ⟨N.toSubgroup, inferInstance, hzN⟩
  choose N hN_fin hN_nmem using hsep
  let K_A : Subgroup (A ⧸ profiniteKernel A) := ⨅ z, N z
  have : K_A.FiniteIndex := Subgroup.finiteIndex_iInf hN_fin
  have hK_disj : K_A ⊓ φ.ker = ⊥ := eq_bot_iff.mpr fun z ⟨hzK, hzker⟩ ↦ by
    by_contra hz1
    exact hN_nmem ⟨⟨z, hzker⟩, hz1⟩ (Subgroup.mem_iInf.mp hzK _)
  have hinj : Function.Injective (φ.comp K_A.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype] at hx
    exact Subtype.ext (Subgroup.mem_bot.mp (hK_disj ▸ Subgroup.mem_inf.mpr ⟨x.2, hx⟩))
  let K_B : Subgroup (B ⧸ profiniteKernel B) := K_A.map φ
  have hK_B_fin : K_B.FiniteIndex := by
    have hrange_eq : φ.range = f.range.map qB := by
      ext y
      obtain ⟨b, rfl⟩ := hqB_surj y
      refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨_, ⟨a, rfl⟩, hy⟩ ↦ ⟨qA a, hy⟩⟩
      obtain ⟨a, rfl⟩ := hqA_surj z
      exact ⟨f a, ⟨a, rfl⟩, hz⟩
    have hqB_fin : (f.range.map qB).FiniteIndex := by
      have : ((f.range.map qB).comap qB).FiniteIndex :=
        Subgroup.finiteIndex_of_le (Subgroup.le_comap_map qB f.range)
      exact ⟨by rw [← Subgroup.index_comap_of_surjective (f.range.map qB) hqB_surj]
                exact Subgroup.FiniteIndex.index_ne_zero⟩
    have : φ.range.FiniteIndex := by rwa [hrange_eq]
    exact finiteIndex_map_of_finiteIndex_range φ K_A
  exact areCommensurable_iff_isAbstractlyCommensurable.mpr
    (isAbstractlyCommensurable_iff.mpr ⟨K_A, K_B, inferInstance, hK_B_fin,
      ⟨{ toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
         invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
         left_inv := fun x ↦
           hinj (by simpa using (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : φ x.1 ∈ K_B)).2)
         right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
         map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul φ x₁.1 x₂.1) }⟩⟩)

/-- Two residually finite groups `G` and `H` are commensurable if and only if they are
commensurable up to finite kernels. -/
theorem areCommensurable_iff_commensurableUpToFiniteKernels {G H : Type u} [Group G] [Group H]
    [Group.ResiduallyFinite G] [Group.ResiduallyFinite H] :
    AreCommensurable G H ↔ CommensurableUpToFiniteKernels G H := by
  refine ⟨AreCommensurable.commensurableUpToFiniteKernels, fun h ↦ ?_⟩
  rw [commensurableUpToFiniteKernels_iff] at h
  have hQ : AreCommensurable (G ⧸ profiniteKernel G) (H ⧸ profiniteKernel H) := by
    induction h with
    | refl _ => exact AreCommensurable.refl _
    | step s _ ih =>
      have hStep : AreCommensurable _ _ :=
        match s with
        | .fwd _ hf => areCommensurable_quotient_of_hom hf
        | .bwd _ hf => (areCommensurable_quotient_of_hom hf).symm
      exact hStep.trans ih
  have eG : G ≃* (G ⧸ profiniteKernel G) :=
    QuotientGroup.quotientBot.symm.trans
      (QuotientGroup.quotientMulEquivOfEq ((residuallyFinite_iff_profiniteKernel_eq_bot G).mp
        inferInstance).symm)
  have eH : H ≃* (H ⧸ profiniteKernel H) :=
    QuotientGroup.quotientBot.symm.trans
      (QuotientGroup.quotientMulEquivOfEq ((residuallyFinite_iff_profiniteKernel_eq_bot H).mp
        inferInstance).symm)
  exact areCommensurable_iff_isAbstractlyCommensurable.mpr
    (((IsAbstractlyCommensurable.of_mulEquiv eG).trans
      (areCommensurable_iff_isAbstractlyCommensurable.mp hQ)).trans
      (IsAbstractlyCommensurable.of_mulEquiv eH.symm))

/-- Let `G` and `H` be finitely generated groups with finite generating sets `S_G` and `S_H`, and
let `η : G →* H` be a group homomorphism that induces a quasi-isometry between their word-metric
spaces. Then `G` and `H` are commensurable up to finite kernels. -/
theorem commensurableUpToFiniteKernels_of_isQuasiIsometry {G H : Type u} [Group G] [Group H]
    {S_G : Set G} {S_H : Set H}
    (hSG : Subgroup.closure S_G = ⊤) (hSG_fin : S_G.Finite)
    (hSH : Subgroup.closure S_H = ⊤) (hSH_fin : S_H.Finite)
    (η : G →* H) {L C : ℝ}
    (hqi : @Metric.IsQuasiIsometry (WithWordDist S_G) (WithWordDist S_H)
      (metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (metricSpaceWithWordDist hSH).toPseudoMetricSpace L C
      (fun x : WithWordDist S_G ↦ WithWordDist.ofGroup (A := S_H) (η x.toGroup))) :
    CommensurableUpToFiniteKernels G H := by
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have hker_sub : (η.ker : Set G) ⊆ {g : G | wordLength S_G g ≤ Nat.ceil (L * C)} := by
    intro g hg
    have hlo := hqi.isQuasiIsometricEmbedding.le_dist
      (WithWordDist.ofGroup g) (WithWordDist.ofGroup 1)
    have hηg : η g = 1 := MonoidHom.mem_ker.mp hg
    have hd_H : dist (WithWordDist.ofGroup (A := S_H) (η g))
        (WithWordDist.ofGroup (A := S_H) (η 1)) = 0 := by simp [hηg]
    have hd_G : dist (WithWordDist.ofGroup (A := S_G) g) (WithWordDist.ofGroup (A := S_G) 1) =
        (wordLength S_G g : ℝ) := by simp [dist_withWordDist, wordDist_def]
    rw [hd_H, hd_G] at hlo
    have hL_pos : 0 < L := hqi.isQuasiIsometricEmbedding.pos
    have hmul : L * (L⁻¹ * (wordLength S_G g : ℝ)) ≤ L * C :=
      mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
    rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    exact Nat.cast_le (α := ℝ).mp (hmul.trans (Nat.le_ceil _))
  have hker_fin : Finite η.ker :=
    Set.finite_coe_iff.mpr ((finite_setOf_wordLength_le hSG hSG_fin (Nat.ceil (L * C))).subset
      hker_sub)
  have hrange_fin : η.range.FiniteIndex := by
    let B : Set H := {b : H | wordLength S_H b ≤ Nat.ceil C}
    have hB_fin : B.Finite := finite_setOf_wordLength_le hSH hSH_fin (Nat.ceil C)
    have hsurj : ∀ c : H ⧸ η.range, ∃ b ∈ B, (QuotientGroup.mk b⁻¹ : H ⧸ η.range) = c := by
      intro c
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨x, hx⟩ := hqi.exists_dist_le (WithWordDist.ofGroup (A := S_H) h⁻¹)
      have hx_len : wordLength S_H ((η x.toGroup)⁻¹ * h⁻¹) ≤ Nat.ceil C := by
        rw [dist_withWordDist, wordDist_def] at hx
        exact Nat.cast_le (α := ℝ).mp (hx.trans (Nat.le_ceil _))
      refine ⟨(η x.toGroup)⁻¹ * h⁻¹, hx_len, ?_⟩
      simp only [mul_inv_rev, inv_inv, QuotientGroup.eq, mul_assoc, inv_mul_cancel, mul_one]
      exact ⟨(x.toGroup)⁻¹, map_inv η x.toGroup⟩
    have : Finite B := hB_fin.to_subtype
    have : Finite (H ⧸ η.range) :=
      Finite.of_surjective (fun b : B ↦ (QuotientGroup.mk (b : H)⁻¹ : H ⧸ η.range)) fun c ↦
        let ⟨b, hbB, hbc⟩ := hsurj c; ⟨⟨b, hbB⟩, hbc⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  exact (isFiniteKernelFiniteIndexHom_iff.mpr ⟨hker_fin, hrange_fin⟩).commensurableUpToFiniteKernels

/-- Corollary of `commensurableUpToFiniteKernels_of_isQuasiIsometry` for a quasi-isometry pair
`(η, η')` where `η : G →* H` is a group homomorphism. -/
theorem commensurableUpToFiniteKernels_of_isQuasiIsometricPair {G H : Type u} [Group G] [Group H]
    {S_G : Set G} {S_H : Set H}
    (hSG : Subgroup.closure S_G = ⊤) (hSG_fin : S_G.Finite)
    (hSH : Subgroup.closure S_H = ⊤) (hSH_fin : S_H.Finite)
    (η : G →* H) {η' : WithWordDist S_H → WithWordDist S_G} {L C : ℝ}
    (hpair : @IsQuasiIsometricPair (WithWordDist S_G) (WithWordDist S_H)
      (metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (metricSpaceWithWordDist hSH).toPseudoMetricSpace L C
      (fun x : WithWordDist S_G ↦ WithWordDist.ofGroup (A := S_H) (η x.toGroup)) η') :
    CommensurableUpToFiniteKernels G H :=
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  commensurableUpToFiniteKernels_of_isQuasiIsometry hSG hSG_fin hSH hSH_fin η
    hpair.isQuasiIsometry

private lemma fg_of_commensurableZigZagStep {A B : Type u} [Group A] [Group B]
    (s : CommensurableZigZagStep (A := A) (B := B)) (hA : Group.FG A) : Group.FG B := by
  classical
  cases s with
  | fwd f hf =>
    obtain ⟨_, hrange⟩ := isFiniteKernelFiniteIndexHom_iff.mp hf
    have hfg_r : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
    exact (fg_iff_fg_of_finiteIndex f.range).mpr hfg_r
  | bwd f hf =>
    obtain ⟨hker, hrange⟩ := isFiniteKernelFiniteIndexHom_iff.mp hf
    have hfg_r : Group.FG f.range := (fg_iff_fg_of_finiteIndex f.range).mp hA
    obtain ⟨T, hT, hT_fin⟩ := Group.fg_iff.mp hfg_r
    choose sec hsec using f.rangeRestrict_surjective
    refine Group.fg_iff.mpr ⟨(sec '' T) ∪ (f.ker : Set B), eq_top_iff.mpr fun b _ ↦ ?_,
      (hT_fin.image sec).union (Set.finite_coe_iff.mp inferInstance)⟩
    have hfb : f.rangeRestrict b ∈ Subgroup.closure T := hT ▸ Subgroup.mem_top _
    have hex : ∃ b₀ ∈ Subgroup.closure (sec '' T), f.rangeRestrict b₀ = f.rangeRestrict b := by
      generalize hfb_val : f.rangeRestrict b = y at hfb ⊢
      clear hfb_val
      induction hfb using Subgroup.closure_induction with
      | mem y hy => exact ⟨sec y, Subgroup.subset_closure ⟨y, hy, rfl⟩, hsec y⟩
      | one => exact ⟨1, Subgroup.one_mem _, map_one _⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨b₁, hb₁, h₁⟩ := ih₁; obtain ⟨b₂, hb₂, h₂⟩ := ih₂
        exact ⟨b₁ * b₂, Subgroup.mul_mem _ hb₁ hb₂, by rw [map_mul, h₁, h₂]⟩
      | inv _ _ ih =>
        obtain ⟨b₁, hb₁, h₁⟩ := ih
        exact ⟨b₁⁻¹, Subgroup.inv_mem _ hb₁, by rw [map_inv, h₁]⟩
    obtain ⟨b₀, hb₀, hfb₀⟩ := hex
    have hker_mem : b * b₀⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have heq : (f.rangeRestrict b : A) = (f.rangeRestrict b₀ : A) :=
        congrArg Subtype.val hfb₀.symm
      change f b = f b₀ at heq
      simp [heq]
    rw [show b = (b * b₀⁻¹) * b₀ by simp]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inr hker_mem))
      (Subgroup.closure_mono Set.subset_union_left hb₀)

private lemma isQuasiIsometric_withWordDist_of_fg_sets {A : Type u} [Group A] {S₁ S₂ : Set A}
    (hS₁ : Subgroup.closure S₁ = ⊤) (hS₁_fin : S₁.Finite)
    (hS₂ : Subgroup.closure S₂ = ⊤) (hS₂_fin : S₂.Finite) :
    @Metric.IsQuasiIsometric (WithWordDist S₁) (WithWordDist S₂)
      (metricSpaceWithWordDist hS₁).toPseudoMetricSpace
      (metricSpaceWithWordDist hS₂).toPseudoMetricSpace := by
  have : Fact (Subgroup.closure S₁ = ⊤) := ⟨hS₁⟩
  have : Fact (Subgroup.closure S₂ = ⊤) := ⟨hS₂⟩
  obtain ⟨K₁, _, h₁⟩ := Group.exists_wordLength_le_mul_wordLength hS₁ hS₁_fin hS₂
  obtain ⟨K₂, _, h₂⟩ := Group.exists_wordLength_le_mul_wordLength hS₂ hS₂_fin hS₁
  have h₁_sub : S₁ ⊆ symmUnit S₂ ^ K₁ := fun x hx ↦
    mem_symmUnit_pow_of_wordLength_le (hS₂ ▸ Subgroup.mem_top x)
      ((h₁ x).trans ((Nat.mul_le_mul_left K₁ (wordLength_le_one_of_mem hx)).trans
        (Nat.mul_one K₁).le))
  have h₂_sub : S₂ ⊆ symmUnit S₁ ^ K₂ := fun x hx ↦
    mem_symmUnit_pow_of_wordLength_le (hS₁ ▸ Subgroup.mem_top x)
      ((h₂ x).trans ((Nat.mul_le_mul_left K₂ (wordLength_le_one_of_mem hx)).trans
        (Nat.mul_one K₂).le))
  exact isQuasiIsometric_withWordDist_of_bounded h₁_sub h₂_sub

/-- Word length does not increase under a homomorphism sending generators into generators. -/
theorem wordLength_map_le_of_image_subset {A B : Type*} [Group A] [Group B]
    {S_A : Set A} {S_B : Set B} (hSA : Subgroup.closure S_A = ⊤) (f : A →* B)
    (hsub : f '' S_A ⊆ S_B) (a : A) : wordLength S_B (f a) ≤ wordLength S_A a := by
  have ha_mem : a ∈ Submonoid.closure (symmUnit S_A) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hSA]; trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength ha_mem
  have hw_B : Monoid.IsWordOver (symmUnit S_B) (w.map f) (f a) := by
    refine ⟨fun b hb ↦ ?_, by rw [List.prod_hom w f, hw.2]⟩
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    rcases mem_symmUnit_iff.mp (hw.1 x hx) with hxS | hxinv | rfl
    · exact subset_symmUnit S_B (hsub ⟨x, hxS, rfl⟩)
    · have hinv : (f x)⁻¹ ∈ symmUnit S_B := by
        rw [← map_inv]; exact subset_symmUnit S_B (hsub ⟨x⁻¹, hxinv, rfl⟩)
      simpa using inv_mem_symmUnit_of_mem hinv
    · rw [map_one]; exact one_mem_symmUnit S_B
  exact (Monoid.setWordLength_le_length hw_B).trans_eq (by simp [hlen, wordLength_def])

private lemma exists_isQuasiIsometric_withWordDist_of_hom {A B : Type u} [Group A] [Group B]
    (hFGA : Group.FG A) (hFGB : Group.FG B) {f : A →* B} (hf : IsFiniteKernelFiniteIndexHom f) :
    ∃ (S_A : Set A) (hSA : Subgroup.closure S_A = ⊤)
      (S_B : Set B) (hSB : Subgroup.closure S_B = ⊤),
      S_A.Finite ∧ S_B.Finite ∧
      @Metric.IsQuasiIsometric (WithWordDist S_A) (WithWordDist S_B)
        (metricSpaceWithWordDist hSA).toPseudoMetricSpace
        (metricSpaceWithWordDist hSB).toPseudoMetricSpace := by
  classical
  obtain ⟨S_A0, hSA0, hSA0_fin⟩ := Group.fg_iff.mp hFGA
  obtain ⟨S_B0, hSB0, hSB0_fin⟩ := Group.fg_iff.mp hFGB
  obtain ⟨hker_i, hrange_i⟩ := isFiniteKernelFiniteIndexHom_iff.mp hf
  have : Finite (B ⧸ f.range) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (B ⧸ f.range) := Fintype.ofFinite _
  choose rep0 hrep0 using fun q : B ⧸ f.range ↦ QuotientGroup.mk_surjective (s := f.range) q
  let oneQ : B ⧸ f.range := QuotientGroup.mk 1
  let rep : B ⧸ f.range → B := fun q ↦ if q = oneQ then 1 else rep0 q
  have hrep : ∀ q : B ⧸ f.range, (QuotientGroup.mk (rep q) : B ⧸ f.range) = q := fun q ↦ by
    by_cases hq : q = oneQ <;> simp [rep, hq, oneQ, hrep0 q]
  have hrep1 : rep oneQ = 1 := by simp [rep]
  let qInv : B → B ⧸ f.range := fun b ↦ (QuotientGroup.mk b⁻¹ : B ⧸ f.range)
  let cOf : B → B := fun b ↦ (rep (qInv b))⁻¹
  have hc_mem : ∀ b : B, b * (cOf b)⁻¹ ∈ f.range := fun b ↦ by
    have hrel : (rep (qInv b))⁻¹ * b⁻¹ ∈ f.range := QuotientGroup.eq.mp (hrep _)
    simpa only [mul_inv_rev, inv_inv, cOf] using f.range.inv_mem hrel
  have hqInv_mul_left : ∀ r ∈ f.range, ∀ x : B, qInv (r * x) = qInv x := fun r hr x ↦ by
    change (QuotientGroup.mk (r * x)⁻¹ : B ⧸ f.range) = QuotientGroup.mk x⁻¹
    rwa [QuotientGroup.eq, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  have hcOf_mul_left : ∀ r ∈ f.range, ∀ x : B, cOf (r * x) = cOf x := fun r hr x ↦ by
    simp [cOf, hqInv_mul_left r hr x]
  have hcOf_one : cOf 1 = 1 := by simp [cOf, qInv, oneQ, hrep1]
  have hcOf_range : ∀ a : A, cOf (f a) = 1 := fun a ↦ by
    simpa using (hcOf_mul_left (f a) ⟨a, rfl⟩ 1).trans hcOf_one
  let C : Finset B := Finset.univ.image (fun q : B ⧸ f.range ↦ (rep q)⁻¹)
  have hcOf_mem_C : ∀ b : B, cOf b ∈ C := fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcOf_idem : ∀ c ∈ C, cOf c = c := fun c hc ↦ by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
    have hq : qInv (rep q)⁻¹ = q := by
      change (QuotientGroup.mk ((rep q)⁻¹)⁻¹ : B ⧸ f.range) = q; rw [inv_inv]; exact hrep q
    simp [cOf, hq]
  let hker_fin : (f.ker : Set A).Finite := Set.finite_coe_iff.mp inferInstance
  let S_A : Set A := S_A0 ∪ (f.ker : Set A)
  have hSA : Subgroup.closure S_A = ⊤ := eq_top_iff.mpr fun _ _ ↦
    (hSA0 ▸ Subgroup.closure_mono Set.subset_union_left : ⊤ ≤ Subgroup.closure S_A) ⟨⟩
  have hSA_fin : S_A.Finite := hSA0_fin.union hker_fin
  let S_B : Set B := S_B0 ∪ (f '' S_A)
  have hSB : Subgroup.closure S_B = ⊤ := eq_top_iff.mpr fun _ _ ↦
    (hSB0 ▸ Subgroup.closure_mono Set.subset_union_left : ⊤ ≤ Subgroup.closure S_B) ⟨⟩
  have hSB_fin : S_B.Finite := hSB0_fin.union (hSA_fin.image f)
  let F_pairs : Set (B × B) := (C : Set B) ×ˢ symmUnit S_B
  have hF_fin : F_pairs.Finite :=
    C.finite_toSet.prod ((hSB_fin.union hSB_fin.inv).union (Set.finite_singleton 1))
  have hcs_mem : ∀ p : F_pairs, ∃ a : A, f a = p.1.1 * p.1.2 * (cOf (p.1.1 * p.1.2))⁻¹ :=
    fun ⟨⟨c, s⟩, _⟩ ↦ hc_mem (c * s)
  choose liftStep hliftStep using hcs_mem
  let stepLen : { x // x ∈ hF_fin.toFinset } → ℕ :=
    fun p ↦ wordLength S_A (liftStep ⟨p.1, hF_fin.mem_toFinset.mp p.2⟩)
  let M : ℕ := max (hF_fin.toFinset.attach.sup stepLen) 1
  have hM_ge : 1 ≤ M := le_max_right _ _
  let ker_diam : ℕ := hker_fin.toFinset.sup (wordLength S_A)
  let C_diam : ℕ := C.sup (wordLength S_B)
  have hwalk : ∀ (w : List B), (∀ s ∈ w, s ∈ symmUnit S_B) → ∀ c₀ ∈ C,
      ∃ a : A, f a = c₀ * w.prod * (cOf (c₀ * w.prod))⁻¹ ∧ wordLength S_A a ≤ M * w.length := by
    intro w; induction w with
    | nil =>
      intro _ c₀ hc₀
      exact ⟨1, by rw [List.prod_nil, mul_one, hcOf_idem c₀ hc₀, mul_inv_cancel, map_one], by simp⟩
    | cons s w' ih =>
      intro hw c₀ hc₀
      have hs : s ∈ symmUnit S_B := hw s List.mem_cons_self
      have hw' : ∀ s' ∈ w', s' ∈ symmUnit S_B := fun s' hs' ↦ hw s' (List.mem_cons_of_mem s hs')
      let c₁ : B := cOf (c₀ * s)
      have hp_mem : (c₀, s) ∈ F_pairs := ⟨hc₀, hs⟩
      let a₁ : A := liftStep ⟨(c₀, s), hp_mem⟩
      have ha₁_eq : f a₁ = c₀ * s * c₁⁻¹ := hliftStep ⟨(c₀, s), hp_mem⟩
      have ha₁_len : wordLength S_A a₁ ≤ M := by
        have hp_fin : (c₀, s) ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr hp_mem
        exact (Finset.le_sup (f := stepLen)
          (Finset.mem_attach hF_fin.toFinset ⟨(c₀, s), hp_fin⟩)).trans (le_max_left _ _)
      obtain ⟨a₂, ha₂_eq, ha₂_len⟩ := ih hw' c₁ (hcOf_mem_C (c₀ * s))
      have hc_eq : cOf (c₀ * (s :: w').prod) = cOf (c₁ * w'.prod) := by
        have hmul_eq : c₀ * (s :: w').prod = (c₀ * s * c₁⁻¹) * (c₁ * w'.prod) := by
          simp only [List.prod_cons, mul_assoc, inv_mul_cancel_left]
        rw [hmul_eq, hcOf_mul_left _ ⟨a₁, ha₁_eq⟩]
      refine ⟨a₁ * a₂, ?_, ?_⟩
      · rw [map_mul, ha₁_eq, ha₂_eq, hc_eq]
        simp only [List.prod_cons, mul_assoc, inv_mul_cancel_left]
      · rw [List.length_cons, Nat.mul_add, Nat.mul_one, add_comm (M * w'.length)]
        exact (wordLength_mul_le hSA a₁ a₂).trans (Nat.add_le_add ha₁_len ha₂_len)
  let L : ℝ := (M : ℝ)
  let D : ℝ := ((max ker_diam C_diam : ℕ) : ℝ)
  have hL_ge : 1 ≤ L := Nat.one_le_cast.mpr hM_ge
  have hD_nonneg : 0 ≤ D := Nat.cast_nonneg _
  have hupper : ∀ a : A, wordLength S_B (f a) ≤ wordLength S_A a :=
    wordLength_map_le_of_image_subset hSA f Set.subset_union_right
  have hlower : ∀ a : A, wordLength S_A a ≤ M * wordLength S_B (f a) + ker_diam := fun a ↦ by
    have hfa_mem : f a ∈ Submonoid.closure (symmUnit S_B) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hSB]; trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hfa_mem
    obtain ⟨a', ha'_eq, ha'_len⟩ := hwalk w hw.1 1 (hcOf_one ▸ hcOf_mem_C 1)
    have hfa'_eq : f a' = f a := by rw [ha'_eq, one_mul, hw.2, hcOf_range a, inv_one, mul_one]
    have hker : a'⁻¹ * a ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfa'_eq, inv_mul_cancel]
    have hk_len : wordLength S_A (a'⁻¹ * a) ≤ ker_diam :=
      Finset.le_sup (f := wordLength S_A) (hker_fin.mem_toFinset.mpr hker)
    calc wordLength S_A a
        = wordLength S_A (a' * (a'⁻¹ * a)) := by simp
      _ ≤ wordLength S_A a' + wordLength S_A (a'⁻¹ * a) := wordLength_mul_le hSA _ _
      _ ≤ M * w.length + ker_diam := Nat.add_le_add ha'_len hk_len
      _ = M * wordLength S_B (f a) + ker_diam := by rw [hlen, wordLength_def]
  have : Fact (Subgroup.closure S_A = ⊤) := ⟨hSA⟩
  have : Fact (Subgroup.closure S_B = ⊤) := ⟨hSB⟩
  refine ⟨S_A, hSA, S_B, hSB, hSA_fin, hSB_fin, isQuasiIsometric_iff.mpr
    ⟨L, D, fun x ↦ WithWordDist.ofGroup (f x.toGroup), isQuasiIsometry_iff.mpr
      ⟨isQuasiIsometricEmbedding_iff.mpr ⟨hL_ge, hD_nonneg, fun x x' ↦ ?_⟩, fun y ↦ ?_⟩⟩⟩
  · simp only [dist_withWordDist, wordDist_def]
    rw [show (f x.toGroup)⁻¹ * f x'.toGroup = f (x.toGroup⁻¹ * x'.toGroup) by
      rw [map_mul, map_inv]]
    set g := x.toGroup⁻¹ * x'.toGroup
    have hup_R : (wordLength S_B (f g) : ℝ) ≤ L * (wordLength S_A g : ℝ) + D := by
      have h1 : (wordLength S_B (f g) : ℝ) ≤ (wordLength S_A g : ℝ) := Nat.cast_le.mpr (hupper g)
      nlinarith [Nat.cast_nonneg (α := ℝ) (wordLength S_A g)]
    have hlo_R : (wordLength S_A g : ℝ) ≤ L * (wordLength S_B (f g) : ℝ) + D := by
      have h1 := Nat.cast_le (α := ℝ).mpr (hlower g)
      rw [Nat.cast_add, Nat.cast_mul] at h1
      linarith [show (ker_diam : ℝ) ≤ D from Nat.cast_le.mpr (le_max_left _ _)]
    refine ⟨?_, hup_R⟩
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
    calc L⁻¹ * (wordLength S_A g : ℝ) - D
        ≤ L⁻¹ * (L * (wordLength S_B (f g) : ℝ) + D) - D := by gcongr
      _ = (wordLength S_B (f g) : ℝ) + (L⁻¹ - 1) * D := by field_simp [hL_pos.ne']; ring
      _ ≤ (wordLength S_B (f g) : ℝ) := by nlinarith [inv_le_one_of_one_le₀ hL_ge]
  · obtain ⟨a, ha⟩ := hc_mem y.toGroup
    refine ⟨WithWordDist.ofGroup a, ?_⟩
    simp only [dist_withWordDist, wordDist_def]
    rw [show (f a)⁻¹ * y.toGroup = cOf y.toGroup by
      rw [ha, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]]
    exact Nat.cast_le.mpr ((Finset.le_sup (f := wordLength S_B)
      (hcOf_mem_C y.toGroup)).trans (le_max_right _ _))

/-- Commensurability up to finite kernels between finitely generated groups implies quasi-isometry
of their Cayley word-metric spaces for any finite generating sets `S_G` and `S_H`. -/
theorem areQuasiIsometric_withWordDist_of_commensurableUpToFiniteKernels {G H : Type u}
    [Group G] [Group H] {S_G : Set G} {S_H : Set H}
    (hSG : Subgroup.closure S_G = ⊤) (hSG_fin : S_G.Finite)
    (hSH : Subgroup.closure S_H = ⊤) (hSH_fin : S_H.Finite)
    (h : CommensurableUpToFiniteKernels G H) :
    @Metric.IsQuasiIsometric (WithWordDist S_G) (WithWordDist S_H)
      (metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (metricSpaceWithWordDist hSH).toPseudoMetricSpace := by
  rw [commensurableUpToFiniteKernels_iff] at h
  have hmain : ∀ {A B : Type u} [Group A] [Group B], CommensurableZigZag A B →
      Group.FG A → Group.FG B →
      ∀ {S_A : Set A} {S_B : Set B}
        (hSA : Subgroup.closure S_A = ⊤) (hSA_fin : S_A.Finite)
        (hSB : Subgroup.closure S_B = ⊤) (hSB_fin : S_B.Finite),
        @Metric.IsQuasiIsometric (WithWordDist S_A) (WithWordDist S_B)
          (metricSpaceWithWordDist hSA).toPseudoMetricSpace
          (metricSpaceWithWordDist hSB).toPseudoMetricSpace := by
    intro A B _ _ hAB
    induction hAB with
    | refl _ =>
      intro _ _ S₁ S₂ hS₁ hS₁_fin hS₂ hS₂_fin
      exact isQuasiIsometric_withWordDist_of_fg_sets hS₁ hS₁_fin hS₂ hS₂_fin
    | @step A Γ B _ _ _ s _ ih =>
      intro hFGA hFGB S_A S_B hSA hSA_fin hSB hSB_fin
      have hFGΓ : Group.FG Γ := fg_of_commensurableZigZagStep s hFGA
      have hstep_qi : ∃ (S₁ : Set A) (hS₁ : Subgroup.closure S₁ = ⊤)
          (S₂ : Set Γ) (hS₂ : Subgroup.closure S₂ = ⊤),
          S₁.Finite ∧ S₂.Finite ∧
          @Metric.IsQuasiIsometric (WithWordDist S₁) (WithWordDist S₂)
            (metricSpaceWithWordDist hS₁).toPseudoMetricSpace
            (metricSpaceWithWordDist hS₂).toPseudoMetricSpace := by
        cases s with
        | fwd f hf => exact exists_isQuasiIsometric_withWordDist_of_hom hFGA hFGΓ hf
        | bwd f hf =>
          obtain ⟨S₂, hS₂, S₁, hS₁, hS₂_fin, hS₁_fin, hqi'⟩ :=
            exists_isQuasiIsometric_withWordDist_of_hom hFGΓ hFGA hf
          have : Fact (Subgroup.closure S₁ = ⊤) := ⟨hS₁⟩
          have : Fact (Subgroup.closure S₂ = ⊤) := ⟨hS₂⟩
          exact ⟨S₁, hS₁, S₂, hS₂, hS₁_fin, hS₂_fin, hqi'.symm⟩
      obtain ⟨S₁, hS₁, S₂, hS₂, hS₁_fin, hS₂_fin, hqi₁₂⟩ := hstep_qi
      have : Fact (Subgroup.closure S_A = ⊤) := ⟨hSA⟩
      have : Fact (Subgroup.closure S_B = ⊤) := ⟨hSB⟩
      have : Fact (Subgroup.closure S₁ = ⊤) := ⟨hS₁⟩
      have : Fact (Subgroup.closure S₂ = ⊤) := ⟨hS₂⟩
      exact ((isQuasiIsometric_withWordDist_of_fg_sets hSA hSA_fin hS₁ hS₁_fin).trans hqi₁₂).trans
        (ih hFGΓ hFGB hS₂ hS₂_fin hSB hSB_fin)
  exact hmain h (Group.fg_iff.mpr ⟨S_G, hSG, hSG_fin⟩) (Group.fg_iff.mpr ⟨S_H, hSH, hSH_fin⟩)
    hSG hSG_fin hSH hSH_fin

end Papers.arxiv_1005_5569

end
