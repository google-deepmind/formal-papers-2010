module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.CoarseGeometry
public import Papers.arxiv_1005_5569.Commensurability
public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.Growth.Exponential
public import PaperLib.GroupTheory.AsymptoticRigidity.AmalgamHomology
public import PaperLib.GroupTheory.Quotient.Hopfian
public import PaperLib.GroupTheory.FreeGroup.SchreierRank

/-!
# Exponential Growth Rate, Minimal Growth Rate, and Rough-Isometry Invariance

This module formalizes Section 2 of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of
Groups"* (`arXiv:1005.5569v1`, `main.tex`, lines 352–416) under standard Lean axioms. We prove the
paper's `limsup` and `exp(limsup (ln #B / k))` identities for `Group.growthRate`, define the
minimal exponential growth rate `minGrowthRate` and uniform exponential growth
`HasUniformExponentialGrowth`, prove `minGrowthRate (FreeGroup α) = 2 * |α| - 1` for
`1 ≤ Fintype.card α`, establish rough-isometry invariance of `Group.growthRate` (both in full
generality and under uniform exponential growth), and analyze Example 10 on commensurable free
groups.

## Main declarations

- `Papers.«arxiv-1005.5569».growthRate_eq_limsup_rpow`,
  `Papers.«arxiv-1005.5569».growthRate_eq_exp_limsup_log_div`,
  `Papers.«arxiv-1005.5569».minGrowthRate`,
  `Papers.«arxiv-1005.5569».HasUniformExponentialGrowth`,
  `Papers.«arxiv-1005.5569».HasUniformExponentialGrowth.hasExponentialGrowth`:
  `limsup` characterizations of `Group.growthRate`, minimal growth rate, and uniform exponential
  growth.
- `Papers.«arxiv-1005.5569».minGrowthRate_freeGroup`: `minGrowthRate (FreeGroup α) = 2 * |α| - 1`
  for `1 ≤ Fintype.card α`.
- `Papers.«arxiv-1005.5569».growthRate_eq_of_isRoughIsometry`,
  `Papers.«arxiv-1005.5569».growthRate_eq_of_isRoughIsometry_of_uniformExponentialGrowth`:
  invariance of `Group.growthRate` under rough isometries of Cayley word-metric spaces.
- `Papers.«arxiv-1005.5569».areCommensurable_freeGroup_finTwo_finFour`,
  `Papers.«arxiv-1005.5569».not_isRoughlyIsometric_stdGenFinset_finTwo_finFour`,
  `Papers.«arxiv-1005.5569».exists_isRoughIsometry_one_freeGroup_finThree_finTwo`:
  commensurability of `F₂` and `F₄`, non-rough-isometry of standard `F₂` against any Cayley graph
  of `F₄` (or `F₃`), and an explicit `1`-isometry between Cayley graphs of `F₃` and `F₂`.

## Source correspondence

- Definition (`main.tex`, lines 358–368): `growthRate_eq_limsup_rpow`,
  `growthRate_eq_exp_limsup_log_div`, `minGrowthRate`, `HasUniformExponentialGrowth`,
  `minGrowthRate_le_growthRate`, `one_le_minGrowthRate`,
  `HasUniformExponentialGrowth.hasExponentialGrowth`.
- Proposition (`main.tex`, lines 370–381): `growthRate_stdGenFinset_eq`,
  `minGrowthRate_freeGroup`.
- Lemma (`main.tex`, lines 383–402): `growthRate_eq_of_isRoughIsometry`,
  `growthRate_eq_of_isRoughIsometry_of_uniformExponentialGrowth`.
- Example 10 (`main.tex`, lines 404–416):
  `areCommensurable_freeGroup_finTwo_finFour`,
  `not_isRoughlyIsometric_stdGenFinset_finTwo_finFour` (Part 1), and the positive `F₃`/`F₂`
  sibling `exists_isRoughIsometry_one_freeGroup_finThree_finTwo`.

## Formalization notes

- In Example 10 (`main.tex`, lines 409–416), Part 2 claims that
  for an index-3 embedding `π : F₄ → F₂` and free generating sets `S₂, S₄`, the union
  `S := S₂ ∪ π(S₄)` makes `π` a rough isometry `Cay(F₂, S) → Cay(F₄, S₄)`. That claim is false
  (disproved on canonical carriers in `ErrataWitnesses.lean`). We formalize Part 1 faithfully and
  prove the valid positive sibling for `F₃` inside `F₂` via the radius-2 word ball of `F₂`.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric Filter
open scoped Pointwise Topology

/-! ### Exponential Growth Rate and Minimal Growth Rate -/

section GrowthRateDefinitions

/-- The Fekete exponential growth rate `Group.growthRate S` coincides with
`limsup_{k → ∞} (#B_S(k))^(1 / k)`. -/
theorem growthRate_eq_limsup_rpow {G : Type*} [Group G] (S : Finset G) :
    Group.growthRate S =
      Filter.limsup (fun k : ℕ ↦ (Group.wordGrowth S k : ℝ) ^ (k : ℝ)⁻¹) Filter.atTop :=
  (Group.tendsto_wordGrowth_rpow_inv S).limsup_eq.symm

/-- The Fekete exponential growth rate `Group.growthRate S` coincides with
`exp (limsup_{k → ∞} (ln #B_S(k) / k))`. -/
theorem growthRate_eq_exp_limsup_log_div {G : Type*} [Group G] (S : Finset G) :
    Group.growthRate S =
      Real.exp (Filter.limsup (fun k : ℕ ↦ Real.log (Group.wordGrowth S k : ℝ) / (k : ℝ))
        Filter.atTop) := by
  have hrate_pos : 0 < Group.growthRate S := zero_lt_one.trans_le (Group.one_le_growthRate S)
  have htend_log : Tendsto (fun k : ℕ ↦ Real.log ((Group.wordGrowth S k : ℝ) ^ (k : ℝ)⁻¹))
      Filter.atTop (𝓝 (Real.log (Group.growthRate S))) :=
    (Real.continuousAt_log hrate_pos.ne').tendsto.comp (Group.tendsto_wordGrowth_rpow_inv S)
  have htend_div : Tendsto (fun k : ℕ ↦ Real.log (Group.wordGrowth S k : ℝ) / (k : ℝ))
      Filter.atTop (𝓝 (Real.log (Group.growthRate S))) := by
    refine htend_log.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : (0 : ℝ) < (Group.wordGrowth S k : ℝ) := by
      exact_mod_cast Group.wordGrowth_pos S k
    rw [Real.log_rpow hpos, inv_mul_eq_div]
  rw [htend_div.limsup_eq, Real.exp_log hrate_pos]

/-- Minimal exponential growth rate `ω(G) = inf { ω(G, S) | ⟨S⟩ = G }` over all finite
generating sets `S : Finset G`. -/
noncomputable def minGrowthRate (G : Type*) [Group G] : ℝ :=
  sInf ((fun S : Finset G ↦ Group.growthRate S) ''
    {S : Finset G | Subgroup.closure (S : Set G) = ⊤})

/-- Definitional unfolding of `minGrowthRate`. -/
theorem minGrowthRate_def (G : Type*) [Group G] :
    minGrowthRate G = sInf ((fun S : Finset G ↦ Group.growthRate S) ''
      {S : Finset G | Subgroup.closure (S : Set G) = ⊤}) := by
  rfl

/-- Every finite generating set `S` satisfies `minGrowthRate G ≤ Group.growthRate S`. -/
theorem minGrowthRate_le_growthRate {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    minGrowthRate G ≤ Group.growthRate S := by
  rw [minGrowthRate_def]
  refine csInf_le ⟨1, ?_⟩ ⟨S, hS, rfl⟩
  rintro _ ⟨T, _, rfl⟩
  exact Group.one_le_growthRate T

/-- For any finitely generated group `G`, `1 ≤ minGrowthRate G`. -/
theorem one_le_minGrowthRate {G : Type*} [Group G] [hFG : Group.FG G] :
    1 ≤ minGrowthRate G := by
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  rw [minGrowthRate_def]
  refine le_csInf ⟨Group.growthRate S, S, hS, rfl⟩ ?_
  rintro _ ⟨T, _, rfl⟩
  exact Group.one_le_growthRate T

/-- A group `G` has **uniformly exponential growth** if `G` is finitely generated and
`1 < minGrowthRate G`. -/
class HasUniformExponentialGrowth (G : Type*) [Group G] : Prop extends Group.FG G where
  /-- The minimal growth rate of `G` strictly exceeds `1`. -/
  one_lt_minGrowthRate : 1 < minGrowthRate G

/-- Definitional unfolding of `HasUniformExponentialGrowth`. -/
theorem hasUniformExponentialGrowth_def (G : Type*) [Group G] :
    HasUniformExponentialGrowth G ↔ Group.FG G ∧ 1 < minGrowthRate G :=
  ⟨fun h ↦ ⟨h.toIsMulFG, h.one_lt_minGrowthRate⟩,
    fun ⟨hFG, hlt⟩ ↦ @HasUniformExponentialGrowth.mk G _ hFG hlt⟩

/-- Characterization of `HasUniformExponentialGrowth`. -/
@[simp, grind =] theorem hasUniformExponentialGrowth_iff {G : Type*} [Group G] :
    HasUniformExponentialGrowth G ↔ Group.FG G ∧ 1 < minGrowthRate G :=
  hasUniformExponentialGrowth_def G

/-- Every group of uniformly exponential growth has exponential word growth
(`Group.HasExponentialGrowth`). -/
theorem HasUniformExponentialGrowth.hasExponentialGrowth {G : Type*} [Group G]
    [h : HasUniformExponentialGrowth G] : Group.HasExponentialGrowth G :=
  Group.hasExponentialGrowth_iff.mpr
    ⟨h.toIsMulFG, fun _ hS ↦ h.one_lt_minGrowthRate.trans_le (minGrowthRate_le_growthRate hS)⟩

end GrowthRateDefinitions

/-! ### Minimal Growth Rate of Finitely Generated Free Groups -/

section FreeGroupMinGrowthRate

/-- Growth rate of the standard free generating set `FreeGroup.stdGenFinset α` equals
`2 * |α| - 1` for `1 ≤ Fintype.card α`. -/
theorem growthRate_stdGenFinset_eq {α : Type*} [Fintype α] (hα : 1 ≤ Fintype.card α) :
    Group.growthRate (FreeGroup.stdGenFinset α) = 2 * (Fintype.card α : ℝ) - 1 :=
  FreeGroup.growthRate_stdGenFinset hα

/-- Monotonicity of `Group.growthRate` under subset inclusion `S' ⊆ S` of finite subsets. -/
theorem growthRate_mono {G : Type*} [Group G] {S' S : Finset G} (hsub : S' ⊆ S) :
    Group.growthRate S' ≤ Group.growthRate S := by
  have hpow : (S' : Set G) ⊆ Group.symmUnit (S : Set G) ^ 1 := by
    rw [pow_one]
    exact (Finset.coe_subset.mpr hsub).trans (Group.subset_symmUnit (S : Set G))
  simpa using Group.growthRate_le_pow_of_subset_symmUnit_pow le_rfl hpow

private lemma image_symmUnit_pow_of_hom {G H : Type*} [Group G] [Group H]
    (f : G →* H) (S : Set G) (n : ℕ) :
    f '' (Group.symmUnit S ^ n) = Group.symmUnit (f '' S) ^ n := by
  rw [Set.image_pow]
  congr 1
  simp only [Group.symmUnit_def, Set.image_union, Set.image_inv, Set.image_singleton, map_one]

/-- Injective group homomorphisms preserve `Group.wordGrowth`. -/
theorem wordGrowth_image_of_injective {G H : Type*} [Group G] [Group H] [DecidableEq H]
    {f : G →* H} (hf : Function.Injective f) (S : Finset G) (n : ℕ) :
    Group.wordGrowth (S.image f) n = Group.wordGrowth S n := by
  classical
  rw [← Group.card_wordBall, ← Group.card_wordBall]
  have himg : Group.wordBall (S.image f) n = (Group.wordBall S n).image f := by
    apply Finset.coe_injective
    rw [Group.coe_wordBall, Finset.coe_image, Finset.coe_image, Group.coe_wordBall,
      image_symmUnit_pow_of_hom]
  rw [himg, Finset.card_image_of_injective _ hf]

/-- Injective group homomorphisms preserve `Group.growthRate`. -/
theorem growthRate_image_of_injective {G H : Type*} [Group G] [Group H] [DecidableEq H]
    {f : G →* H} (hf : Function.Injective f) (S : Finset G) :
    Group.growthRate (S.image f) = Group.growthRate S := by
  simp_rw [Group.growthRate_def, wordGrowth_image_of_injective hf]

/-- Multiplicative group isomorphisms preserve `Group.growthRate`. -/
theorem growthRate_mulEquiv {G H : Type*} [Group G] [Group H] [DecidableEq H]
    (e : G ≃* H) (S : Finset G) :
    Group.growthRate (S.image e) = Group.growthRate S :=
  growthRate_image_of_injective (f := e.toMonoidHom) e.injective S

private lemma span_ratAbelianizationElem_eq_top {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Submodule.span ℚ (Group.ratAbelianizationElem (1 : ℚ) '' (S : Set G)) = ⊤ := by
  let W := Submodule.span ℚ (Group.ratAbelianizationElem (1 : ℚ) '' (S : Set G))
  have hmem : ∀ g : G, Group.ratAbelianizationElem (1 : ℚ) g ∈ W := fun g ↦ by
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | one => simp [W]
    | mul x y _ _ ihx ihy =>
      rw [Group.ratAbelianizationElem_mul]
      exact W.add_mem ihx ihy
    | inv x _ ihx =>
      rw [Group.ratAbelianizationElem_inv]
      exact W.neg_mem ihx
  have htop : ∀ z : Group.RatAbelianization G, z ∈ W := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul q a =>
      obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of a
      have hq : q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g) =
          q • Group.ratAbelianizationElem (1 : ℚ) g := by
        rw [Group.smul_ratAbelianizationElem, mul_one, Group.ratAbelianizationElem_def]
      rw [hq]
      exact W.smul_mem q (hmem g)
    | add _ _ ihx ihy => exact W.add_mem ihx ihy
  exact eq_top_iff.mpr fun z _ ↦ htop z

/-- **Minimal growth rate of finitely generated free groups**:
`minGrowthRate (FreeGroup α) = 2 * |α| - 1` for `1 ≤ Fintype.card α`. -/
theorem minGrowthRate_freeGroup {α : Type*} [Fintype α] (hα : 1 ≤ Fintype.card α) :
    minGrowthRate (FreeGroup α) = 2 * (Fintype.card α : ℝ) - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · calc minGrowthRate (FreeGroup α)
        ≤ Group.growthRate (FreeGroup.stdGenFinset α) :=
          minGrowthRate_le_growthRate (FreeGroup.closure_stdGenFinset_eq_top α)
      _ = 2 * (Fintype.card α : ℝ) - 1 := FreeGroup.growthRate_stdGenFinset hα
  · rw [minGrowthRate_def]
    refine le_csInf ⟨Group.growthRate (FreeGroup.stdGenFinset α),
      FreeGroup.stdGenFinset α, FreeGroup.closure_stdGenFinset_eq_top α, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    let v : FreeGroup α → Group.RatAbelianization (FreeGroup α) :=
      Group.ratAbelianizationElem (1 : ℚ)
    obtain ⟨b, hb_sub, -, hb_span, hb_li⟩ :=
      exists_linearIndepOn_extension (linearIndepOn_empty ℚ v) (Set.empty_subset (S : Set _))
    let S' : Finset (FreeGroup α) := (S.finite_toSet.subset hb_sub).toFinset
    have hS'_coe : (S' : Set (FreeGroup α)) = b := Set.Finite.coe_toFinset _
    have hS'S : S' ⊆ S := by
      rw [← Finset.coe_subset, hS'_coe]
      exact hb_sub
    have hspan_S' : Submodule.span ℚ (Set.range fun s : S' ↦ v s.1) = ⊤ := by
      have himg_eq : (Set.range fun s : S' ↦ v s.1) = v '' b := by
        ext z
        simp [S']
      rw [himg_eq, ← span_ratAbelianizationElem_eq_top hS]
      exact le_antisymm (Submodule.span_mono (Set.image_mono hb_sub))
        (Submodule.span_le.mpr hb_span)
    have hli_S' : LinearIndependent ℚ (fun s : S' ↦ v s.1) := by
      change LinearIndepOn ℚ v (S' : Set (FreeGroup α))
      rw [hS'_coe]
      exact hb_li
    let basisS' : Module.Basis S' ℚ (Group.RatAbelianization (FreeGroup α)) :=
      Module.Basis.mk hli_S' hspan_S'.ge
    have hcard_S' : S'.card = Fintype.card α := by
      have hfinrank : Module.finrank ℚ (Group.RatAbelianization (FreeGroup α)) =
          Fintype.card α := by
        rw [Group.finrank_ratAbelianization_of_isFreeGroup, FreeGroup.rank_eq_card,
          Nat.card_eq_fintype_card]
      rw [← Fintype.card_coe S', ← Module.finrank_eq_card_basis basisS', hfinrank]
    let K : Subgroup (FreeGroup α) := Subgroup.closure (S' : Set (FreeGroup α))
    let φ : FreeGroup S' →* K :=
      FreeGroup.lift fun s : S' ↦ (⟨s.1, Subgroup.subset_closure s.2⟩ : K)
    have hφ_surj : Function.Surjective φ := fun k ↦ by
      have hk : (k : FreeGroup α) ∈ K := k.2
      have hex : ∀ x : FreeGroup α, x ∈ K → ∃ u : FreeGroup S', (φ u : FreeGroup α) = x := by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem s hs => exact ⟨FreeGroup.of ⟨s, hs⟩, by simp [φ]⟩
        | one => exact ⟨1, by simp⟩
        | mul x y _ _ ihx ihy =>
          obtain ⟨u₁, hu₁⟩ := ihx
          obtain ⟨u₂, hu₂⟩ := ihy
          exact ⟨u₁ * u₂, by simp [hu₁, hu₂]⟩
        | inv x _ ihx =>
          obtain ⟨u, hu⟩ := ihx
          exact ⟨u⁻¹, by simp [hu]⟩
      obtain ⟨u, hu⟩ := hex k.1 hk
      exact ⟨u, Subtype.ext hu⟩
    have hFG_K : Group.FG K := Group.fg_of_surjective hφ_surj
    have hsurj_ab : Function.Surjective (Group.ratAbelianizationMap K.subtype) := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan_S', Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact ⟨Group.ratAbelianizationElem 1 ⟨s.1, Subgroup.subset_closure s.2⟩, by simp [v]⟩
    have hle_rank : Fintype.card α ≤ Group.rank K := by
      have hfin := LinearMap.finrank_le_finrank_of_surjective hsurj_ab
      rwa [Group.finrank_ratAbelianization_of_isFreeGroup,
        Group.finrank_ratAbelianization_of_isFreeGroup, FreeGroup.rank_eq_card,
        Nat.card_eq_fintype_card] at hfin
    have hrank_le : Group.rank K ≤ S'.card := Subgroup.rank_closure_finset_le_card S'
    have hrank_K : Group.rank K = S'.card := le_antisymm hrank_le (hcard_S' ▸ hle_rank)
    have : Finite (IsFreeGroup.Generators K) := IsFreeGroup.finite_generators
    have hcard_gens : Nat.card (IsFreeGroup.Generators K) = Nat.card S' := by
      rw [← IsFreeGroup.rank_eq_card_generators K, hrank_K, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    obtain ⟨σ⟩ := Finite.card_eq.mp hcard_gens
    let ψ : FreeGroup S' →* FreeGroup S' :=
      (FreeGroup.freeGroupCongr σ).toMonoidHom.comp
        ((IsFreeGroup.toFreeGroup K).toMonoidHom.comp φ)
    have hψ_surj : Function.Surjective ψ :=
      (FreeGroup.freeGroupCongr σ).surjective.comp
        ((IsFreeGroup.toFreeGroup K).surjective.comp hφ_surj)
    have hψ_inj : Function.Injective ψ := Group.IsHopfian.injective_of_surjective hψ_surj
    have hφ_inj : Function.Injective φ := fun a b hab ↦ hψ_inj (by simp [ψ, hab])
    let e : FreeGroup S' ≃* K := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    let f : FreeGroup S' →* FreeGroup α := K.subtype.comp e.toMonoidHom
    have hf_inj : Function.Injective f := K.subtype_injective.comp e.injective
    have hf_of : ∀ s : S', f (FreeGroup.of s) = s.1 := fun s ↦ by
      change (φ (FreeGroup.of s) : FreeGroup α) = s.1
      simp [φ]
    have hf_img : (FreeGroup.stdGenFinset S').image f = S' := by
      ext x
      simp only [Finset.mem_image, FreeGroup.mem_stdGenFinset_iff]
      refine ⟨?_, fun hx ↦ ⟨FreeGroup.of ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hf_of ⟨x, hx⟩⟩⟩
      · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
        rw [hf_of s]
        exact s.2
    have hS'_pos : 1 ≤ Fintype.card S' := by rwa [Fintype.card_coe, hcard_S']
    calc 2 * (Fintype.card α : ℝ) - 1
        = 2 * (Fintype.card S' : ℝ) - 1 := by rw [Fintype.card_coe, hcard_S']
      _ = Group.growthRate (FreeGroup.stdGenFinset S') :=
          (FreeGroup.growthRate_stdGenFinset hS'_pos).symm
      _ = Group.growthRate ((FreeGroup.stdGenFinset S').image f) :=
          (growthRate_image_of_injective hf_inj (FreeGroup.stdGenFinset S')).symm
      _ = Group.growthRate S' := by rw [hf_img]
      _ ≤ Group.growthRate S := growthRate_mono hS'S

/-- Every non-abelian finitely generated free group (`[Finite α] [Nontrivial α]`) has uniformly
exponential growth (`HasUniformExponentialGrowth`). -/
instance instHasUniformExponentialGrowthFreeGroup {α : Type*} [Finite α] [Nontrivial α] :
    HasUniformExponentialGrowth (FreeGroup α) := by
  let _ : Fintype α := Fintype.ofFinite α
  have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial α›
  refine hasUniformExponentialGrowth_iff.mpr ⟨inferInstance, ?_⟩
  rw [minGrowthRate_freeGroup (by omega)]
  have hcard : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast h2
  linarith

/-- Any free group `FreeGroup α` with `2 ≤ Fintype.card α` has uniformly exponential growth. -/
theorem hasUniformExponentialGrowth_freeGroup {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) : HasUniformExponentialGrowth (FreeGroup α) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact inferInstance

end FreeGroupMinGrowthRate

/-! ### Rough-Isometry Invariance of Exponential Growth Rate -/

section RoughIsometryInvariance

private lemma growthRate_le_of_isRoughIsometricEmbedding {G H : Type*} [Group G] [Group H]
    {S_G : Finset G} {S_H : Finset H}
    (hSG : Subgroup.closure (S_G : Set G) = ⊤) (hSH : Subgroup.closure (S_H : Set H) = ⊤)
    {ε : ℝ} {η : Group.WithWordDist (S_G : Set G) → Group.WithWordDist (S_H : Set H)}
    (hη : @Metric.IsRoughIsometricEmbedding (Group.WithWordDist (S_G : Set G))
      (Group.WithWordDist (S_H : Set H))
      (Group.metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hSH).toPseudoMetricSpace ε η) :
    Group.growthRate S_G ≤ Group.growthRate S_H := by
  classical
  have : Fact (Subgroup.closure (S_G : Set G) = ⊤) := ⟨hSG⟩
  have : Fact (Subgroup.closure (S_H : Set H) = ⊤) := ⟨hSH⟩
  let m : ℕ := Nat.ceil ε
  let f : G → H := fun x ↦ (η (.ofGroup 1)).toGroup⁻¹ * (η (.ofGroup x)).toGroup
  have hmaps : ∀ r : ℕ, ∀ x ∈ Group.wordBall S_G r, f x ∈ Group.wordBall S_H (r + m) := by
    intro r x hx
    rw [Group.mem_wordBall_iff] at hx ⊢
    refine ⟨hSH ▸ Subgroup.mem_top _, ?_⟩
    have hup := hη.dist_le (Group.WithWordDist.ofGroup (A := (S_G : Set G)) 1)
      (Group.WithWordDist.ofGroup (A := (S_G : Set G)) x)
    simp only [Group.dist_withWordDist, Group.wordDist_def, inv_one, one_mul] at hup
    change (Group.wordLength (S_H : Set H) (f x) : ℝ) ≤
      (Group.wordLength (S_G : Set G) x : ℝ) + ε at hup
    have hle : (Group.wordLength (S_H : Set H) (f x) : ℝ) ≤ ((r + m : ℕ) : ℝ) := by
      push_cast
      have hxr : (Group.wordLength (S_G : Set G) x : ℝ) ≤ r := Nat.cast_le.mpr hx.2
      linarith [Nat.le_ceil ε]
    exact Nat.cast_le.mp hle
  have hfiber : ∀ x₁ x₂ : G, f x₁ = f x₂ → x₁⁻¹ * x₂ ∈ Group.wordBall S_G m := by
    intro x₁ x₂ hfx
    have hη_eq : η (.ofGroup x₁) = η (.ofGroup x₂) :=
      Group.WithWordDist.ext (mul_left_cancel hfx)
    have hlo := hη.le_dist (Group.WithWordDist.ofGroup (A := (S_G : Set G)) x₁)
      (Group.WithWordDist.ofGroup (A := (S_G : Set G)) x₂)
    rw [hη_eq, dist_self, Group.dist_withWordDist, Group.wordDist_def] at hlo
    have hle : (Group.wordLength (S_G : Set G) (x₁⁻¹ * x₂) : ℝ) ≤ (m : ℝ) := by
      linarith [Nat.le_ceil ε]
    exact Group.mem_wordBall_iff.mpr ⟨hSG ▸ Subgroup.mem_top _, Nat.cast_le.mp hle⟩
  have hbound : ∀ r : ℕ,
      Group.wordGrowth S_G r ≤
        Group.wordGrowth S_H r * (Group.wordGrowth S_H m * Group.wordGrowth S_G m) := by
    intro r
    rw [← Group.card_wordBall, ← Group.card_wordBall, ← Group.card_wordBall,
      ← Group.card_wordBall]
    have hfib_card : ∀ y ∈ Group.wordBall S_H (r + m),
        ((Group.wordBall S_G r).filter (fun x ↦ f x = y)).card ≤
          (Group.wordBall S_G m).card := by
      intro y _
      set fib := (Group.wordBall S_G r).filter (fun x ↦ f x = y)
      rcases fib.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · have hx₀_eq : f x₀ = y := (Finset.mem_filter.mp hx₀).2
        have hinj : Function.Injective (fun x : G ↦ x₀⁻¹ * x) := mul_right_injective x₀⁻¹
        rw [← Finset.card_image_of_injective fib hinj]
        refine Finset.card_le_card fun z hz ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hfiber x₀ x (hx₀_eq.trans (Finset.mem_filter.mp hx).2.symm)
    have hsum : (Group.wordBall S_G r).card ≤
        (Group.wordBall S_H (r + m)).card * (Group.wordBall S_G m).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := Group.wordBall S_G r)
        (t := Group.wordBall S_H (r + m)) (hmaps r)]
      calc ∑ y ∈ Group.wordBall S_H (r + m),
              ((Group.wordBall S_G r).filter (fun x ↦ f x = y)).card
          ≤ ∑ _y ∈ Group.wordBall S_H (r + m), (Group.wordBall S_G m).card :=
            Finset.sum_le_sum hfib_card
        _ = (Group.wordBall S_H (r + m)).card * (Group.wordBall S_G m).card := by
            simp [smul_eq_mul]
    have hadd : (Group.wordBall S_H (r + m)).card ≤
        (Group.wordBall S_H r).card * (Group.wordBall S_H m).card := by
      simpa only [Group.card_wordBall] using Group.wordGrowth_add_le S_H r m
    calc (Group.wordBall S_G r).card
        ≤ (Group.wordBall S_H (r + m)).card * (Group.wordBall S_G m).card := hsum
      _ ≤ ((Group.wordBall S_H r).card * (Group.wordBall S_H m).card) *
            (Group.wordBall S_G m).card :=
          Nat.mul_le_mul_right _ hadd
      _ = (Group.wordBall S_H r).card *
            ((Group.wordBall S_H m).card * (Group.wordBall S_G m).card) := mul_assoc _ _ _
  let C : ℕ := Group.wordGrowth S_H m * Group.wordGrowth S_G m
  have hC_pos : (0 : ℝ) < (C : ℝ) := by
    have h1 : 1 ≤ Group.wordGrowth S_H m := Group.one_le_wordGrowth S_H m
    have h2 : 1 ≤ Group.wordGrowth S_G m := Group.one_le_wordGrowth S_G m
    exact_mod_cast Nat.mul_pos h1 h2
  have htend_C : Tendsto (fun r : ℕ ↦ (C : ℝ) ^ (r : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    have hcont : Tendsto (fun x : ℝ ↦ (C : ℝ) ^ x) (𝓝 0) (𝓝 1) := by
      simpa using (Real.continuousAt_const_rpow (a := (C : ℝ)) (b := 0) hC_pos.ne').tendsto
    exact hcont.comp tendsto_inv_atTop_nhds_zero_nat
  have htend_prod :
      Tendsto (fun r : ℕ ↦
        (Group.wordGrowth S_H r : ℝ) ^ (r : ℝ)⁻¹ * ((C : ℝ) ^ (r : ℝ)⁻¹))
      Filter.atTop (𝓝 (Group.growthRate S_H)) := by
    simpa only [mul_one] using (Group.tendsto_wordGrowth_rpow_inv S_H).mul htend_C
  refine le_of_tendsto_of_tendsto (Group.tendsto_wordGrowth_rpow_inv S_G) htend_prod ?_
  filter_upwards [eventually_ge_atTop 1] with r _
  calc (Group.wordGrowth S_G r : ℝ) ^ (r : ℝ)⁻¹
      ≤ ((Group.wordGrowth S_H r * C : ℕ) : ℝ) ^ (r : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hbound r)
          (inv_nonneg.mpr (Nat.cast_nonneg r))
    _ = (Group.wordGrowth S_H r : ℝ) ^ (r : ℝ)⁻¹ * (C : ℝ) ^ (r : ℝ)⁻¹ := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- **Rough-isometry invariance of exponential growth rate** (generalized form without
assuming uniform exponential growth): if `η` is an `ε`-rough isometry between the Cayley
word-metric spaces of `(G, S_G)` and `(H, S_H)`, then
`Group.growthRate S_G = Group.growthRate S_H`. -/
theorem growthRate_eq_of_isRoughIsometry {G H : Type*} [Group G] [Group H]
    {S_G : Finset G} {S_H : Finset H}
    (hSG : Subgroup.closure (S_G : Set G) = ⊤) (hSH : Subgroup.closure (S_H : Set H) = ⊤)
    {ε : ℝ} {η : Group.WithWordDist (S_G : Set G) → Group.WithWordDist (S_H : Set H)}
    (hη : @IsRoughIsometry (Group.WithWordDist (S_G : Set G)) (Group.WithWordDist (S_H : Set H))
      (Group.metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hSH).toPseudoMetricSpace ε η) :
    Group.growthRate S_G = Group.growthRate S_H := by
  have : Fact (Subgroup.closure (S_G : Set G) = ⊤) := ⟨hSG⟩
  have : Fact (Subgroup.closure (S_H : Set H) = ⊤) := ⟨hSH⟩
  obtain ⟨η', hpair⟩ := isRoughIsometry_iff.mp hη
  have hη_ri : @IsRoughIsometry (Group.WithWordDist (S_G : Set G))
      (Group.WithWordDist (S_H : Set H))
      (Group.metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hSH).toPseudoMetricSpace ε η :=
    isRoughIsometry_iff.mpr ⟨η', hpair⟩
  have hη'_ri : @IsRoughIsometry (Group.WithWordDist (S_H : Set H))
      (Group.WithWordDist (S_G : Set G))
      (Group.metricSpaceWithWordDist hSH).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hSG).toPseudoMetricSpace ε η' :=
    isRoughIsometry_iff.mpr ⟨η, hpair.symm⟩
  exact le_antisymm
    (growthRate_le_of_isRoughIsometricEmbedding hSG hSH hη_ri.isRoughIsometricEmbedding)
    (growthRate_le_of_isRoughIsometricEmbedding hSH hSG hη'_ri.isRoughIsometricEmbedding)

/-- **Rough-isometry invariance of exponential growth rate** (paper statement with
`HasUniformExponentialGrowth` hypotheses). -/
@[nolint unusedArguments]
theorem growthRate_eq_of_isRoughIsometry_of_uniformExponentialGrowth {G H : Type*}
    [Group G] [Group H] [HasUniformExponentialGrowth G] [HasUniformExponentialGrowth H]
    {S_G : Finset G} {S_H : Finset H}
    (hSG : Subgroup.closure (S_G : Set G) = ⊤) (hSH : Subgroup.closure (S_H : Set H) = ⊤)
    {ε : ℝ} {η : Group.WithWordDist (S_G : Set G) → Group.WithWordDist (S_H : Set H)}
    (hη : @IsRoughIsometry (Group.WithWordDist (S_G : Set G)) (Group.WithWordDist (S_H : Set H))
      (Group.metricSpaceWithWordDist hSG).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hSH).toPseudoMetricSpace ε η) :
    Group.growthRate S_G = Group.growthRate S_H :=
  growthRate_eq_of_isRoughIsometry hSG hSH hη

end RoughIsometryInvariance

/-! ### Free Groups: Commensurability vs. Rough Isometry -/

section FreeGroupExample

private noncomputable def mulEquivFreeGroupOfRank {K : Type*} [Group K] [IsFreeGroup K]
    [Group.FG K] {n : ℕ} (hrank : Group.rank K = n) : K ≃* FreeGroup (Fin n) := by
  have : Finite (IsFreeGroup.Generators K) := IsFreeGroup.finite_generators
  have hcard : Nat.card (IsFreeGroup.Generators K) = Nat.card (Fin n) := by
    rw [← IsFreeGroup.rank_eq_card_generators K, hrank, Nat.card_fin]
  let σ : IsFreeGroup.Generators K ≃ Fin n := (Finite.card_eq.mp hcard).some
  exact (IsFreeGroup.toFreeGroup K).trans (FreeGroup.freeGroupCongr σ)

/-- The free groups `F₂` and `F₄` are commensurable (since `Group.f2ModThreeKer` has index `3`
and rank `4` in `FreeGroup (Fin 2)`). -/
theorem areCommensurable_freeGroup_finTwo_finFour :
    AreCommensurable (FreeGroup (Fin 2)) (FreeGroup (Fin 4)) := by
  have hFG : Group.FG Group.f2ModThreeKer :=
    (fg_iff_fg_of_finiteIndex Group.f2ModThreeKer).mp inferInstance
  let e : Group.f2ModThreeKer ≃* FreeGroup (Fin 4) :=
    mulEquivFreeGroupOfRank Group.rank_f2ModThreeKer
  refine areCommensurable_iff_isAbstractlyCommensurable.mpr
    (isAbstractlyCommensurable_iff.mpr
      ⟨Group.f2ModThreeKer, ⊤, inferInstance, inferInstance,
        ⟨e.trans Subgroup.topEquiv.symm⟩⟩)

/-- The standard Cayley graph of `F₂` is not roughly isometric to any Cayley graph of `F₄`,
since `ω(F₂, S₂) = 3 < 7 = ω(F₄) ≤ ω(F₄, S₄)`. -/
theorem not_isRoughlyIsometric_stdGenFinset_finTwo_finFour
    (S₄ : Finset (FreeGroup (Fin 4)))
    (hS₄ : Subgroup.closure (S₄ : Set (FreeGroup (Fin 4))) = ⊤) :
    ¬ @IsRoughlyIsometric
      (Group.WithWordDist (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))))
      (Group.WithWordDist (S₄ : Set (FreeGroup (Fin 4))))
      (Group.metricSpaceWithWordDist
        (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hS₄).toPseudoMetricSpace := by
  intro h
  have : Fact (Subgroup.closure
      (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) = ⊤) :=
    ⟨FreeGroup.closure_stdGenFinset_eq_top (Fin 2)⟩
  have : Fact (Subgroup.closure (S₄ : Set (FreeGroup (Fin 4))) = ⊤) := ⟨hS₄⟩
  obtain ⟨ε, η, hη⟩ := isRoughlyIsometric_iff.mp h
  have heq := growthRate_eq_of_isRoughIsometry (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
    hS₄ hη
  have h2 : Group.growthRate (FreeGroup.stdGenFinset (Fin 2)) = 3 := by
    rw [FreeGroup.growthRate_stdGenFinset (by simp), Fintype.card_fin]
    norm_num
  have h4 : (7 : ℝ) ≤ Group.growthRate S₄ := by
    have hm : minGrowthRate (FreeGroup (Fin 4)) = 7 := by
      rw [minGrowthRate_freeGroup (by simp), Fintype.card_fin]
      norm_num
    exact hm ▸ minGrowthRate_le_growthRate hS₄
  linarith

/-- The free groups `F₂` and `F₃` are commensurable (since `FreeGroup.evenLengthSubgroup (Fin 2)`
has index `2` and rank `3` in `FreeGroup (Fin 2)`). -/
theorem areCommensurable_freeGroup_finTwo_finThree :
    AreCommensurable (FreeGroup (Fin 2)) (FreeGroup (Fin 3)) := by
  have hFG : Group.FG (FreeGroup.evenLengthSubgroup (Fin 2)) :=
    (fg_iff_fg_of_finiteIndex (FreeGroup.evenLengthSubgroup (Fin 2))).mp inferInstance
  let e : FreeGroup.evenLengthSubgroup (Fin 2) ≃* FreeGroup (Fin 3) :=
    mulEquivFreeGroupOfRank FreeGroup.rank_evenLengthSubgroup_finTwo
  refine areCommensurable_iff_isAbstractlyCommensurable.mpr
    (isAbstractlyCommensurable_iff.mpr
      ⟨FreeGroup.evenLengthSubgroup (Fin 2), ⊤, inferInstance, inferInstance,
        ⟨e.trans Subgroup.topEquiv.symm⟩⟩)

/-- The standard Cayley graph of `F₂` is not roughly isometric to any Cayley graph of `F₃`,
since `ω(F₂, S₂) = 3 < 5 = ω(F₃) ≤ ω(F₃, S₃)`. -/
theorem not_isRoughlyIsometric_stdGenFinset_finTwo_finThree
    (S₃ : Finset (FreeGroup (Fin 3)))
    (hS₃ : Subgroup.closure (S₃ : Set (FreeGroup (Fin 3))) = ⊤) :
    ¬ @IsRoughlyIsometric
      (Group.WithWordDist (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))))
      (Group.WithWordDist (S₃ : Set (FreeGroup (Fin 3))))
      (Group.metricSpaceWithWordDist
        (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))).toPseudoMetricSpace
      (Group.metricSpaceWithWordDist hS₃).toPseudoMetricSpace := by
  intro h
  have : Fact (Subgroup.closure
      (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) = ⊤) :=
    ⟨FreeGroup.closure_stdGenFinset_eq_top (Fin 2)⟩
  have : Fact (Subgroup.closure (S₃ : Set (FreeGroup (Fin 3))) = ⊤) := ⟨hS₃⟩
  obtain ⟨ε, η, hη⟩ := isRoughlyIsometric_iff.mp h
  have heq := growthRate_eq_of_isRoughIsometry (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
    hS₃ hη
  have h2 : Group.growthRate (FreeGroup.stdGenFinset (Fin 2)) = 3 := by
    rw [FreeGroup.growthRate_stdGenFinset (by simp), Fintype.card_fin]
    norm_num
  have h3 : (5 : ℝ) ≤ Group.growthRate S₃ := by
    have hm : minGrowthRate (FreeGroup (Fin 3)) = 5 := by
      rw [minGrowthRate_freeGroup (by simp), Fintype.card_fin]
      norm_num
    exact hm ▸ minGrowthRate_le_growthRate hS₃
  linarith

private lemma mem_evenLengthSubgroup_iff {α : Type*} [DecidableEq α] (g : FreeGroup α) :
    g ∈ FreeGroup.evenLengthSubgroup α ↔ Even g.toWord.length := by
  let φ : FreeGroup α →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hφ_mk : ∀ L : List (α × Bool),
      φ (FreeGroup.mk L) = Multiplicative.ofAdd (L.length : ZMod 2) := by
    intro L
    induction L with
    | nil => simp [φ]
    | cons p L ih =>
      rw [show FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L by rfl,
        map_mul, ih]
      have hp : φ (FreeGroup.mk [p]) = Multiplicative.ofAdd (1 : ZMod 2) := by
        rcases p with ⟨a, b⟩
        cases b
        · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
          rw [hinv, map_inv]
          have ha : φ (FreeGroup.of a) = Multiplicative.ofAdd (1 : ZMod 2) := by simp [φ]
          rw [ha]
          decide
        · have hof : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
          rw [hof]
          simp [φ]
      rw [hp, ← ofAdd_add]
      simp [List.length_cons, Nat.cast_add, add_comm]
  have hφ_g : φ g = Multiplicative.ofAdd (g.toWord.length : ZMod 2) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
    exact hφ_mk g.toWord
  rw [FreeGroup.evenLengthSubgroup_def, MonoidHom.mem_ker]
  change φ g = 1 ↔ Even g.toWord.length
  rw [hφ_g, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma wordLength_wordBall_two_eq {α : Type*} [Fintype α] [DecidableEq α]
    (g : FreeGroup α) :
    Group.wordLength (Group.wordBall (FreeGroup.stdGenFinset α) 2 : Set (FreeGroup α)) g =
      (Group.wordLength (FreeGroup.stdGenFinset α : Set (FreeGroup α)) g + 1) / 2 := by
  let S₀ := FreeGroup.stdGenFinset α
  let S' := Group.wordBall S₀ 2
  have hsymm_S' : Group.symmUnitFinset S' = S' := by
    apply Finset.coe_injective
    ext x
    simp only [Group.coe_symmUnitFinset, Group.mem_symmUnit_iff, Finset.mem_coe,
      Group.mem_wordBall_iff, S']
    rw [Group.wordLength_inv, FreeGroup.closure_stdGenFinset_eq_top]
    refine ⟨?_, Or.inl⟩
    rintro (h | h | rfl)
    · exact h
    · exact h
    · exact ⟨Subgroup.mem_top _, by simp⟩
  have hball_S' : ∀ k : ℕ, Group.wordBall S' k = Group.wordBall S₀ (2 * k) := by
    intro k
    calc Group.wordBall S' k
        = Group.symmUnitFinset S' ^ k := Group.wordBall_def S' k
      _ = S' ^ k := by rw [hsymm_S']
      _ = (Group.symmUnitFinset S₀ ^ 2) ^ k := by rw [← Group.wordBall_def S₀ 2]
      _ = Group.symmUnitFinset S₀ ^ (2 * k) := by rw [← pow_mul]
      _ = Group.wordBall S₀ (2 * k) := (Group.wordBall_def S₀ (2 * k)).symm
  have hle_iff : ∀ k : ℕ,
      Group.wordLength (S' : Set (FreeGroup α)) g ≤ k ↔
        (Group.wordLength (S₀ : Set (FreeGroup α)) g + 1) / 2 ≤ k := by
    intro k
    have hmem : Group.wordLength (S' : Set (FreeGroup α)) g ≤ k ↔ g ∈ Group.wordBall S' k := by
      have hcl : Subgroup.closure (S' : Set (FreeGroup α)) = ⊤ := by
        rw [eq_top_iff, ← FreeGroup.closure_stdGenFinset_eq_top α]
        refine Subgroup.closure_mono fun x hx ↦ ?_
        exact Finset.mem_coe.mpr (Group.wordBall_mono (by decide : 1 ≤ 2)
          (by simpa [S₀] using Group.subset_symmUnitFinset S₀ (Finset.mem_coe.mp hx)))
      simp [Group.mem_wordBall_iff, hcl]
    rw [hmem, hball_S' k, Group.mem_wordBall_iff, FreeGroup.closure_stdGenFinset_eq_top]
    simp only [Subgroup.mem_top, true_and]
    omega
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

/-- Positive sibling to Example `EXA_free_groups_roughly_isometric` (`F₃` inside `F₂`):
taking `S₂' := B_{S₂}(2)` as the finite generating set of `F₂` and pulling back `H₂ ∩ S₂'` along
an isomorphism `FreeGroup (Fin 3) ≃* H₂` (for `H₂ := FreeGroup.evenLengthSubgroup (Fin 2)`) yields
a finite generating set `S₃` of `F₃` such that `WithWordDist S₃` and `WithWordDist S₂'` admit a
`1`-rough isometry. -/
theorem exists_isRoughIsometry_one_freeGroup_finThree_finTwo :
    ∃ (S₃ : Finset (FreeGroup (Fin 3)))
      (hS₃ : Subgroup.closure (S₃ : Set (FreeGroup (Fin 3))) = ⊤)
      (S₂' : Finset (FreeGroup (Fin 2)))
      (hS₂' : Subgroup.closure (S₂' : Set (FreeGroup (Fin 2))) = ⊤)
      (η : Group.WithWordDist (S₃ : Set (FreeGroup (Fin 3))) →
        Group.WithWordDist (S₂' : Set (FreeGroup (Fin 2)))),
      @IsRoughIsometry (Group.WithWordDist (S₃ : Set (FreeGroup (Fin 3))))
        (Group.WithWordDist (S₂' : Set (FreeGroup (Fin 2))))
        (Group.metricSpaceWithWordDist hS₃).toPseudoMetricSpace
        (Group.metricSpaceWithWordDist hS₂').toPseudoMetricSpace 1 η := by
  classical
  let H₂ := FreeGroup.evenLengthSubgroup (Fin 2)
  have hFG_H₂ : Group.FG H₂ := (fg_iff_fg_of_finiteIndex H₂).mp inferInstance
  let e : H₂ ≃* FreeGroup (Fin 3) :=
    mulEquivFreeGroupOfRank FreeGroup.rank_evenLengthSubgroup_finTwo
  let ι : FreeGroup (Fin 3) →* FreeGroup (Fin 2) := H₂.subtype.comp e.symm.toMonoidHom
  let S₂' : Finset (FreeGroup (Fin 2)) := Group.wordBall (FreeGroup.stdGenFinset (Fin 2)) 2
  have hS₂' : Subgroup.closure (S₂' : Set (FreeGroup (Fin 2))) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_stdGenFinset_eq_top (Fin 2)]
    refine Subgroup.closure_mono fun x hx ↦ Finset.mem_coe.mpr ?_
    exact Group.wordBall_mono (by decide : 1 ≤ 2)
      (by simpa [Group.wordBall_one] using
        Group.subset_symmUnitFinset (FreeGroup.stdGenFinset (Fin 2)) (Finset.mem_coe.mp hx))
  let S₃ : Finset (FreeGroup (Fin 3)) :=
    (S₂'.attach.filter fun x ↦ x.1 ∈ H₂).image
      (fun x ↦ if hx : x.1 ∈ H₂ then e ⟨x.1, hx⟩ else 1)
  have hS₃_mem : ∀ y : FreeGroup (Fin 3), y ∈ S₃ ↔ ι y ∈ S₂' := by
    intro y
    simp only [S₃, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hgS₂', hgH₂, rfl⟩
      simp [hgH₂, ι, hgS₂']
    · intro hy
      have hy_H₂ : ι y ∈ H₂ := (e.symm y).2
      refine ⟨ι y, hy, hy_H₂, ?_⟩
      simp [ι]
  have heven_to_S₃ : ∀ (m : ℕ) (h : H₂),
      Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) h.1 = 2 * m →
      e h ∈ Group.symmUnit (S₃ : Set (FreeGroup (Fin 3))) ^ m := by
    intro m
    induction m with
    | zero =>
      intro h hh
      have h0 : Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) h.1 =
          0 := by simpa only [mul_zero] using hh
      have h1 : h.1 = 1 :=
        (Group.wordLength_eq_zero_iff (FreeGroup.closure_stdGenFinset_eq_top (Fin 2) ▸
          Subgroup.mem_top _)).mp h0
      have hheq : h = 1 := Subtype.ext h1
      rw [hheq, map_one, pow_zero]
      exact Set.mem_one.mpr rfl
    | succ m ih =>
      intro h hh
      have hmem_mon : h.1 ∈ Submonoid.closure
          (Group.symmUnit (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2)))) := by
        rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure,
          FreeGroup.closure_stdGenFinset_eq_top]
        trivial
      obtain ⟨w, hw, hw_len⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem_mon
      rw [← Group.wordLength_def, hh] at hw_len
      rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩
      · simp at hw_len
      · simp at hw_len
        omega
      · have hw'_len : w'.length = 2 * m := by
          simp only [List.length_cons] at hw_len
          omega
        have ha_ne : a ≠ 1 := by
          intro ha1
          have hw1 : Monoid.IsWordOver
              (Group.symmUnit (FreeGroup.stdGenFinset (Fin 2) : Set _)) (b :: w') h.1 :=
            ⟨fun c hc ↦ hw.1 c (List.mem_cons_of_mem a hc),
              by simpa [ha1] using hw.2⟩
          have hle := Monoid.setWordLength_le_length hw1
          rw [← Group.wordLength_def, hh, List.length_cons, hw'_len] at hle
          omega
        have hb_ne : b ≠ 1 := by
          intro hb1
          have hw1 : Monoid.IsWordOver
              (Group.symmUnit (FreeGroup.stdGenFinset (Fin 2) : Set _)) (a :: w') h.1 :=
            ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ hw.1 a List.mem_cons_self)
                (fun hcw ↦ hw.1 c (List.mem_cons_of_mem a (List.mem_cons_of_mem b hcw))),
              by simpa [hb1, List.prod_cons] using hw.2⟩
          have hle := Monoid.setWordLength_le_length hw1
          rw [← Group.wordLength_def, hh, List.length_cons, hw'_len] at hle
          omega
        let φ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
          FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 2)
        have hφ_gen : ∀ c ∈ Group.symmUnit
            (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))),
            c ≠ 1 → φ c = Multiplicative.ofAdd (1 : ZMod 2) := by
          intro c hc hc1
          rcases Group.mem_symmUnit_iff.mp hc with hcS | hcinv | rfl
          · obtain ⟨i, rfl⟩ := FreeGroup.mem_stdGenFinset_iff.mp (Finset.mem_coe.mp hcS)
            simp [φ]
          · obtain ⟨i, hci⟩ := FreeGroup.mem_stdGenFinset_iff.mp (Finset.mem_coe.mp hcinv)
            have hc_eq : c = (FreeGroup.of i)⁻¹ := inv_eq_iff_eq_inv.mp hci.symm
            rw [hc_eq, map_inv]
            have hi : φ (FreeGroup.of i) = Multiplicative.ofAdd (1 : ZMod 2) := by simp [φ]
            rw [hi]
            decide
          · exact (hc1 rfl).elim
        have ha_mem := hw.1 a List.mem_cons_self
        have hb_mem := hw.1 b (List.mem_cons_of_mem a List.mem_cons_self)
        have hab_H₂ : a * b ∈ H₂ := by
          change a * b ∈ FreeGroup.evenLengthSubgroup (Fin 2)
          rw [FreeGroup.evenLengthSubgroup_def, MonoidHom.mem_ker]
          change φ (a * b) = 1
          rw [map_mul, hφ_gen a ha_mem ha_ne, hφ_gen b hb_mem hb_ne, ← ofAdd_add]
          decide
        have hab_S₂' : a * b ∈ S₂' := by
          rw [← Finset.mem_coe, Group.coe_wordBall, pow_two]
          exact Set.mul_mem_mul ha_mem hb_mem
        have hab_S₃ : e ⟨a * b, hab_H₂⟩ ∈ S₃ :=
          (hS₃_mem _).mpr (by simpa [ι] using hab_S₂')
        have hw'_H₂ : w'.prod ∈ H₂ := by
          have hprod : a * b * w'.prod = h.1 := by simpa [List.prod_cons, mul_assoc] using hw.2
          have hinv : w'.prod = (a * b)⁻¹ * h.1 := by rw [← hprod, inv_mul_cancel_left]
          rw [hinv]
          exact H₂.mul_mem (H₂.inv_mem hab_H₂) h.2
        have hw'_len_eq :
            Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2)))
              w'.prod = 2 * m := by
          have hle_w' : Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) w'.prod ≤
              2 * m :=
            hw'_len ▸ Monoid.setWordLength_le_length
              ⟨fun c hc ↦ hw.1 c (List.mem_cons_of_mem a (List.mem_cons_of_mem b hc)), rfl⟩
          have htri : Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) h.1 ≤
              Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) (a * b) +
                Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) w'.prod := by
            have hprod : h.1 = a * b * w'.prod := by
              simpa [List.prod_cons, mul_assoc] using hw.2.symm
            rw [hprod]
            exact Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2)) _ _
          have hab_le : Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) (a * b) ≤ 2 :=
            (Group.mem_wordBall_iff.mp hab_S₂').2
          omega
        have hh_split : h = ⟨a * b, hab_H₂⟩ * ⟨w'.prod, hw'_H₂⟩ :=
          Subtype.ext (by simpa [List.prod_cons, mul_assoc] using hw.2.symm)
        rw [hh_split, map_mul, pow_succ']
        refine Set.mul_mem_mul ?_ (ih ⟨w'.prod, hw'_H₂⟩ hw'_len_eq)
        exact Group.subset_symmUnit (S₃ : Set (FreeGroup (Fin 3))) (Finset.mem_coe.mpr hab_S₃)
  have hS₃ : Subgroup.closure (S₃ : Set (FreeGroup (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy_even :
        Even (Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2)))
          (ι y)) := by
      rw [FreeGroup.wordLength_stdGenFinset]
      exact (mem_evenLengthSubgroup_iff (ι y)).mp (e.symm y).2
    obtain ⟨m, hm⟩ := hy_even
    have hm2 :
        Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) (ι y) =
          2 * m := by omega
    have hpow := heven_to_S₃ m (e.symm y) hm2
    rw [e.apply_symm_apply] at hpow
    exact Group.mem_closure_iff_exists_mem_symmUnit_pow.mpr ⟨m, hpow⟩
  have hlen_eq : ∀ y : FreeGroup (Fin 3),
      Group.wordLength (S₃ : Set (FreeGroup (Fin 3))) y =
        Group.wordLength (S₂' : Set (FreeGroup (Fin 2))) (ι y) := by
    intro y
    refine le_antisymm ?_ ?_
    · rw [show S₂' = Group.wordBall (FreeGroup.stdGenFinset (Fin 2)) 2 from rfl,
        wordLength_wordBall_two_eq]
      have hy_even :
          Even (Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2)))
            (ι y)) := by
        rw [FreeGroup.wordLength_stdGenFinset]
        exact (mem_evenLengthSubgroup_iff (ι y)).mp (e.symm y).2
      obtain ⟨m, hm⟩ := hy_even
      have hm2 :
          Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) (ι y) =
            2 * m := by omega
      have hpow := heven_to_S₃ m (e.symm y) hm2
      rw [e.apply_symm_apply] at hpow
      have hle_m := Group.wordLength_le_of_mem_symmUnit_pow hpow
      omega
    · refine wordLength_map_le_of_image_subset hS₃ ι ?_ y
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.mem_coe.mpr ((hS₃_mem x).mp (Finset.mem_coe.mp hx))
  have : Fact (Subgroup.closure (S₃ : Set (FreeGroup (Fin 3))) = ⊤) := ⟨hS₃⟩
  have : Fact (Subgroup.closure (S₂' : Set (FreeGroup (Fin 2))) = ⊤) := ⟨hS₂'⟩
  let η : Group.WithWordDist (S₃ : Set (FreeGroup (Fin 3))) →
      Group.WithWordDist (S₂' : Set (FreeGroup (Fin 2))) :=
    fun x ↦ Group.WithWordDist.ofGroup (ι x.toGroup)
  let φ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hmem_H₂_iff : ∀ g : FreeGroup (Fin 2), g ∈ H₂ ↔ φ g = 1 := fun g ↦ by
    change g ∈ FreeGroup.evenLengthSubgroup (Fin 2) ↔ _
    rw [FreeGroup.evenLengthSubgroup_def, MonoidHom.mem_ker]
  have hnot_eq : ∀ g : FreeGroup (Fin 2), g ∉ H₂ → φ g = Multiplicative.ofAdd (1 : ZMod 2) := by
    intro g hg
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hne0 : Multiplicative.toAdd (φ g) ≠ 0 := fun h0 ↦
      hg ((hmem_H₂_iff g).mpr (Multiplicative.toAdd.injective h0))
    exact Multiplicative.toAdd.injective ((hz2 _).resolve_left hne0)
  have hmul_inv_mem : ∀ g : FreeGroup (Fin 2), g ∉ H₂ → g * (FreeGroup.of 0)⁻¹ ∈ H₂ := by
    intro g hg
    rw [hmem_H₂_iff, map_mul, map_inv, hnot_eq g hg]
    have h01 : φ (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ZMod 2) := by simp [φ]
    rw [h01]
    decide
  let p : FreeGroup (Fin 2) → H₂ := fun g ↦
    if hg : g ∈ H₂ then ⟨g, hg⟩ else ⟨g * (FreeGroup.of 0)⁻¹, hmul_inv_mem g hg⟩
  let η' : Group.WithWordDist (S₂' : Set (FreeGroup (Fin 2))) →
      Group.WithWordDist (S₃ : Set (FreeGroup (Fin 3))) :=
    fun y ↦ Group.WithWordDist.ofGroup (e (p y.toGroup))
  have hp_dist_self : ∀ g : FreeGroup (Fin 2),
      Group.wordLength (S₂' : Set (FreeGroup (Fin 2))) ((p g).1⁻¹ * g) ≤ 1 := by
    intro g
    by_cases hg : g ∈ H₂
    · simp [p, hg]
    · simp only [p, hg, ↓reduceDIte, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      have hmem0 : FreeGroup.of (0 : Fin 2) ∈ S₂' := by
        refine Group.wordBall_mono (by decide : 1 ≤ 2) ?_
        rw [Group.wordBall_one]
        exact Group.subset_symmUnitFinset (FreeGroup.stdGenFinset (Fin 2))
          (FreeGroup.mem_stdGenFinset_iff.mpr ⟨0, rfl⟩)
      exact Group.wordLength_le_one_of_mem (Finset.mem_coe.mpr hmem0)
  have hlen_of0 :
      Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2)))
        (FreeGroup.of (0 : Fin 2)) = 1 := by
    rw [FreeGroup.wordLength_stdGenFinset, FreeGroup.toWord_of, List.length_singleton]
  have hp_dist : ∀ g₁ g₂ : FreeGroup (Fin 2),
      |(Group.wordLength (S₂' : Set (FreeGroup (Fin 2))) (g₁⁻¹ * g₂) : ℝ) -
        (Group.wordLength (S₂' : Set (FreeGroup (Fin 2))) ((p g₁).1⁻¹ * (p g₂).1) : ℝ)| ≤ 1 := by
    intro g₁ g₂
    rw [show S₂' = Group.wordBall (FreeGroup.stdGenFinset (Fin 2)) 2 from rfl,
      wordLength_wordBall_two_eq, wordLength_wordBall_two_eq]
    set a : ℕ := Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) (g₁⁻¹ * g₂)
    set b : ℕ :=
      Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) ((p g₁).1⁻¹ * (p g₂).1)
    have hnat_to_real : (a + 1) / 2 ≤ (b + 1) / 2 + 1 → (b + 1) / 2 ≤ (a + 1) / 2 + 1 →
        |(((a + 1) / 2 : ℕ) : ℝ) - (((b + 1) / 2 : ℕ) : ℝ)| ≤ 1 := by
      intro h1 h2
      have h1R : (((a + 1) / 2 : ℕ) : ℝ) ≤ (((b + 1) / 2 : ℕ) : ℝ) + 1 := by
        calc (((a + 1) / 2 : ℕ) : ℝ)
            ≤ (((b + 1) / 2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
          _ = (((b + 1) / 2 : ℕ) : ℝ) + 1 := by push_cast; rfl
      have h2R : (((b + 1) / 2 : ℕ) : ℝ) ≤ (((a + 1) / 2 : ℕ) : ℝ) + 1 := by
        calc (((b + 1) / 2 : ℕ) : ℝ)
            ≤ (((a + 1) / 2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h2
          _ = (((a + 1) / 2 : ℕ) : ℝ) + 1 := by push_cast; rfl
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hlen_inv0 :
        Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2))⁻¹ = 1 := by
      rw [Group.wordLength_inv, hlen_of0]
    by_cases hg₁ : g₁ ∈ H₂ <;> by_cases hg₂ : g₂ ∈ H₂
    · have hab : a = b := by simp [a, b, p, hg₁, hg₂]
      rw [hab, sub_self, abs_zero]
      exact zero_le_one
    · have hp_eq : (p g₁).1⁻¹ * (p g₂).1 = (g₁⁻¹ * g₂) * (FreeGroup.of (0 : Fin 2))⁻¹ := by
        simp [p, hg₁, hg₂, mul_assoc]
      have hlen1 : b ≤ a + 1 := by
        have h := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          (g₁⁻¹ * g₂) (FreeGroup.of (0 : Fin 2))⁻¹
        rw [← hp_eq] at h
        change b ≤ a + Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2))⁻¹ at h
        omega
      have hlen2 : a ≤ b + 1 := by
        have heq : g₁⁻¹ * g₂ = ((p g₁).1⁻¹ * (p g₂).1) * FreeGroup.of (0 : Fin 2) := by
          rw [hp_eq, mul_assoc, inv_mul_cancel, mul_one]
        have h := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          ((p g₁).1⁻¹ * (p g₂).1) (FreeGroup.of (0 : Fin 2))
        rw [← heq] at h
        change a ≤ b + Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2)) at h
        omega
      exact hnat_to_real (by omega) (by omega)
    · have hp_eq : (p g₁).1⁻¹ * (p g₂).1 = FreeGroup.of (0 : Fin 2) * (g₁⁻¹ * g₂) := by
        simp [p, hg₁, hg₂, mul_assoc]
      have hlen1 : b ≤ a + 1 := by
        have h := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          (FreeGroup.of (0 : Fin 2)) (g₁⁻¹ * g₂)
        rw [← hp_eq] at h
        change b ≤ Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2)) + a at h
        omega
      have hlen2 : a ≤ b + 1 := by
        have heq : g₁⁻¹ * g₂ = (FreeGroup.of (0 : Fin 2))⁻¹ * ((p g₁).1⁻¹ * (p g₂).1) := by
          rw [hp_eq, ← mul_assoc, inv_mul_cancel, one_mul]
        have h := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          (FreeGroup.of (0 : Fin 2))⁻¹ ((p g₁).1⁻¹ * (p g₂).1)
        rw [← heq] at h
        change a ≤ Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2))⁻¹ + b at h
        omega
      exact hnat_to_real (by omega) (by omega)
    · have hprod_mem : g₁⁻¹ * g₂ ∈ H₂ := by
        rw [hmem_H₂_iff, map_mul, map_inv, hnot_eq g₁ hg₁, hnot_eq g₂ hg₂]
        decide
      have hp_mem : (p g₁).1⁻¹ * (p g₂).1 ∈ H₂ := H₂.mul_mem (H₂.inv_mem (p g₁).2) (p g₂).2
      have ha_even : Even a := by
        change Even (Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) (g₁⁻¹ * g₂))
        rw [FreeGroup.wordLength_stdGenFinset]
        exact (mem_evenLengthSubgroup_iff _).mp hprod_mem
      have hb_even : Even b := by
        change Even
          (Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _) ((p g₁).1⁻¹ * (p g₂).1))
        rw [FreeGroup.wordLength_stdGenFinset]
        exact (mem_evenLengthSubgroup_iff _).mp hp_mem
      have hp_eq : (p g₁).1⁻¹ * (p g₂).1 =
          FreeGroup.of (0 : Fin 2) * (g₁⁻¹ * g₂) * (FreeGroup.of (0 : Fin 2))⁻¹ := by
        simp [p, hg₁, hg₂, mul_assoc]
      have hlen1 : b ≤ a + 2 := by
        have h1 := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          (FreeGroup.of (0 : Fin 2) * (g₁⁻¹ * g₂)) (FreeGroup.of (0 : Fin 2))⁻¹
        have h2 := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          (FreeGroup.of (0 : Fin 2)) (g₁⁻¹ * g₂)
        rw [← hp_eq] at h1
        change b ≤ Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2) * (g₁⁻¹ * g₂)) +
          Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
            (FreeGroup.of (0 : Fin 2))⁻¹ at h1
        change Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          (FreeGroup.of (0 : Fin 2) * (g₁⁻¹ * g₂)) ≤
          Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
            (FreeGroup.of (0 : Fin 2)) + a at h2
        omega
      have hlen2 : a ≤ b + 2 := by
        have heq : g₁⁻¹ * g₂ =
            (FreeGroup.of (0 : Fin 2))⁻¹ * ((p g₁).1⁻¹ * (p g₂).1) *
              FreeGroup.of (0 : Fin 2) := by
          rw [hp_eq]
          simp [mul_assoc]
        have h1 := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          ((FreeGroup.of (0 : Fin 2))⁻¹ * ((p g₁).1⁻¹ * (p g₂).1)) (FreeGroup.of (0 : Fin 2))
        have h2 := Group.wordLength_mul_le (FreeGroup.closure_stdGenFinset_eq_top (Fin 2))
          (FreeGroup.of (0 : Fin 2))⁻¹ ((p g₁).1⁻¹ * (p g₂).1)
        rw [← heq] at h1
        change a ≤ Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          ((FreeGroup.of (0 : Fin 2))⁻¹ * ((p g₁).1⁻¹ * (p g₂).1)) +
          Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
            (FreeGroup.of (0 : Fin 2)) at h1
        change Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
          ((FreeGroup.of (0 : Fin 2))⁻¹ * ((p g₁).1⁻¹ * (p g₂).1)) ≤
          Group.wordLength (FreeGroup.stdGenFinset (Fin 2) : Set _)
            (FreeGroup.of (0 : Fin 2))⁻¹ + b at h2
        omega
      obtain ⟨m₁, hm₁⟩ := ha_even
      obtain ⟨m₂, hm₂⟩ := hb_even
      exact hnat_to_real (by omega) (by omega)
  refine ⟨S₃, hS₃, S₂', hS₂', η, isRoughIsometry_iff.mpr ⟨η', isQuasiIsometricPair_iff.mpr
    ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · refine isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun x x' ↦ ?_⟩
    have hd : dist (η x) (η x') = dist x x' := by
      simp only [η, Group.dist_withWordDist, Group.wordDist_def, ← map_inv, ← map_mul, hlen_eq]
    rw [hd, inv_one, one_mul]
    exact ⟨by linarith, by linarith⟩
  · refine isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun y y' ↦ ?_⟩
    have hd : dist (η' y) (η' y') =
        (Group.wordLength (S₂' : Set (FreeGroup (Fin 2)))
          ((p y.toGroup).1⁻¹ * (p y'.toGroup).1) : ℝ) := by
      simp only [η', Group.dist_withWordDist, Group.wordDist_def, hlen_eq, map_inv, map_mul]
      simp [ι]
    rw [hd, Group.dist_withWordDist, Group.wordDist_def, inv_one, one_mul]
    have hbd := abs_sub_le_iff.mp (hp_dist y.toGroup y'.toGroup)
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  · refine areNear_iff.mpr ⟨zero_le_one, fun y ↦ ?_⟩
    dsimp only [Function.comp_apply, id_eq]
    have hd : dist (η (η' y)) y =
        (Group.wordLength (S₂' : Set (FreeGroup (Fin 2)))
          ((p y.toGroup).1⁻¹ * y.toGroup) : ℝ) := by
      simp only [η, η', Group.dist_withWordDist, Group.wordDist_def]
      simp [ι]
    rw [hd]
    exact_mod_cast hp_dist_self y.toGroup
  · refine areNear_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
    dsimp only [Function.comp_apply, id_eq]
    have hx_id : η' (η x) = x := by
      apply Group.WithWordDist.ext
      simp [η', η, p, ι]
    rw [hx_id, dist_self]
    exact zero_le_one

end FreeGroupExample

end Papers.arxiv_1005_5569

end
