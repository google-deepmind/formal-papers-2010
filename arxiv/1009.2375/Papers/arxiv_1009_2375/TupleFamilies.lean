module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Multidimensional Uniform Families, Lower Shadows, and Coordinate Sections

This module develops the foundational multidimensional set-family API for Boris Bukh's
multidimensional Kruskal–Katona theorem (`arXiv:1009.2375v2`): $d$-dimensional $r$-uniform
families (`IsTupleSized`), Cartesian product powersets (`tuplePowersetCard`), multidimensional
lower shadows (`tupleShadow`), $1$-dimensional coordinate sections (`coordSection`), and reduction
of any finite $d$-dimensional $r$-uniform family on an arbitrary ground type `α` to an isomorphic
family on `Fin n` (`IsTupleSized.exists_fin_embedding`).

## Main declarations

- `IsTupleSized`, `isTupleSized_def`, `isTupleSized_iff`, `isTupleSized_empty`: $d$-dimensional
  $r$-uniform families of finite sets.
- `tuplePowersetCard`, `tuplePowersetCard_def`, `mem_tuplePowersetCard`,
  `card_tuplePowersetCard`, `isTupleSized_tuplePowersetCard`: Cartesian products
  `∏ i, (Y i).powersetCard r`.
- `tupleShadow`, `tupleShadow_def`, `tupleShadow_empty`, `mem_tupleShadow_iff`,
  `tupleShadow_mono`, `IsTupleSized.tupleShadow`, `tupleShadow_tuplePowersetCard`,
  `card_tupleShadow_tuplePowersetCard`: multidimensional lower shadows `∂ ℱ`.
- `coordSection`, `coordSection_def`, `mem_coordSection`, `coordSection_congr`,
  `coordSection_biUnion_eq`, `coordSection_pairwiseDisjoint`, `card_eq_sum_coordSection`,
  `mem_coordSection_tupleShadow_iff`: $1$-dimensional coordinate sections and their shadow
  decomposition.
- `IsTupleSized.exists_fin_embedding`: embedding reduction to a finite ground type `Fin n`.

## Source correspondence

From `kkmultidim.tex` (`arXiv:1009.2375v2`):

- Introduction (`\partial \mathcal{F}`): `tupleShadow`, `mem_tupleShadow_iff`.
- Theorem 1 (`\label{main_theorem}`): `tuplePowersetCard` for product families
  `\binom{Y_1}{r} \times \dotsb \times \binom{Y_d}{r}`.
- Proof setup (reduction to `[n]`, $1$-sections): `IsTupleSized.exists_fin_embedding`,
  `coordSection`, `card_eq_sum_coordSection`, `mem_coordSection_tupleShadow_iff`.
-/

public section

namespace Papers.arxiv_1009_2375

open Finset
open scoped FinsetFamily

section TupleFamilies

variable {α : Type*} {d r : ℕ}

/-- A $d$-dimensional family `ℱ : Finset (Fin d → Finset α)` is `r`-uniform (`IsTupleSized ℱ r`)
if every coordinate set of every tuple in `ℱ` has cardinality `r`. -/
def IsTupleSized (ℱ : Finset (Fin d → Finset α)) (r : ℕ) : Prop :=
  ∀ ⦃S : Fin d → Finset α⦄, S ∈ ℱ → ∀ i : Fin d, #(S i) = r

/-- Definitional unfolding of `IsTupleSized`. -/
theorem isTupleSized_def (ℱ : Finset (Fin d → Finset α)) (r : ℕ) :
    IsTupleSized ℱ r = (∀ ⦃S : Fin d → Finset α⦄, S ∈ ℱ → ∀ i : Fin d, #(S i) = r) := by
  rfl

/-- Characterization of `IsTupleSized ℱ r` by uniform coordinate cardinality `r`. -/
@[simp, grind =]
theorem isTupleSized_iff {ℱ : Finset (Fin d → Finset α)} {r : ℕ} :
    IsTupleSized ℱ r ↔ ∀ ⦃S : Fin d → Finset α⦄, S ∈ ℱ → ∀ i : Fin d, #(S i) = r :=
  Iff.rfl

/-- The empty $d$-dimensional family is `r`-uniform for every `r`. -/
theorem isTupleSized_empty (d r : ℕ) : IsTupleSized (∅ : Finset (Fin d → Finset α)) r :=
  fun _ hS ↦ (notMem_empty _ hS).elim

/-- The $d$-dimensional Cartesian product powerset `∏ i, (Y i).powersetCard r`. -/
def tuplePowersetCard (r : ℕ) (Y : Fin d → Finset α) : Finset (Fin d → Finset α) :=
  Fintype.piFinset fun i ↦ (Y i).powersetCard r

/-- Definitional unfolding of `tuplePowersetCard`. -/
theorem tuplePowersetCard_def (r : ℕ) (Y : Fin d → Finset α) :
    tuplePowersetCard r Y = Fintype.piFinset fun i ↦ (Y i).powersetCard r := by
  rfl

/-- Membership characterization for `tuplePowersetCard r Y`. -/
@[simp, grind =]
theorem mem_tuplePowersetCard {r : ℕ} {Y S : Fin d → Finset α} :
    S ∈ tuplePowersetCard r Y ↔ ∀ i : Fin d, S i ⊆ Y i ∧ #(S i) = r := by
  simp [tuplePowersetCard, mem_powersetCard]

/-- Cardinality of a Cartesian product powerset `tuplePowersetCard r Y`. -/
theorem card_tuplePowersetCard (r : ℕ) (Y : Fin d → Finset α) :
    #(tuplePowersetCard r Y) = ∏ i : Fin d, (#(Y i)).choose r := by
  rw [tuplePowersetCard, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ ↦ card_powersetCard r (Y i)

/-- Every Cartesian product powerset `tuplePowersetCard r Y` is `r`-uniform. -/
theorem isTupleSized_tuplePowersetCard (r : ℕ) (Y : Fin d → Finset α) :
    IsTupleSized (tuplePowersetCard r Y) r :=
  fun _ hS i ↦ (mem_tuplePowersetCard.mp hS i).2

section WithDecidableEq
variable [DecidableEq α]

/-- The multidimensional lower shadow `tupleShadow ℱ` of a $d$-dimensional family `ℱ`, consisting
of all tuples obtained by removing one element from each coordinate set of some tuple in `ℱ`. -/
def tupleShadow (ℱ : Finset (Fin d → Finset α)) : Finset (Fin d → Finset α) :=
  ℱ.biUnion fun S ↦ Fintype.piFinset fun i ↦ ∂ ({S i} : Finset (Finset α))

/-- Definitional unfolding of `tupleShadow`. -/
theorem tupleShadow_def (ℱ : Finset (Fin d → Finset α)) :
    tupleShadow ℱ = ℱ.biUnion fun S ↦ Fintype.piFinset fun i ↦ ∂ ({S i} : Finset (Finset α)) := by
  rfl

/-- The multidimensional lower shadow of the empty family is empty. -/
@[simp]
theorem tupleShadow_empty (d : ℕ) :
    tupleShadow (∅ : Finset (Fin d → Finset α)) = ∅ := by
  simp [tupleShadow]

/-- Membership characterization for the multidimensional lower shadow `tupleShadow ℱ`. -/
theorem mem_tupleShadow_iff {ℱ : Finset (Fin d → Finset α)} {S' : Fin d → Finset α} :
    S' ∈ tupleShadow ℱ ↔
      ∃ S ∈ ℱ, ∀ i : Fin d, ∃ x ∈ S i, S' i = (S i).erase x := by
  simp only [tupleShadow, mem_biUnion, Fintype.mem_piFinset, mem_shadow_iff, mem_singleton,
    exists_eq_left]
  constructor
  · rintro ⟨S, hS, h⟩
    choose x hx heq using h
    exact ⟨S, hS, fun i ↦ ⟨x i, hx i, (heq i).symm⟩⟩
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, fun i ↦ ?_⟩
    obtain ⟨x, hx, heq⟩ := h i
    exact ⟨x, hx, heq.symm⟩

/-- Monotonicity of `tupleShadow` with respect to family inclusion. -/
theorem tupleShadow_mono {ℱ₁ ℱ₂ : Finset (Fin d → Finset α)} (h : ℱ₁ ⊆ ℱ₂) :
    tupleShadow ℱ₁ ⊆ tupleShadow ℱ₂ :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- The multidimensional lower shadow of an `r`-uniform family is `(r - 1)`-uniform. -/
theorem IsTupleSized.tupleShadow {ℱ : Finset (Fin d → Finset α)}
    (hℱ : IsTupleSized ℱ r) : IsTupleSized (tupleShadow ℱ) (r - 1) := by
  intro S' hS' i
  obtain ⟨S, hS, hx⟩ := mem_tupleShadow_iff.mp hS'
  obtain ⟨x, hxmem, hS'i⟩ := hx i
  rw [hS'i, card_erase_of_mem hxmem, hℱ hS i]

/-- For `1 ≤ r`, the shadow of `tuplePowersetCard r Y` is `tuplePowersetCard (r - 1) Y` when each
coordinate set `Y i` has size at least `r`. -/
theorem tupleShadow_tuplePowersetCard (hr : 1 ≤ r) {Y : Fin d → Finset α}
    (hY : ∀ i : Fin d, r ≤ #(Y i)) :
    tupleShadow (tuplePowersetCard r Y) = tuplePowersetCard (r - 1) Y := by
  ext S'
  rw [mem_tupleShadow_iff, mem_tuplePowersetCard]
  constructor
  · rintro ⟨S, hS, hx⟩ i
    obtain ⟨x, hxmem, hS'i⟩ := hx i
    have hSi := mem_tuplePowersetCard.mp hS i
    refine ⟨hS'i ▸ (erase_subset x (S i)).trans hSi.1, ?_⟩
    rw [hS'i, card_erase_of_mem hxmem, hSi.2]
  · intro hS'
    have hex : ∀ i : Fin d, ∃ x ∈ Y i, x ∉ S' i := fun i ↦ by
      have hYi := hY i
      have hS'i := (hS' i).2
      have hcard : #(S' i) < #(Y i) := by omega
      exact exists_mem_notMem_of_card_lt_card hcard
    choose x hxY hxS' using hex
    refine ⟨fun i ↦ insert (x i) (S' i), mem_tuplePowersetCard.mpr fun i ↦ ?_, fun i ↦ ?_⟩
    · refine ⟨insert_subset_iff.mpr ⟨hxY i, (hS' i).1⟩, ?_⟩
      rw [card_insert_of_notMem (hxS' i), (hS' i).2, Nat.sub_add_cancel hr]
    · exact ⟨x i, mem_insert_self _ _, (erase_insert (hxS' i)).symm⟩

/-- Cardinality of the shadow of `tuplePowersetCard r Y` when `1 ≤ r` and `∀ i, r ≤ #(Y i)`. -/
theorem card_tupleShadow_tuplePowersetCard (hr : 1 ≤ r) {Y : Fin d → Finset α}
    (hY : ∀ i : Fin d, r ≤ #(Y i)) :
    #(tupleShadow (tuplePowersetCard r Y)) = ∏ i : Fin d, (#(Y i)).choose (r - 1) := by
  rw [tupleShadow_tuplePowersetCard hr hY, card_tuplePowersetCard]

/-- The $1$-dimensional coordinate section of `ℱ` along coordinate `i` obtained by fixing all
other coordinates to match `S`. -/
def coordSection (ℱ : Finset (Fin d → Finset α)) (i : Fin d) (S : Fin d → Finset α) :
    Finset (Finset α) :=
  (ℱ.filter fun T ↦ ∀ j ≠ i, T j = S j).image (· i)

/-- Definitional unfolding of `coordSection`. -/
theorem coordSection_def (ℱ : Finset (Fin d → Finset α)) (i : Fin d) (S : Fin d → Finset α) :
    coordSection ℱ i S = (ℱ.filter fun T ↦ ∀ j ≠ i, T j = S j).image (· i) := by
  rfl

/-- Membership in `coordSection ℱ i S` amounts to membership of `Function.update S i A` in `ℱ`.
-/
@[simp, grind =]
theorem mem_coordSection {ℱ : Finset (Fin d → Finset α)} {i : Fin d} {S : Fin d → Finset α}
    {A : Finset α} : A ∈ coordSection ℱ i S ↔ Function.update S i A ∈ ℱ := by
  simp only [coordSection, mem_image, mem_filter]
  constructor
  · rintro ⟨T, ⟨hT, hagree⟩, rfl⟩
    have hTeq : Function.update S i (T i) = T := funext fun j ↦
      if h : j = i then by subst h; simp else by simp [h, hagree j h]
    rwa [hTeq]
  · intro hup
    exact ⟨Function.update S i A, ⟨hup, fun j hj ↦ Function.update_of_ne hj A S⟩, by simp⟩

/-- Two base tuples agreeing off coordinate `i` induce the same `coordSection`. -/
theorem coordSection_congr {ℱ : Finset (Fin d → Finset α)} {i : Fin d} {S T : Fin d → Finset α}
    (h : ∀ j ≠ i, S j = T j) : coordSection ℱ i S = coordSection ℱ i T := by
  ext A; rw [mem_coordSection, mem_coordSection]
  have hup : Function.update S i A = Function.update T i A := funext fun j ↦
    if hji : j = i then by subst hji; simp else by simp [hji, h j hji]
  rw [hup]

/-- Decomposition of `ℱ` as the union of its `coordSection` fibers along coordinate `i`. -/
theorem coordSection_biUnion_eq (ℱ : Finset (Fin d → Finset α)) (i : Fin d) :
    ℱ = (ℱ.image (fun T ↦ Function.update T i ∅)).biUnion fun S ↦
      (coordSection ℱ i S).image (Function.update S i) := by
  classical
  ext T; simp only [mem_biUnion, mem_image, mem_coordSection]
  refine ⟨fun hT ↦ ⟨Function.update T i ∅, ⟨T, hT, rfl⟩, T i,
      by simpa [Function.update_idem] using hT, by simp [Function.update_idem]⟩,
    fun ⟨_, _, _, hA, hT⟩ ↦ hT ▸ hA⟩

/-- Distinct `coordSection` fibers along coordinate `i` are pairwise disjoint. -/
theorem coordSection_pairwiseDisjoint (ℱ : Finset (Fin d → Finset α)) (i : Fin d) :
    (ℱ.image (fun T ↦ Function.update T i ∅) : Set (Fin d → Finset α)).PairwiseDisjoint
      fun S ↦ (coordSection ℱ i S).image (Function.update S i) := by
  classical
  intro S₁ hS₁ S₂ hS₂ hne
  rw [Function.onFun, disjoint_left]
  rintro T hT₁ hT₂
  obtain ⟨A₁, -, rfl⟩ := mem_image.mp hT₁
  obtain ⟨A₂, -, hTeq⟩ := mem_image.mp hT₂
  obtain ⟨U₁, -, rfl⟩ := mem_image.mp hS₁
  obtain ⟨U₂, -, rfl⟩ := mem_image.mp hS₂
  apply hne; ext j x
  by_cases hji : j = i
  · subst hji; simp
  · have := congrArg (fun f ↦ f j) hTeq
    simp only [Function.update_of_ne hji] at this ⊢; rw [this]

/-- Cardinality of `ℱ` expressed as the sum of cardinalities of its `coordSection`s along `i`. -/
theorem card_eq_sum_coordSection (ℱ : Finset (Fin d → Finset α)) (i : Fin d) :
    #ℱ = ∑ S ∈ ℱ.image (fun T ↦ Function.update T i ∅), #(coordSection ℱ i S) := by
  classical
  conv_lhs => rw [coordSection_biUnion_eq ℱ i, card_biUnion (coordSection_pairwiseDisjoint ℱ i)]
  refine sum_congr rfl fun S _ ↦ card_image_of_injective _ fun A₁ A₂ h ↦ ?_
  simpa using congrArg (fun f ↦ f i) h

/-- Membership characterization for a $1$-dimensional coordinate section of `tupleShadow ℱ`. -/
theorem mem_coordSection_tupleShadow_iff {ℱ : Finset (Fin d → Finset α)} {i : Fin d}
    {U' : Fin d → Finset α} {B : Finset α} :
    B ∈ coordSection (tupleShadow ℱ) i U' ↔
      ∃ S : Fin d → Finset α,
        S i = ∅ ∧ (∀ j ≠ i, U' j ∈ ∂ ({S j} : Finset (Finset α))) ∧
          B ∈ ∂ (coordSection ℱ i S) := by
  rw [mem_coordSection, mem_tupleShadow_iff]
  constructor
  · rintro ⟨T, hT, hx⟩
    refine ⟨Function.update T i ∅, Function.update_self i ∅ T, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨x, hxmem, hU'j⟩ := hx j
      rw [Function.update_of_ne hj, mem_shadow_iff]
      exact ⟨T j, mem_singleton_self _, x, hxmem, by rw [← Function.update_of_ne hj B U', hU'j]⟩
    · obtain ⟨x, hxmem, hBi⟩ := hx i
      rw [mem_shadow_iff]
      refine ⟨T i, mem_coordSection.mpr ?_, x, hxmem, by rw [← Function.update_self i B U', hBi]⟩
      have hTeq : Function.update (Function.update T i ∅) i (T i) = T := funext fun j ↦
        if hji : j = i then by subst hji; simp else by simp [hji]
      rwa [hTeq]
  · rintro ⟨S, -, hSshadow, hB⟩
    obtain ⟨A, hA, x, hxmem, hB_eq⟩ := mem_shadow_iff.mp hB
    refine ⟨Function.update S i A, mem_coordSection.mp hA, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact ⟨x, by simpa using hxmem, by simp [hB_eq]⟩
    · obtain ⟨_, hmem, y, hymem, hU'j⟩ := mem_shadow_iff.mp (hSshadow j hji)
      rw [mem_singleton.mp hmem] at hymem hU'j
      exact ⟨y, by simpa [Function.update_of_ne hji] using hymem,
        by simpa [Function.update_of_ne hji] using hU'j.symm⟩

end WithDecidableEq

end TupleFamilies

/-- Any finite $d$-dimensional $r$-uniform family `ℱ` on an arbitrary ground type `α` embeds
isomorphically into a finite ground type `Fin n`, preserving `r`-uniformity, cardinality, shadow
cardinality, and product-powerset structure. -/
theorem IsTupleSized.exists_fin_embedding {α : Type*} [DecidableEq α] {d r : ℕ}
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r) :
    ∃ (n : ℕ) (emb : Fin n ↪ α) (ℱ' : Finset (Fin d → Finset (Fin n))),
      IsTupleSized ℱ' r ∧ #ℱ' = #ℱ ∧
      #(arxiv_1009_2375.tupleShadow ℱ') = #(arxiv_1009_2375.tupleShadow ℱ) ∧
      ℱ'.image (fun S i ↦ (S i).map emb) = ℱ ∧
      (∀ Z : Fin d → Finset (Fin n),
        ℱ' = tuplePowersetCard r Z → ℱ = tuplePowersetCard r (fun i ↦ (Z i).map emb)) := by
  let U : Finset α := ℱ.biUnion fun S ↦ univ.biUnion fun i ↦ S i
  let e : {x // x ∈ U} ≃ Fin #U := U.equivFin
  let emb : Fin #U ↪ α := ⟨fun k ↦ (e.symm k).1, fun k₁ k₂ h ↦ e.symm.injective (Subtype.ext h)⟩
  let toFin (A : Finset α) : Finset (Fin #U) := univ.filter fun k ↦ emb k ∈ A
  let mapT (S' : Fin d → Finset (Fin #U)) : Fin d → Finset α := fun i ↦ (S' i).map emb
  let toFinT (S : Fin d → Finset α) : Fin d → Finset (Fin #U) := fun i ↦ toFin (S i)
  let ℱ' : Finset (Fin d → Finset (Fin #U)) := ℱ.image toFinT
  have hmem_toFin (A : Finset α) (k : Fin #U) : k ∈ toFin A ↔ emb k ∈ A := by simp [toFin]
  have hemb_surj {x : α} (hx : x ∈ U) : ∃ k : Fin #U, emb k = x :=
    ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hsubU {S : Fin d → Finset α} (hS : S ∈ ℱ) (i : Fin d) : S i ⊆ U := fun x hx ↦
    mem_biUnion.mpr ⟨S, hS, mem_biUnion.mpr ⟨i, mem_univ i, hx⟩⟩
  have hmap_toFin {A : Finset α} (hA : ∀ x ∈ A, ∃ k : Fin #U, emb k = x) :
      (toFin A).map emb = A := by
    ext x
    simp only [mem_map, hmem_toFin]
    refine ⟨fun ⟨k, hkA, hkx⟩ ↦ hkx ▸ hkA, fun hxA ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hA x hxA
    exact ⟨k, hxA, rfl⟩
  have hmap_toFin_sub {A : Finset α} (hAU : A ⊆ U) : (toFin A).map emb = A :=
    hmap_toFin fun _ hx ↦ hemb_surj (hAU hx)
  have htoFin_map (B : Finset (Fin #U)) : toFin (B.map emb) = B := by
    ext k; simp [hmem_toFin]
  have hmap_toFinT {S : Fin d → Finset α} (hS : S ∈ ℱ) : mapT (toFinT S) = S :=
    funext fun i ↦ hmap_toFin_sub (hsubU hS i)
  have hmapT_inj : Function.Injective mapT :=
    Function.LeftInverse.injective (g := toFinT) fun S' ↦ funext fun i ↦ htoFin_map (S' i)
  have himage : ℱ'.image mapT = ℱ := by
    ext S
    rw [mem_image]
    refine ⟨fun ⟨S', hS', h⟩ ↦ ?_, fun hS ↦ ⟨toFinT S, mem_image_of_mem _ hS, hmap_toFinT hS⟩⟩
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS'
    rwa [← h, hmap_toFinT hT]
  have hshadow :
      (arxiv_1009_2375.tupleShadow ℱ').image mapT = arxiv_1009_2375.tupleShadow ℱ := by
    ext T
    rw [mem_image]
    constructor
    · rintro ⟨T', hT', rfl⟩
      obtain ⟨S', hS', hx⟩ := mem_tupleShadow_iff.mp hT'
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
      refine mem_tupleShadow_iff.mpr ⟨S, hS, fun i ↦ ?_⟩
      obtain ⟨k, hkmem, hT'i⟩ := hx i
      refine ⟨emb k, ?_, ?_⟩
      · rw [← hmap_toFin_sub (hsubU hS i)]
        exact mem_map_of_mem emb hkmem
      · change (T' i).map emb = (S i).erase (emb k)
        rw [hT'i, map_erase, hmap_toFin_sub (hsubU hS i)]
    · intro hT
      obtain ⟨S, hS, hx⟩ := mem_tupleShadow_iff.mp hT
      have hTsubU : ∀ i : Fin d, T i ⊆ U := fun i ↦ by
        obtain ⟨x, _, hTi⟩ := hx i
        exact hTi ▸ (erase_subset x (S i)).trans (hsubU hS i)
      refine ⟨toFinT T, mem_tupleShadow_iff.mpr ⟨toFinT S, mem_image_of_mem _ hS, fun i ↦ ?_⟩,
        funext fun i ↦ hmap_toFin_sub (hTsubU i)⟩
      obtain ⟨x, hxmem, hTi⟩ := hx i
      obtain ⟨k, rfl⟩ := hemb_surj (hsubU hS i hxmem)
      refine ⟨k, (hmem_toFin (S i) k).mpr hxmem, ?_⟩
      ext k'
      simp [toFinT, toFin, hTi, emb.injective.eq_iff]
  refine ⟨#U, emb, ℱ', ?_, ?_, ?_, himage, ?_⟩
  · intro S' hS' i
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    rw [← card_map emb]
    change #((toFin (S i)).map emb) = r
    rw [hmap_toFin_sub (hsubU hS i)]
    exact hℱ hS i
  · rw [← himage, card_image_of_injective _ hmapT_inj]
  · rw [← hshadow, card_image_of_injective _ hmapT_inj]
  · intro Z hZ
    rw [← himage, hZ]
    ext T
    rw [mem_image, mem_tuplePowersetCard]
    constructor
    · rintro ⟨S', hS', rfl⟩ i
      have hS'i := mem_tuplePowersetCard.mp hS' i
      exact ⟨map_subset_map.mpr hS'i.1, (card_map emb).trans hS'i.2⟩
    · intro hT
      have hmap_sub : ∀ i : Fin d, (toFin (T i)).map emb = T i := fun i ↦
        hmap_toFin fun _ hy ↦ let ⟨k, _, hk⟩ := mem_map.mp ((hT i).1 hy); ⟨k, hk⟩
      refine ⟨toFinT T, mem_tuplePowersetCard.mpr fun i ↦ ⟨fun k hk ↦ ?_, ?_⟩,
        funext hmap_sub⟩
      · rw [hmem_toFin] at hk
        obtain ⟨k', hk'Z, hk'eq⟩ := mem_map.mp ((hT i).1 hk)
        exact emb.injective hk'eq ▸ hk'Z
      · rw [← card_map emb, hmap_sub i]
        exact (hT i).2

end Papers.arxiv_1009_2375
