module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmad M. A. Alghamdi and Francesco G. Russo, "A generalization of the probability that the
commutator of two group elements is equal to a given element", arXiv:1004.0934 (v5),
https://arxiv.org/abs/1004.0934. Original paper copyright (c) 2010 Ahmad M. A. Alghamdi and
Francesco G. Russo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1004_0934.TechnicalProperties

import Mathlib.Tactic.Group

/-!
# Subgroup Monotonicity and Quotient Bounds (`arXiv:1004.0934v5`)

Formalization of Propositions 2.13 and 2.14 and Corollaries 2.15–2.16 from Section 2 of Alghamdi
and Russo, *A generalization of the probability that the commutator of two group elements is equal
to a given element* (`arXiv:1004.0934v5`), including repaired scaled monotonicity and
quotient-equality characterizations alongside explicit finite-group counterexamples inside
`namespace Papers.«arxiv-1004.0934»`.

## Main declarations

- **Scaled subgroup monotonicity (Proposition 2.13 repaired)**:
  `commutatorSolutionCount_mono`, `commutatorSolutionCount_eq_of_le_iff`,
  `card_pow_mul_relCommProbAt_mono`, `card_pow_mul_relCommProbAt_eq_of_le_iff`,
  `card_pow_mul_relCommProbAt_top_right_mono`, `card_pow_mul_relCommProbAt_top_right_eq_iff`.
- **Unscaled `(1, 1)` `kConjClass` formula, `g = 1` antitonicity, and `kConjClass` equality**:
  `relCommProbAt_one_one_top_right_eq_finsum_kConjClass`,
  `relCommProbAt_one_one_one_top_right_anti`, `relCommProbAt_one_one_one_top_right_eq_iff`,
  `relCommProbAt_one_one_top_right_eq_of_kConjClass_eq`.
- **Counterexamples to literal Proposition 2.13 on `DihedralGroup 3`**:
  `commutatorSolutionCount_r_one_zpowers_sr_zero_top_three`,
  `commutatorSolutionCount_r_one_top_top_three`,
  `exists_relCommProbAt_one_one_top_right_lt_of_le`,
  `exists_relCommProbAt_one_one_top_right_eq_and_kConjClass_ne`.
- **General quotient upper bounds (Proposition 2.14 and Corollaries 2.15–2.16)**:
  `relCommProbAt_le_map_quotient`, `relCommProbAt_top_right_le_map_quotient`,
  `relCommProbAt_top_top_le_quotient`, `relCommProbAt_one_one_top_top_le_quotient`,
  `multRelCommProb_le_map_quotient`, `multRelCommProb_top_right_le_map_quotient`.
- **Quotient equality criteria and counterexamples (Proposition 2.14 equality)**:
  `relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
  `relCommProbAt_one_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
  `relCommProbAt_top_right_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
  `relCommProbAt_eq_map_quotient_iff_mem_bipartiteIteratedComm`,
  `relCommProbAt_eq_map_quotient_iff_of_inf_bipartiteIteratedComm_eq_bot`,
  `exists_relCommProbAt_quotient_ne_of_normal_le`, `exists_relCommProbAt_quotient_ne_of_le_normal`.

## Source correspondence

- `main.tex` (`arXiv:1004.0934v5`):
  - Proposition 2.13 (lines 386–409, Eqs. (2.13)–(2.14)): scaled monotonicity and exact equality
    criteria, `(1, 1)` `g = 1` unscaled antitonicity and `kConjClass` equality equivalence, `(1, 1)`
    `kConjClass` sufficiency for general `g`, and `DihedralGroup 3` counterexamples to literal
    unscaled monotonicity and the forward `kConjClass` equality claim.
  - Proposition 2.14 (lines 416–457): `relCommProbAt_le_map_quotient`,
    `relCommProbAt_top_right_le_map_quotient`,
    `relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
    `relCommProbAt_one_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
    `relCommProbAt_top_right_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
    `relCommProbAt_eq_map_quotient_iff_mem_bipartiteIteratedComm`,
    `relCommProbAt_eq_map_quotient_iff_of_inf_bipartiteIteratedComm_eq_bot`, and
    `DihedralGroup 3 × Multiplicative (ZMod 2)` counterexamples when `g ∉ [_n H, _m G]`.
  - Corollaries 2.15–2.16 (lines 459–464): `relCommProbAt_top_top_le_quotient`,
    `relCommProbAt_one_one_top_top_le_quotient`, `multRelCommProb_le_map_quotient`,
    `multRelCommProb_top_right_le_map_quotient`.

## Formalization notes

- Proposition 2.13 (lines 386–409): the unscaled inequality
  `\mathrm{p}_g^{(n,m)}(H, G) ≥ \mathrm{p}_g^{(n,m)}(K, G)` fails on `DihedralGroup 3` for
  `(n, m) = (1, 1)` at `g = r 1` (`1/6 < 1/4`), and the forward implication of the equality
  criterion fails at `g = sr 0` with `H = ⟨r 1⟩ < D₃` (`0 = 0` with distinct conjugacy classes).
  The scaled quantity `|H|^n \mathrm{p}_g^{(n,m)}(H, G)` is unconditionally nondecreasing in `H`,
  while at `(n, m) = (1, 1)` and `g = 1` the literal unscaled antitonicity and `kConjClass`
  equality characterization both hold.
- Proposition 2.14 (lines 416–457): line 416 prints `H ≤ N` as a typo for `N ≤ H` (needed for
  `H / N` in `G / N`; in Lean `H.map (QuotientGroup.mk' N)` handles any `H` unconditionally), and
  equality under `N ⊓ [_n H, _m G] = ⊥` requires `g ∈ [_n H, _m G]` (or the sharp condition that
  quotient realizability implies ambient membership in `[_n H, _m G]`), failing on
  `DihedralGroup 3 × Multiplicative (ZMod 2)` for both `N ≤ H` (`H = ⊤`) and `H = N`.
-/

public section

namespace Papers.arxiv_1004_0934
open Group

open scoped BigOperators commutatorElement

/-! ### Scaled subgroup monotonicity and equality criteria -/

section SubgroupMonotonicity

private lemma card_pow_mul_relCommProbAt_eq {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) * relCommProbAt g n m H K =
      (commutatorSolutionCount g n m H K : ℚ) := by
  have hden : (Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m ≠ 0 :=
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne'
  rw [relCommProbAt_def, mul_div_cancel₀ _ hden]

private def solutionInclusion {G : Type*} [Group G] {H H' K K' : Subgroup G}
    (hH : H ≤ H') (hK : K ≤ K') (g : G) (n m : ℕ) :
    {p : (Fin n → H) × (Fin m → K) //
      iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} →
    {p : (Fin n → H') × (Fin m → K') //
      iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} :=
  fun p ↦ ⟨(fun i ↦ Subgroup.inclusion hH (p.1.1 i), fun j ↦ Subgroup.inclusion hK (p.1.2 j)),
    p.2⟩

private lemma solutionInclusion_injective {G : Type*} [Group G] {H H' K K' : Subgroup G}
    (hH : H ≤ H') (hK : K ≤ K') (g : G) (n m : ℕ) :
    Function.Injective (solutionInclusion hH hK g n m) := by
  intro p q hpq
  exact Subtype.ext (Prod.ext
    (funext fun i ↦ Subtype.ext (congrArg (fun r ↦ (r.1.1 i : G)) hpq))
    (funext fun j ↦ Subtype.ext (congrArg (fun r ↦ (r.1.2 j : G)) hpq)))

/-- Monotonicity of `commutatorSolutionCount` under subgroup inclusions `H ≤ H'` and
`K ≤ K'` in a finite group `G`. -/
theorem commutatorSolutionCount_mono {G : Type*} [Group G] [Finite G]
    {H H' K K' : Subgroup G} (hH : H ≤ H') (hK : K ≤ K') (g : G) (n m : ℕ) :
    commutatorSolutionCount g n m H K ≤ commutatorSolutionCount g n m H' K' := by
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def]
  exact Nat.card_le_card_of_injective _ (solutionInclusion_injective hH hK g n m)

/-- Exact equality criterion for `commutatorSolutionCount` under subgroup inclusions `H ≤ H'`
and `K ≤ K'`: the solution counts agree iff every solution tuple in `H'^n × K'^m` already lies
in `H^n × K^m`. -/
theorem commutatorSolutionCount_eq_of_le_iff {G : Type*} [Group G] [Finite G]
    {H H' K K' : Subgroup G} (hH : H ≤ H') (hK : K ≤ K') (g : G) (n m : ℕ) :
    commutatorSolutionCount g n m H K = commutatorSolutionCount g n m H' K' ↔
      ∀ (x : Fin n → H') (y : Fin m → K'),
        iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = g →
          (∀ i, (x i : G) ∈ H) ∧ (∀ j, (y j : G) ∈ K) := by
  classical
  let f := solutionInclusion hH hK g n m
  have hinj := solutionInclusion_injective hH hK g n m
  let _ := Fintype.ofFinite {p : (Fin n → H) × (Fin m → K) //
    iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g}
  let _ := Fintype.ofFinite {p : (Fin n → H') × (Fin m → K') //
    iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g}
  have hsurj_iff : commutatorSolutionCount g n m H K = commutatorSolutionCount g n m H' K' ↔
      Function.Surjective f := by
    rw [commutatorSolutionCount_def, commutatorSolutionCount_def, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact ⟨fun hc ↦ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩).2,
      fun hs ↦ ((Fintype.bijective_iff_injective_and_card f).mp ⟨hinj, hs⟩).2⟩
  rw [hsurj_iff]
  refine ⟨fun hsurj x y hxy ↦ ?_, fun hall ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  · obtain ⟨⟨⟨x₀, y₀⟩, _⟩, hp⟩ := hsurj ⟨(x, y), hxy⟩
    exact ⟨fun i ↦ congrArg (fun r ↦ (r.1.1 i : G)) hp ▸ (x₀ i).2,
      fun j ↦ congrArg (fun r ↦ (r.1.2 j : G)) hp ▸ (y₀ j).2⟩
  · obtain ⟨hx, hy⟩ := hall x y hxy
    exact ⟨⟨(fun i ↦ ⟨(x i : G), hx i⟩, fun j ↦ ⟨(y j : G), hy j⟩), hxy⟩, rfl⟩

/-- Scaled subgroup monotonicity of `relCommProbAt`: under `H ≤ H'` and `K ≤ K'` in a finite
group `G`, `(|H|^n * |K|^m) * relCommProbAt g n m H K ≤
(|H'|^n * |K'|^m) * relCommProbAt g n m H' K'`. -/
theorem card_pow_mul_relCommProbAt_mono {G : Type*} [Group G] [Finite G]
    {H H' K K' : Subgroup G} (hH : H ≤ H') (hK : K ≤ K') (g : G) (n m : ℕ) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) * relCommProbAt g n m H K ≤
      ((Nat.card H' : ℚ) ^ n * (Nat.card K' : ℚ) ^ m) * relCommProbAt g n m H' K' := by
  rw [card_pow_mul_relCommProbAt_eq, card_pow_mul_relCommProbAt_eq]
  exact Nat.cast_le.mpr (commutatorSolutionCount_mono hH hK g n m)

/-- Exact equality criterion for scaled `relCommProbAt` under subgroup inclusions `H ≤ H'`
and `K ≤ K'` in a finite group `G`. -/
theorem card_pow_mul_relCommProbAt_eq_of_le_iff {G : Type*} [Group G] [Finite G]
    {H H' K K' : Subgroup G} (hH : H ≤ H') (hK : K ≤ K') (g : G) (n m : ℕ) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) * relCommProbAt g n m H K =
      ((Nat.card H' : ℚ) ^ n * (Nat.card K' : ℚ) ^ m) * relCommProbAt g n m H' K' ↔
      ∀ (x : Fin n → H') (y : Fin m → K'),
        iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = g →
          (∀ i, (x i : G) ∈ H) ∧ (∀ j, (y j : G) ∈ K) := by
  rw [card_pow_mul_relCommProbAt_eq, card_pow_mul_relCommProbAt_eq, Nat.cast_inj]
  exact commutatorSolutionCount_eq_of_le_iff hH hK g n m

/-- Scaled right-top subgroup monotonicity for `relCommProbAt`: for `H ≤ K` in a finite
group `G`, `|H|^n * relCommProbAt g n m H ⊤ ≤ |K|^n * relCommProbAt g n m K ⊤`. -/
theorem card_pow_mul_relCommProbAt_top_right_mono {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) (g : G) (n m : ℕ) :
    (Nat.card H : ℚ) ^ n * relCommProbAt g n m H ⊤ ≤
      (Nat.card K : ℚ) ^ n * relCommProbAt g n m K ⊤ := by
  have hpos : (0 : ℚ) < (Nat.card (⊤ : Subgroup G) : ℚ) ^ m :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) m
  have hle := card_pow_mul_relCommProbAt_mono hHK (le_refl (⊤ : Subgroup G)) g n m
  rw [mul_right_comm ((Nat.card H : ℚ) ^ n), mul_right_comm ((Nat.card K : ℚ) ^ n)] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- Exact equality criterion for scaled right-top `relCommProbAt`: for `H ≤ K` in a finite
group `G`, `|H|^n * relCommProbAt g n m H ⊤ = |K|^n * relCommProbAt g n m K ⊤` iff every
solution tuple in `K^n × ⊤^m` has left coordinates in `H`. -/
theorem card_pow_mul_relCommProbAt_top_right_eq_iff {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) (g : G) (n m : ℕ) :
    (Nat.card H : ℚ) ^ n * relCommProbAt g n m H ⊤ =
      (Nat.card K : ℚ) ^ n * relCommProbAt g n m K ⊤ ↔
      ∀ (x : Fin n → K) (y : Fin m → (⊤ : Subgroup G)),
        iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = g →
          ∀ i, (x i : G) ∈ H := by
  have hne : (Nat.card (⊤ : Subgroup G) : ℚ) ^ m ≠ 0 :=
    (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m).ne'
  have heq : ((Nat.card H : ℚ) ^ n * relCommProbAt g n m H ⊤ =
      (Nat.card K : ℚ) ^ n * relCommProbAt g n m K ⊤) ↔
      ((Nat.card H : ℚ) ^ n * (Nat.card (⊤ : Subgroup G) : ℚ) ^ m) * relCommProbAt g n m H ⊤ =
        ((Nat.card K : ℚ) ^ n * (Nat.card (⊤ : Subgroup G) : ℚ) ^ m) *
          relCommProbAt g n m K ⊤ := by
    rw [mul_right_comm ((Nat.card H : ℚ) ^ n), mul_right_comm ((Nat.card K : ℚ) ^ n),
      mul_left_inj' hne]
  rw [heq, card_pow_mul_relCommProbAt_eq_of_le_iff hHK (le_refl (⊤ : Subgroup G)) g n m]
  exact ⟨fun h x y hxy ↦ (h x y hxy).1, fun h x y hxy ↦ ⟨h x y hxy, fun _ ↦ Subgroup.mem_top _⟩⟩

end SubgroupMonotonicity

/-! ### Unscaled `(1, 1)` `kConjClass` formula and `g = 1` antitonicity -/

section UnscaledOneOne

private lemma natCard_inf_centralizer_mul_natCard_kConjClass {G : Type*} [Group G]
    (H : Subgroup G) (y : G) :
    Nat.card ↥(H ⊓ Subgroup.centralizer {y}) * Nat.card (kConjClass H y) = Nat.card H := by
  classical
  let S : Subgroup H := (Subgroup.centralizer {y}).subgroupOf H
  have hcardS : Nat.card ↥(H ⊓ Subgroup.centralizer {y}) = Nat.card S :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨⟨(p : G), p.2.1⟩, Subgroup.mem_subgroupOf.mpr p.2.2⟩
        invFun := fun s ↦ ⟨(s.1 : G), s.1.2, Subgroup.mem_subgroupOf.mp s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have heqv : (H ⧸ S) ≃ kConjClass H y :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun h : H ↦ (⟨(h : G) * y * (h : G)⁻¹, (mem_kConjClass_iff).mpr ⟨h, rfl⟩⟩ :
          kConjClass H y))
        (fun h₁ h₂ hrel ↦ by
          change (QuotientGroup.leftRel S) h₁ h₂ at hrel
          rw [QuotientGroup.leftRel_apply] at hrel
          have hc :=
            (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_subgroupOf.mp hrel)).eq
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at hc
          exact Subtype.ext (calc (h₁ : G) * y * (h₁ : G)⁻¹
              = (h₁ : G) * (y * ((h₁ : G)⁻¹ * (h₂ : G))) * (h₂ : G)⁻¹ := by group
            _ = (h₁ : G) * (((h₁ : G)⁻¹ * (h₂ : G)) * y) * (h₂ : G)⁻¹ := by rw [hc]
            _ = (h₂ : G) * y * (h₂ : G)⁻¹ := by group))
      invFun := fun v ↦ QuotientGroup.mk (Classical.choose ((mem_kConjClass_iff).mp v.2))
      left_inv := fun q ↦ Quotient.inductionOn' q fun h ↦ by
        let v : kConjClass H y :=
          ⟨(h : G) * y * (h : G)⁻¹, (mem_kConjClass_iff).mpr ⟨h, rfl⟩⟩
        let h₀ := Classical.choose ((mem_kConjClass_iff).mp v.2)
        have hh₀ : (h₀ : G) * y * (h₀ : G)⁻¹ = (h : G) * y * (h : G)⁻¹ :=
          Classical.choose_spec ((mem_kConjClass_iff).mp v.2)
        change QuotientGroup.mk h₀ = QuotientGroup.mk h
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
          commute_iff_eq, Subgroup.coe_mul, InvMemClass.coe_inv]
        calc (h₀ : G)⁻¹ * (h : G) * y
            = (h₀ : G)⁻¹ * ((h : G) * y * (h : G)⁻¹) * (h : G) := by group
          _ = (h₀ : G)⁻¹ * ((h₀ : G) * y * (h₀ : G)⁻¹) * (h : G) := by rw [← hh₀]
          _ = y * ((h₀ : G)⁻¹ * (h : G)) := by group
      right_inv := fun v ↦ Subtype.ext (Classical.choose_spec ((mem_kConjClass_iff).mp v.2)) }
  rw [hcardS, Nat.card_congr heqv.symm, ← Subgroup.index_eq_card, Subgroup.card_mul_index]

/-- At weight `(1, 1)` in a finite group `G`, `relCommProbAt g 1 1 H ⊤` equals the average over
`y : G` (restricted to `g * y ∈ kConjClass H y`) of `|kConjClass H y|⁻¹`. -/
theorem relCommProbAt_one_one_top_right_eq_finsum_kConjClass {G : Type*} [Group G] [Finite G]
    (g : G) (H : Subgroup G) :
    relCommProbAt g 1 1 H ⊤ =
      (∑ᶠ (y : G) (_ : g * y ∈ kConjClass H y), (Nat.card (kConjClass H y) : ℚ)⁻¹) /
        (Nat.card G : ℚ) := by
  have hH_ne : (Nat.card H : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [relCommProbAt_one_one_inv, relCommProbAt_one_one, inv_inv,
    Nat.card_congr Subgroup.topEquiv.toEquiv, mul_comm (Nat.card G : ℚ), ← div_div]
  congr 1
  rw [div_eq_mul_inv, finsum_mul, ← finsum_comp_equiv Subgroup.topEquiv.toEquiv.symm]
  refine finsum_congr fun y ↦ ?_
  have hmul : (∑ᶠ (_ : g * y ∈ kConjClass H y),
      (Nat.card ↥(H ⊓ Subgroup.centralizer {y}) : ℚ)) * (Nat.card H : ℚ)⁻¹ =
      ∑ᶠ (_ : g * y ∈ kConjClass H y),
        (Nat.card ↥(H ⊓ Subgroup.centralizer {y}) : ℚ) * (Nat.card H : ℚ)⁻¹ := by
    classical
    simp only [finsum_eq_if]; split_ifs <;> simp
  change (∑ᶠ (_ : g * y ∈ kConjClass H y),
      (Nat.card ↥(H ⊓ Subgroup.centralizer {y}) : ℚ)) * (Nat.card H : ℚ)⁻¹ = _
  rw [hmul]
  refine finsum_congr fun _ ↦ ?_
  have hprod : (Nat.card ↥(H ⊓ Subgroup.centralizer {y}) : ℚ) * (Nat.card (kConjClass H y) : ℚ) =
      (Nat.card H : ℚ) := by exact_mod_cast natCard_inf_centralizer_mul_natCard_kConjClass H y
  have hcl_ne : (Nat.card (kConjClass H y) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨y, mem_kConjClass_self⟩⟩)).ne'
  field_simp [hH_ne, hcl_ne]; exact hprod

private lemma kConjClass_subset_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (y : G) : kConjClass H y ⊆ kConjClass K y := by
  rintro v hv
  obtain ⟨h, hh⟩ := (mem_kConjClass_iff).mp hv
  exact (mem_kConjClass_iff).mpr ⟨⟨(h : G), hHK h.2⟩, hh⟩

private lemma inv_natCard_kConjClass_antitone {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) (y : G) :
    (Nat.card (kConjClass K y) : ℚ)⁻¹ ≤ (Nat.card (kConjClass H y) : ℚ)⁻¹ := by
  have hpos : (0 : ℚ) < (Nat.card (kConjClass H y) : ℚ) :=
    Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨y, mem_kConjClass_self⟩⟩)
  have hsub := kConjClass_subset_of_le hHK y
  exact inv_anti₀ hpos (Nat.cast_le.mpr
    (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)))

private lemma relCommProbAt_one_one_one_top_right_eq_sum {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    let _ := Fintype.ofFinite G
    relCommProbAt (1 : G) 1 1 H ⊤ =
      (∑ y : G, (Nat.card (kConjClass H y) : ℚ)⁻¹) / (Nat.card G : ℚ) := by
  classical
  let _ := Fintype.ofFinite G
  rw [relCommProbAt_one_one_top_right_eq_finsum_kConjClass]
  have h1 : ∀ y : G, (1 : G) * y ∈ kConjClass H y := fun _ ↦ by
    rw [one_mul]; exact mem_kConjClass_self
  simp_rw [eq_true (h1 _), finsum_true, finsum_eq_sum_of_fintype]

/-- At weight `(1, 1)` and target `1`, unscaled antitonicity holds in any finite group `G`:
`H ≤ K` implies `relCommProbAt 1 1 1 K ⊤ ≤ relCommProbAt 1 1 1 H ⊤`. -/
theorem relCommProbAt_one_one_one_top_right_anti {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    relCommProbAt (1 : G) 1 1 K ⊤ ≤ relCommProbAt (1 : G) 1 1 H ⊤ := by
  let _ := Fintype.ofFinite G
  rw [relCommProbAt_one_one_one_top_right_eq_sum K,
    relCommProbAt_one_one_one_top_right_eq_sum H]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun y _ ↦ inv_natCard_kConjClass_antitone hHK y) (Nat.cast_nonneg _)

/-- At weight `(1, 1)` and target `1`, equality in unscaled antitonicity holds for `H ≤ K` in a
finite group `G` iff `kConjClass H x = kConjClass K x` for all `x : G`. -/
theorem relCommProbAt_one_one_one_top_right_eq_iff {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    relCommProbAt (1 : G) 1 1 H ⊤ = relCommProbAt (1 : G) 1 1 K ⊤ ↔
      ∀ x : G, kConjClass H x = kConjClass K x := by
  let _ := Fintype.ofFinite G
  rw [relCommProbAt_one_one_one_top_right_eq_sum H,
    relCommProbAt_one_one_one_top_right_eq_sum K]
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [div_left_inj₀ hG_ne, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun y _ ↦ inv_natCard_kConjClass_antitone hHK y]
  refine ⟨fun hall x ↦ ?_, fun hall x _ ↦ by rw [hall x]⟩
  have hcard : Nat.card (kConjClass H x) = Nat.card (kConjClass K x) := by
    have hinv := hall x (Finset.mem_univ x)
    rw [inv_inj, Nat.cast_inj] at hinv; exact hinv.symm
  have hsub := kConjClass_subset_of_le hHK x
  let _ := Fintype.ofFinite (kConjClass H x); let _ := Fintype.ofFinite (kConjClass K x)
  have hbij : Function.Bijective (Set.inclusion hsub) :=
    (Fintype.bijective_iff_injective_and_card (Set.inclusion hsub)).mpr
      ⟨Set.inclusion_injective hsub, by simpa [← Nat.card_eq_fintype_card] using hcard⟩
  ext v
  refine ⟨fun hv ↦ hsub hv, fun hv ↦ ?_⟩
  obtain ⟨⟨u, hu⟩, hu_eq⟩ := hbij.2 ⟨v, hv⟩
  have huv : u = v := congrArg Subtype.val hu_eq; exact huv ▸ hu

/-- At weight `(1, 1)` for any target `g : G` in a finite group `G`, if
`kConjClass H x = kConjClass K x` for all `x : G`, then
`relCommProbAt g 1 1 H ⊤ = relCommProbAt g 1 1 K ⊤`. -/
theorem relCommProbAt_one_one_top_right_eq_of_kConjClass_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (heq : ∀ x : G, kConjClass H x = kConjClass K x) (g : G) :
    relCommProbAt g 1 1 H ⊤ = relCommProbAt g 1 1 K ⊤ := by
  rw [relCommProbAt_one_one_top_right_eq_finsum_kConjClass,
    relCommProbAt_one_one_top_right_eq_finsum_kConjClass]
  simp_rw [heq]

end UnscaledOneOne

/-! ### `DihedralGroup 3` counterexamples to literal subgroup monotonicity -/

section DihedralMonotonicityCounterexamples

open DihedralGroup

private lemma d3_natCard_top : Nat.card ↥(⊤ : Subgroup (DihedralGroup 3)) = 6 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card]

private lemma d3_top_nontrivial : Nontrivial (⊤ : Subgroup (DihedralGroup 3)) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_top]; decide)

private lemma d3_mem_zpowers_r_one_iff (g : DihedralGroup 3) :
    g ∈ Subgroup.zpowers (r (1 : ZMod 3)) ↔ ∃ i : ZMod 3, g = r i := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(1 : ZMod 3) * k, by rw [← hk]; dsimp only; rw [r_zpow]⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), by dsimp only; rw [zpow_natCast, r_pow, one_mul,
      ZMod.natCast_zmod_val, hi]⟩⟩

private lemma d3_zpowers_r_one_normal : (Subgroup.zpowers (r (1 : ZMod 3))).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (d3_mem_zpowers_r_one_iff n).mp hn
  rcases g with j | j
  · exact (d3_mem_zpowers_r_one_iff _).mpr ⟨i, by simp [r_mul_r, inv_r]⟩
  · exact (d3_mem_zpowers_r_one_iff _).mpr ⟨-i, by simp [sr_mul_r, sr_mul_sr, inv_sr]⟩

private lemma d3_zpowers_r_one_nontrivial : Nontrivial (Subgroup.zpowers (r (1 : ZMod 3))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_zpowers, orderOf_r_one]; decide)

private lemma d3_mem_zpowers_sr_zero_iff (g : DihedralGroup 3) :
    g ∈ Subgroup.zpowers (sr (0 : ZMod 3)) ↔ g = 1 ∨ g = sr 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    have h2 : sr (0 : ZMod 3) ^ (2 : ℤ) = 1 := by simp [sq]
    obtain ⟨q, rfl | rfl⟩ : ∃ q : ℤ, k = 2 * q ∨ k = 2 * q + 1 := ⟨k / 2, by omega⟩
    · exact Or.inl (by simp [zpow_mul, h2])
    · exact Or.inr (by simp [zpow_add, zpow_mul, h2])
  · rcases h with rfl | rfl <;> [exact Subgroup.one_mem _; exact Subgroup.mem_zpowers _]

private lemma d3_natCard_zpowers_sr_zero :
    Nat.card ↥(Subgroup.zpowers (sr (0 : ZMod 3))) = 2 := by rw [Nat.card_zpowers, orderOf_sr]

private lemma d3_zpowers_sr_zero_nontrivial : Nontrivial (Subgroup.zpowers (sr (0 : ZMod 3))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_zpowers_sr_zero]; decide)

private lemma d3_commutator_mem_zpowers_r_one (x y : DihedralGroup 3) :
    ⁅x, y⁆ ∈ Subgroup.zpowers (r (1 : ZMod 3)) := by
  rw [d3_mem_zpowers_r_one_iff]
  rcases x with i | i <;> rcases y with j | j
  · exact ⟨0, by simp [commutatorElement_def]⟩
  · exact ⟨i + i, by simp [commutatorElement_def]; ring_nf⟩
  · exact ⟨-j - j, by simp [commutatorElement_def]; ring_nf⟩
  · exact ⟨j - i + (j - i), by simp [commutatorElement_def]; ring_nf⟩

private lemma d3_comm_sr_zero_eq_r_one_iff (y : DihedralGroup 3) :
    ⁅sr (0 : ZMod 3), y⁆ = r 1 ↔ y = r 1 ∨ y = sr 2 := by
  rcases y with k | k <;> fin_cases k <;> decide

/-- On `DihedralGroup 3`, the target-`r 1` solution count for `H = ⟨sr 0⟩` and `K = ⊤` at
weight `(1, 1)` equals `2`. -/
theorem commutatorSolutionCount_r_one_zpowers_sr_zero_top_three :
    commutatorSolutionCount (r (1 : ZMod 3)) 1 1
      (Subgroup.zpowers (sr (0 : ZMod 3))) ⊤ = 2 := by
  rw [commutatorSolutionCount_def]
  have heqv : {p : (Fin 1 → Subgroup.zpowers (sr (0 : ZMod 3))) ×
        (Fin 1 → (⊤ : Subgroup (DihedralGroup 3))) //
      iteratedTupleComm 1 1 (fun i ↦ (p.1 i : DihedralGroup 3))
        (fun j ↦ (p.2 j : DihedralGroup 3)) = r 1} ≃ Bool :=
    { toFun := fun p ↦ decide ((p.1.2 0 : DihedralGroup 3) = r 1)
      invFun := fun b ↦ if b then
          ⟨(fun _ ↦ ⟨sr 0, Subgroup.mem_zpowers _⟩, fun _ ↦ ⟨r 1, Subgroup.mem_top _⟩), by
            rw [iteratedTupleComm_one_one]; decide⟩
        else
          ⟨(fun _ ↦ ⟨sr 0, Subgroup.mem_zpowers _⟩, fun _ ↦ ⟨sr 2, Subgroup.mem_top _⟩), by
            rw [iteratedTupleComm_one_one]; decide⟩
      left_inv := fun p ↦ by
        have hp : ⁅(p.1.1 0 : DihedralGroup 3), (p.1.2 0 : DihedralGroup 3)⁆ = r 1 := p.2
        have hx1 : (p.1.1 0 : DihedralGroup 3) = sr 0 := by
          rcases (d3_mem_zpowers_sr_zero_iff _).mp (p.1.1 0).2 with h1 | h1
          · rw [h1, commutatorElement_one_left] at hp; exact absurd (r.inj hp.symm) (by decide)
          · exact h1
        rw [hx1, d3_comm_sr_zero_eq_r_one_iff] at hp
        rcases hp with h2 | h2
        · simp only [h2, decide_true, ↓reduceIte]
          exact Subtype.ext (Prod.ext
            (funext fun i ↦ by rw [Fin.eq_zero i]; exact Subtype.ext hx1.symm)
            (funext fun j ↦ by rw [Fin.eq_zero j]; exact Subtype.ext h2.symm))
        · have hne : sr (2 : ZMod 3) ≠ r 1 := by decide
          simp only [h2, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Subtype.ext (Prod.ext
            (funext fun i ↦ by rw [Fin.eq_zero i]; exact Subtype.ext hx1.symm)
            (funext fun j ↦ by rw [Fin.eq_zero j]; exact Subtype.ext h2.symm))
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- On `DihedralGroup 3`, the target-`r 1` solution count for `(⊤, ⊤)` at weight `(1, 1)` equals
`9`. -/
theorem commutatorSolutionCount_r_one_top_top_three :
    commutatorSolutionCount (r (1 : ZMod 3)) 1 1 ⊤ ⊤ = 9 := by
  have hsum := sum_commutatorSolutionCount_eq (G := DihedralGroup 3) 1 1 ⊤ ⊤
  rw [d3_natCard_top, pow_one] at hsum
  have h1 := commutatorSolutionCount_one_one_one_top_top_three
  have hinv : commutatorSolutionCount (r (1 : ZMod 3)) 1 1 ⊤ ⊤ =
      commutatorSolutionCount (r (2 : ZMod 3)) 1 1 ⊤ ⊤ := by
    have hcon := commutatorSolutionCount_one_one_inv (r (1 : ZMod 3))
      (⊤ : Subgroup (DihedralGroup 3)) (⊤ : Subgroup (DihedralGroup 3))
    rwa [inv_r, show -(1 : ZMod 3) = 2 from by decide] at hcon
  have hsr : ∀ j : ZMod 3, commutatorSolutionCount (sr j) 1 1 ⊤ ⊤ = 0 := fun j ↦ by
    rw [commutatorSolutionCount_def, Nat.card_eq_zero]
    refine Or.inl ((isEmpty_subtype _).2 fun p hp ↦ ?_)
    have hmem := d3_commutator_mem_zpowers_r_one (p.1 0 : DihedralGroup 3)
      (p.2 0 : DihedralGroup 3)
    rw [iteratedTupleComm_one_one] at hp
    rw [hp] at hmem
    obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp hmem
    cases hi
  have hsplit : ∑ g : DihedralGroup 3, commutatorSolutionCount g 1 1 ⊤ ⊤ =
      (∑ j : ZMod 3, commutatorSolutionCount (r j) 1 1 ⊤ ⊤) +
        (∑ j : ZMod 3, commutatorSolutionCount (sr j) 1 1 ⊤ ⊤) := by
    rw [Fintype.sum_equiv equivSum (fun g ↦ commutatorSolutionCount g 1 1 ⊤ ⊤)
      (Sum.elim (fun j ↦ commutatorSolutionCount (r j) 1 1 ⊤ ⊤)
        (fun j ↦ commutatorSolutionCount (sr j) 1 1 ⊤ ⊤))
      (fun x ↦ by rcases x with j | j <;> rfl), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hsplit, Finset.sum_eq_zero (fun j _ ↦ hsr j), add_zero, huniv3] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    zero_ne_one, or_self, not_false_eq_true, show (0 : ZMod 3) ≠ 2 from by decide,
    show (1 : ZMod 3) ≠ 2 from by decide, r_zero, h1, ← hinv] at hsum
  omega

/-- On `DihedralGroup 3`, there exist nontrivial subgroups `H ≤ K` and an element `g` such that
`relCommProbAt g 1 1 H ⊤ = 1 / 6 < 1 / 4 = relCommProbAt g 1 1 K ⊤`, refuting unscaled
antitonicity for `g ≠ 1`. -/
theorem exists_relCommProbAt_one_one_top_right_lt_of_le :
    ∃ (H K : Subgroup (DihedralGroup 3)) (g : DihedralGroup 3),
      H ≤ K ∧ Nontrivial H ∧ Nontrivial K ∧
      relCommProbAt g 1 1 H ⊤ = 1 / 6 ∧
      relCommProbAt g 1 1 K ⊤ = 1 / 4 ∧
      relCommProbAt g 1 1 H ⊤ < relCommProbAt g 1 1 K ⊤ := by
  let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (sr (0 : ZMod 3))
  have hH : relCommProbAt (r 1) 1 1 H ⊤ = 1 / 6 := by
    rw [relCommProbAt_def, commutatorSolutionCount_r_one_zpowers_sr_zero_top_three,
      d3_natCard_zpowers_sr_zero, d3_natCard_top]; norm_num
  have hK : relCommProbAt (r (1 : ZMod 3)) 1 1 (⊤ : Subgroup (DihedralGroup 3)) ⊤ =
      1 / 4 := by
    rw [relCommProbAt_def, commutatorSolutionCount_r_one_top_top_three, d3_natCard_top]
    norm_num
  refine ⟨H, ⊤, r 1, le_top, d3_zpowers_sr_zero_nontrivial, d3_top_nontrivial, hH, hK, ?_⟩
  rw [hH, hK]; norm_num

/-- On `DihedralGroup 3`, there exist nontrivial subgroups `H ≤ K` (`H` normal) and `g` such that
`relCommProbAt g 1 1 H ⊤ = 0 = relCommProbAt g 1 1 K ⊤`, while
`kConjClass H (r 1) ≠ kConjClass K (r 1)`. -/
theorem exists_relCommProbAt_one_one_top_right_eq_and_kConjClass_ne :
    ∃ (H K : Subgroup (DihedralGroup 3)) (g : DihedralGroup 3),
      H ≤ K ∧ H.Normal ∧ Nontrivial H ∧ Nontrivial K ∧
      relCommProbAt g 1 1 H ⊤ = 0 ∧
      relCommProbAt g 1 1 K ⊤ = 0 ∧
      relCommProbAt g 1 1 H ⊤ = relCommProbAt g 1 1 K ⊤ ∧
      ∃ x : DihedralGroup 3, kConjClass H x ≠ kConjClass K x := by
  let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (r (1 : ZMod 3))
  have hnot : ∀ L : Subgroup (DihedralGroup 3), sr 0 ∉ commutatorImageSet 1 1 L ⊤ := by
    rintro L ⟨x, y, hxy⟩
    have hmem := d3_commutator_mem_zpowers_r_one (x 0 : DihedralGroup 3) (y 0 : DihedralGroup 3)
    rw [iteratedTupleComm_one_one] at hxy; rw [hxy] at hmem
    obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp hmem
    have hg_eq : r i = sr 0 := hi.symm; cases hg_eq
  have hH0 : relCommProbAt (sr 0) 1 1 H ⊤ = 0 :=
    (relCommProbAt_eq_zero_iff (sr 0) 1 1 H ⊤).mpr (hnot H)
  have hK0 : relCommProbAt (sr 0) 1 1 ⊤ ⊤ = 0 :=
    (relCommProbAt_eq_zero_iff (sr 0) 1 1 ⊤ ⊤).mpr (hnot ⊤)
  have hne : kConjClass H (r 1) ≠ kConjClass ⊤ (r 1) := by
    intro heq
    have hmemK : r (2 : ZMod 3) ∈ kConjClass ⊤ (r 1) :=
      (mem_kConjClass_iff).mpr ⟨⟨sr 0, trivial⟩, by
        simp only [sr_mul_r, zero_add, inv_sr, sr_mul_sr, zero_sub, r.injEq]; decide⟩
    rw [← heq, mem_kConjClass_iff] at hmemK
    obtain ⟨h, hh⟩ := hmemK
    obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp h.2
    rw [hi, inv_r, r_mul_r, r_mul_r] at hh
    have h12 : (1 : ZMod 3) = 2 := by
      calc (1 : ZMod 3) = i + 1 + -i := by ring
        _ = 2 := r.inj hh
    exact absurd h12 (by decide)
  refine ⟨H, ⊤, sr 0, le_top, d3_zpowers_r_one_normal, d3_zpowers_r_one_nontrivial,
    d3_top_nontrivial, hH0, hK0, hH0.trans hK0.symm, ⟨r 1, hne⟩⟩

end DihedralMonotonicityCounterexamples

/-! ### General quotient upper bounds and exact equality criteria -/

section QuotientBounds

private def quotientTupleHom {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (n m : ℕ) (H K : Subgroup G) :
    ((Fin n → H) × (Fin m → K)) →*
      ((Fin n → H.map (QuotientGroup.mk' N)) × (Fin m → K.map (QuotientGroup.mk' N))) where
  toFun p :=
    (fun i ↦ ⟨QuotientGroup.mk' N (p.1 i : G), Subgroup.mem_map_of_mem _ (p.1 i).2⟩,
     fun j ↦ ⟨QuotientGroup.mk' N (p.2 j : G), Subgroup.mem_map_of_mem _ (p.2 j).2⟩)
  map_one' := Prod.ext
    (funext fun _ ↦ Subtype.ext (map_one (QuotientGroup.mk' N)))
    (funext fun _ ↦ Subtype.ext (map_one (QuotientGroup.mk' N)))
  map_mul' _ _ := Prod.ext
    (funext fun _ ↦ Subtype.ext (map_mul (QuotientGroup.mk' N) _ _))
    (funext fun _ ↦ Subtype.ext (map_mul (QuotientGroup.mk' N) _ _))

private lemma quotientTupleHom_surjective {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (n m : ℕ) (H K : Subgroup G) :
    Function.Surjective (quotientTupleHom N n m H K) := by
  classical
  intro w
  refine ⟨(fun i ↦ ⟨Classical.choose (Subgroup.mem_map.mp (w.1 i).2),
      (Classical.choose_spec (Subgroup.mem_map.mp (w.1 i).2)).1⟩,
    fun j ↦ ⟨Classical.choose (Subgroup.mem_map.mp (w.2 j).2),
      (Classical.choose_spec (Subgroup.mem_map.mp (w.2 j).2)).1⟩), ?_⟩
  exact Prod.ext
    (funext fun i ↦ Subtype.ext (Classical.choose_spec (Subgroup.mem_map.mp (w.1 i).2)).2)
    (funext fun j ↦ Subtype.ext (Classical.choose_spec (Subgroup.mem_map.mp (w.2 j).2)).2)

private lemma natCard_domain_eq_ker_mul_codomain {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (n m : ℕ) (H K : Subgroup G) :
    Nat.card H ^ n * Nat.card K ^ m =
      Nat.card (quotientTupleHom N n m H K).ker *
        (Nat.card (H.map (QuotientGroup.mk' N)) ^ n *
          Nat.card (K.map (QuotientGroup.mk' N)) ^ m) := by
  let Φ := quotientTupleHom N n m H K
  have hlag := Subgroup.card_mul_index Φ.ker
  rw [Subgroup.index_eq_card, Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective Φ (quotientTupleHom_surjective N n m H K)).toEquiv,
    Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin] at hlag
  exact hlag.symm

private lemma natCard_fiber_quotientTupleHom {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (n m : ℕ) (H K : Subgroup G)
    (w : (Fin n → H.map (QuotientGroup.mk' N)) × (Fin m → K.map (QuotientGroup.mk' N))) :
    Nat.card {p : (Fin n → H) × (Fin m → K) // quotientTupleHom N n m H K p = w} =
      Nat.card (quotientTupleHom N n m H K).ker := by
  let Φ := quotientTupleHom N n m H K
  obtain ⟨p₀, hp₀⟩ := quotientTupleHom_surjective N n m H K w
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p₀⁻¹ * p.1, by rw [MonoidHom.mem_ker, map_mul, map_inv, hp₀, p.2,
        inv_mul_cancel]⟩
      invFun := fun k ↦ ⟨p₀ * k.1, by rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one, hp₀]⟩
      left_inv := fun p ↦ Subtype.ext (mul_inv_cancel_left p₀ p.1)
      right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left p₀ k.1) }

private lemma commutatorSolutionCount_eq_sum_fibers {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (n m : ℕ) (H K : Subgroup G) :
    let q := QuotientGroup.mk' N
    let Φ := quotientTupleHom N n m H K
    let _ := Fintype.ofFinite {w : (Fin n → H.map q) × (Fin m → K.map q) //
      iteratedTupleComm n m (fun i ↦ (w.1 i : G ⧸ N)) (fun j ↦ (w.2 j : G ⧸ N)) = q g}
    commutatorSolutionCount g n m H K =
      ∑ w : {w : (Fin n → H.map q) × (Fin m → K.map q) //
          iteratedTupleComm n m (fun i ↦ (w.1 i : G ⧸ N)) (fun j ↦ (w.2 j : G ⧸ N)) = q g},
        Nat.card {p : (Fin n → H) × (Fin m → K) //
          Φ p = w.1 ∧ iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} := by
  classical
  let q := QuotientGroup.mk' N
  let Φ := quotientTupleHom N n m H K
  let _ := Fintype.ofFinite {w : (Fin n → H.map q) × (Fin m → K.map q) //
    iteratedTupleComm n m (fun i ↦ (w.1 i : G ⧸ N)) (fun j ↦ (w.2 j : G ⧸ N)) = q g}
  have heqv : {p : (Fin n → H) × (Fin m → K) //
        iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} ≃
      Σ w : {w : (Fin n → H.map q) × (Fin m → K.map q) //
          iteratedTupleComm n m (fun i ↦ (w.1 i : G ⧸ N)) (fun j ↦ (w.2 j : G ⧸ N)) = q g},
        {p : (Fin n → H) × (Fin m → K) //
          Φ p = w.1 ∧ iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} :=
    { toFun := fun p ↦ ⟨⟨Φ p.1, by
        have hm := congrArg q p.2; rwa [map_iteratedTupleComm] at hm⟩, ⟨p.1, rfl, p.2⟩⟩
      invFun := fun s ↦ ⟨s.2.1, s.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hp1, _⟩⟩ ↦ Sigma.ext (Subtype.ext hp1)
        (by refine (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hp1])).mpr rfl) }
  rw [commutatorSolutionCount_def, Nat.card_congr heqv, Nat.card_sigma]

private lemma natCard_domain_cast_eq {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (n m : ℕ) (H K : Subgroup G) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) =
      (Nat.card (quotientTupleHom N n m H K).ker : ℚ) *
        ((Nat.card (H.map (QuotientGroup.mk' N)) : ℚ) ^ n *
          (Nat.card (K.map (QuotientGroup.mk' N)) : ℚ) ^ m) := by
  exact_mod_cast natCard_domain_eq_ker_mul_codomain N n m H K

/-- Unconditional quotient upper bound on `relCommProbAt`: for any normal subgroup `N` of a
finite group `G` and arbitrary subgroups `H K : Subgroup G`, passing to the quotient `G ⧸ N` cannot
decrease `relCommProbAt`. -/
theorem relCommProbAt_le_map_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt g n m H K ≤
      relCommProbAt (QuotientGroup.mk' N g) n m
        (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) := by
  classical
  let q := QuotientGroup.mk' N; let Φ := quotientTupleHom N n m H K
  let SolDown := {w : (Fin n → H.map q) × (Fin m → K.map q) //
    iteratedTupleComm n m (fun i ↦ (w.1 i : G ⧸ N)) (fun j ↦ (w.2 j : G ⧸ N)) = q g}
  let _ := Fintype.ofFinite SolDown
  have hfib : ∀ w : SolDown,
      Nat.card {p : (Fin n → H) × (Fin m → K) //
          Φ p = w.1 ∧ iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} ≤
        Nat.card Φ.ker := fun w ↦ by
    rw [← natCard_fiber_quotientTupleHom N n m H K w.1]
    exact Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, p.2.1⟩)
      fun p₁ p₂ h ↦ Subtype.ext (congrArg (fun x : {p // Φ p = w.1} ↦ x.1) h)
  have hcnt : commutatorSolutionCount g n m H K ≤
      commutatorSolutionCount (q g) n m (H.map q) (K.map q) * Nat.card Φ.ker := by
    rw [commutatorSolutionCount_eq_sum_fibers N g n m H K]
    refine (Finset.sum_le_sum fun w _ ↦ hfib w).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ← commutatorSolutionCount_def]
  have hker_pos : (0 : ℚ) < (Nat.card Φ.ker : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hden_pos : (0 : ℚ) < (Nat.card (H.map q) : ℚ) ^ n * (Nat.card (K.map q) : ℚ) ^ m :=
    mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)
  rw [relCommProbAt_def, relCommProbAt_def, natCard_domain_cast_eq N n m H K,
    div_le_div_iff₀ (mul_pos hker_pos hden_pos) hden_pos]
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcnt) hden_pos.le
  push_cast at hmul; linarith

private lemma map_top_mk' {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (⊤ : Subgroup G).map (QuotientGroup.mk' N) = ⊤ :=
  Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)

/-- Right-top specialization of `relCommProbAt_le_map_quotient`: for any normal subgroup
`N` and arbitrary subgroup `H` of a finite group `G`, `relCommProbAt g n m H ⊤` is bounded above
by `relCommProbAt (QuotientGroup.mk' N g) n m (H.map (QuotientGroup.mk' N)) ⊤`. -/
theorem relCommProbAt_top_right_le_map_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (n m : ℕ) (H : Subgroup G) :
    relCommProbAt g n m H ⊤ ≤
      relCommProbAt (QuotientGroup.mk' N g) n m (H.map (QuotientGroup.mk' N)) ⊤ := by
  simpa only [map_top_mk'] using relCommProbAt_le_map_quotient N g n m H ⊤

/-- Full-group quotient upper bound for `relCommProbAt`: for any normal subgroup `N` of a
finite group `G`, `relCommProbAt g n m ⊤ ⊤ ≤ relCommProbAt (QuotientGroup.mk' N g) n m ⊤ ⊤`. -/
theorem relCommProbAt_top_top_le_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (n m : ℕ) :
    relCommProbAt g n m ⊤ ⊤ ≤ relCommProbAt (QuotientGroup.mk' N g) n m ⊤ ⊤ := by
  simpa only [map_top_mk'] using relCommProbAt_top_right_le_map_quotient N g n m ⊤

/-- Weight-`(1, 1)` full-group quotient upper bound: for any normal subgroup `N` of a finite group
`G`, `relCommProbAt g 1 1 ⊤ ⊤ ≤ relCommProbAt (QuotientGroup.mk' N g) 1 1 ⊤ ⊤`. -/
theorem relCommProbAt_one_one_top_top_le_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) :
    relCommProbAt g 1 1 ⊤ ⊤ ≤ relCommProbAt (QuotientGroup.mk' N g) 1 1 ⊤ ⊤ :=
  relCommProbAt_top_top_le_quotient N g 1 1

/-- General quotient upper bound for `Group.multRelCommProb`: for any normal subgroup `N` and
subgroups `H K` of a finite group `G`, `multRelCommProb n H K` is bounded above by
`multRelCommProb n (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N))`. -/
theorem multRelCommProb_le_map_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (n : ℕ) (H K : Subgroup G) :
    multRelCommProb n H K ≤
      multRelCommProb n (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) := by
  rw [← relCommProbAt_one_one_right, ← relCommProbAt_one_one_right, ← map_one (QuotientGroup.mk' N)]
  exact relCommProbAt_le_map_quotient N 1 n 1 H K

/-- Right-top quotient upper bound for `Group.multRelCommProb`: for any normal subgroup `N` and
arbitrary subgroup `H` of a finite group `G`,
`multRelCommProb n H ⊤ ≤ multRelCommProb n (H.map (QuotientGroup.mk' N)) ⊤`. -/
theorem multRelCommProb_top_right_le_map_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (n : ℕ) (H : Subgroup G) :
    multRelCommProb n H ⊤ ≤ multRelCommProb n (H.map (QuotientGroup.mk' N)) ⊤ := by
  simpa only [map_top_mk'] using multRelCommProb_le_map_quotient N n H ⊤

/-- Quotient equality under trivial intersection with `bipartiteIteratedComm`: if
`N ⊓ bipartiteIteratedComm n m H K = ⊥` and `g ∈ bipartiteIteratedComm n m H K`,
then `relCommProbAt g n m H K` equals the quotient probability at `QuotientGroup.mk' N g`
for `(H.map (QuotientGroup.mk' N))` and `(K.map (QuotientGroup.mk' N))`. -/
theorem relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {g : G} {n m : ℕ}
    {H K : Subgroup G} (hdisj : N ⊓ bipartiteIteratedComm n m H K = ⊥)
    (hg : g ∈ bipartiteIteratedComm n m H K) :
    relCommProbAt g n m H K =
      relCommProbAt (QuotientGroup.mk' N g) n m
        (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) := by
  classical
  let q := QuotientGroup.mk' N; let Φ := quotientTupleHom N n m H K
  let SolDown := {w : (Fin n → H.map q) × (Fin m → K.map q) //
    iteratedTupleComm n m (fun i ↦ (w.1 i : G ⧸ N)) (fun j ↦ (w.2 j : G ⧸ N)) = q g}
  let _ := Fintype.ofFinite SolDown
  have hfib : ∀ w : SolDown,
      Nat.card {p : (Fin n → H) × (Fin m → K) //
          Φ p = w.1 ∧ iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} =
        Nat.card Φ.ker := fun w ↦ by
    rw [← natCard_fiber_quotientTupleHom N n m H K w.1]
    refine Nat.card_congr ⟨fun p ↦ ⟨p.1, p.2.1⟩, fun p ↦ ⟨p.1, p.2, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hq_eq : q (iteratedTupleComm n m (fun i ↦ (p.1.1 i : G)) (fun j ↦ (p.1.2 j : G))) =
        q g := by
      rw [map_iteratedTupleComm]
      change iteratedTupleComm n m (fun i ↦ ((Φ p.1).1 i : G ⧸ N))
          (fun j ↦ ((Φ p.1).2 j : G ⧸ N)) = q g
      rw [p.2]; exact w.2
    have hker : iteratedTupleComm n m (fun i ↦ (p.1.1 i : G)) (fun j ↦ (p.1.2 j : G)) * g⁻¹ ∈
        N :=
      (QuotientGroup.ker_mk' N).le (by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        exact mul_inv_eq_one.mpr hq_eq)
    have hcomm : iteratedTupleComm n m (fun i ↦ (p.1.1 i : G)) (fun j ↦ (p.1.2 j : G)) * g⁻¹ ∈
        bipartiteIteratedComm n m H K :=
      Subgroup.mul_mem _ (iteratedTupleComm_mem_bipartiteIteratedComm
        (fun i ↦ (p.1.1 i).2) (fun j ↦ (p.1.2 j).2)) (Subgroup.inv_mem _ hg)
    exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hdisj ▸ ⟨hker, hcomm⟩))
  have hcnt : commutatorSolutionCount g n m H K =
      commutatorSolutionCount (q g) n m (H.map q) (K.map q) * Nat.card Φ.ker := by
    rw [commutatorSolutionCount_eq_sum_fibers N g n m H K]
    refine (Finset.sum_congr rfl fun w _ ↦ hfib w).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ← commutatorSolutionCount_def]
  have hker_ne : (Nat.card Φ.ker : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [relCommProbAt_def, relCommProbAt_def, hcnt, natCard_domain_cast_eq N n m H K, Nat.cast_mul,
    mul_comm _ (Nat.card Φ.ker : ℚ)]
  exact mul_div_mul_left _ _ hker_ne

/-- Target-`1` quotient equality under `N ⊓ bipartiteIteratedComm n m H K = ⊥` in any
finite group `G`. -/
theorem relCommProbAt_one_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (n m : ℕ) (H K : Subgroup G)
    (hdisj : N ⊓ bipartiteIteratedComm n m H K = ⊥) :
    relCommProbAt (1 : G) n m H K =
      relCommProbAt (1 : G ⧸ N) n m
        (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) := by
  rw [← map_one (QuotientGroup.mk' N)]
  exact relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot N hdisj
    (Subgroup.one_mem _)

/-- Right-top quotient equality under `N ⊓ bipartiteIteratedComm n m H ⊤ = ⊥` and
`g ∈ bipartiteIteratedComm n m H ⊤` in any finite group `G`. -/
theorem relCommProbAt_top_right_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {g : G} {n m : ℕ}
    {H : Subgroup G} (hdisj : N ⊓ bipartiteIteratedComm n m H ⊤ = ⊥)
    (hg : g ∈ bipartiteIteratedComm n m H ⊤) :
    relCommProbAt g n m H ⊤ =
      relCommProbAt (QuotientGroup.mk' N g) n m (H.map (QuotientGroup.mk' N)) ⊤ := by
  simpa only [map_top_mk'] using
    relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot N hdisj hg

private lemma mem_bipartiteIteratedComm_of_mem_image {G : Type*} [Group G] {g : G} {n m : ℕ}
    {H K : Subgroup G} (hg : g ∈ commutatorImageSet n m H K) :
    g ∈ bipartiteIteratedComm n m H K := by
  obtain ⟨x, y, hxy⟩ := (mem_commutatorImageSet_iff).mp hg
  exact hxy ▸ iteratedTupleComm_mem_bipartiteIteratedComm (fun i ↦ (x i).2) (fun j ↦ (y j).2)

/-- Sharp quotient equality criterion under `N ⊓ bipartiteIteratedComm n m H K = ⊥`:
`relCommProbAt g n m H K` equals the quotient value iff quotient realizability of
`QuotientGroup.mk' N g` implies `g ∈ bipartiteIteratedComm n m H K`. -/
theorem relCommProbAt_eq_map_quotient_iff_mem_bipartiteIteratedComm
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {g : G} {n m : ℕ}
    {H K : Subgroup G} (hdisj : N ⊓ bipartiteIteratedComm n m H K = ⊥) :
    relCommProbAt g n m H K =
        relCommProbAt (QuotientGroup.mk' N g) n m
          (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) ↔
      QuotientGroup.mk' N g ∈
          commutatorImageSet n m (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) →
        g ∈ bipartiteIteratedComm n m H K := by
  refine ⟨fun heq hq ↦ ?_, fun himp ↦ ?_⟩
  · have hpos : relCommProbAt g n m H K ≠ 0 := by
      rw [heq]; rwa [ne_eq, relCommProbAt_eq_zero_iff, not_not]
    rw [ne_eq, relCommProbAt_eq_zero_iff, not_not] at hpos
    exact mem_bipartiteIteratedComm_of_mem_image hpos
  · by_cases hq : QuotientGroup.mk' N g ∈
        commutatorImageSet n m (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N))
    · exact relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot N hdisj (himp hq)
    · have h0 := (relCommProbAt_eq_zero_iff _ _ _ _ _).mpr hq
      linarith [relCommProbAt_le_map_quotient N g n m H K, relCommProbAt_nonneg g n m H K]

/-- Sharp quotient equality criterion under `N ⊓ bipartiteIteratedComm n m H K = ⊥`:
`relCommProbAt g n m H K` equals the quotient value iff quotient realizability of
`QuotientGroup.mk' N g` implies ambient realizability of `g`. -/
theorem relCommProbAt_eq_map_quotient_iff_of_inf_bipartiteIteratedComm_eq_bot
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {g : G} {n m : ℕ}
    {H K : Subgroup G} (hdisj : N ⊓ bipartiteIteratedComm n m H K = ⊥) :
    relCommProbAt g n m H K =
        relCommProbAt (QuotientGroup.mk' N g) n m
          (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) ↔
      QuotientGroup.mk' N g ∈
          commutatorImageSet n m (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) →
        g ∈ commutatorImageSet n m H K := by
  refine ⟨fun heq hq ↦ ?_, fun himp ↦ (relCommProbAt_eq_map_quotient_iff_mem_bipartiteIteratedComm
      N hdisj).mpr fun hq ↦ mem_bipartiteIteratedComm_of_mem_image (himp hq)⟩
  have hne : relCommProbAt g n m H K ≠ 0 := by
    rw [heq]; rwa [ne_eq, relCommProbAt_eq_zero_iff, not_not]
  rwa [ne_eq, relCommProbAt_eq_zero_iff, not_not] at hne

end QuotientBounds

/-! ### Counterexamples to literal quotient equality outside `[_n H, _m G]` -/

section QuotientEqualityCounterexamples

open DihedralGroup

private lemma prod_zmod_two_commutator_mem (a b : DihedralGroup 3 × Multiplicative (ZMod 2)) :
    ⁅a, b⁆ ∈ (⊤ : Subgroup (DihedralGroup 3)).prod (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
  ⟨trivial, commutatorElement_eq_one_iff_commute.mpr (mul_comm a.2 b.2)⟩

private lemma prod_zmod_two_bot_prod_top_normal :
    ((⊥ : Subgroup (DihedralGroup 3)).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hn1 : n.1 = 1 := Subgroup.mem_bot.mp hn.1
  exact ⟨by simp [hn1], trivial⟩

private lemma prod_zmod_two_bot_prod_top_nontrivial :
    Nontrivial ((⊥ : Subgroup (DihedralGroup 3)).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))) :=
  ⟨⟨1, ⟨rfl, trivial⟩⟩, ⟨(1, Multiplicative.ofAdd 1), ⟨rfl, trivial⟩⟩, fun h ↦ absurd
    (congrArg (fun p : ↥((⊥ : Subgroup (DihedralGroup 3)).prod
      (⊤ : Subgroup (Multiplicative (ZMod 2)))) ↦ (p.1 : _).2) h) (by decide)⟩

/-- On the non-abelian group `DihedralGroup 3 × Multiplicative (ZMod 2)`, there exist a
nontrivial normal subgroup `N`, a subgroup `H` with `N ≤ H` and `⁅H, ⊤⁆ ≠ ⊥`, and an element `g`
such that `N ⊓ bipartiteIteratedComm 1 1 H ⊤ = ⊥`, yet
`relCommProbAt g 1 1 H ⊤ = 0` while the quotient probability at `QuotientGroup.mk' N g` is
strictly positive. -/
theorem exists_relCommProbAt_quotient_ne_of_normal_le :
    ∃ (N H : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)))
      (hN : N.Normal) (g : DihedralGroup 3 × Multiplicative (ZMod 2)),
      N ≤ H ∧ Nontrivial N ∧
      ⁅H, (⊤ : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)))⁆ ≠ ⊥ ∧
      N ⊓ bipartiteIteratedComm 1 1 H ⊤ = ⊥ ∧
      relCommProbAt g 1 1 H ⊤ = 0 ∧
      0 < relCommProbAt (@QuotientGroup.mk' _ _ N hN g) 1 1
        (H.map (@QuotientGroup.mk' _ _ N hN)) ⊤ ∧
      relCommProbAt g 1 1 H ⊤ ≠
        relCommProbAt (@QuotientGroup.mk' _ _ N hN g) 1 1
          (H.map (@QuotientGroup.mk' _ _ N hN)) ⊤ := by
  let N : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)) :=
    (⊥ : Subgroup (DihedralGroup 3)).prod ⊤
  let H : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)) := ⊤
  let g : DihedralGroup 3 × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd (1 : ZMod 2))
  have hN : N.Normal := prod_zmod_two_bot_prod_top_normal
  have hcomm_ne : ⁅H, (⊤ : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)))⁆ ≠ ⊥ := by
    intro hbot
    have hmem : ⁅((r (1 : ZMod 3), (1 : Multiplicative (ZMod 2)))),
        ((sr (0 : ZMod 3), (1 : Multiplicative (ZMod 2))))⁆ ∈
        ⁅H, (⊤ : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)))⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ = 1 := congrArg Prod.fst hmem
    have hval : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ = r (2 : ZMod 3) := by
      simp [commutatorElement_def]; ring_nf
    exact absurd (r.inj (hval.symm.trans h1)) (by decide)
  have hle_comm : bipartiteIteratedComm 1 1 H ⊤ ≤
      (⊤ : Subgroup (DihedralGroup 3)).prod (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [bipartiteIteratedComm_one_one, Subgroup.commutator_le]
    exact fun a _ b _ ↦ prod_zmod_two_commutator_mem a b
  have hdisj : N ⊓ bipartiteIteratedComm 1 1 H ⊤ = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    exact fun _ ⟨huN, huC⟩ ↦ Prod.ext (Subgroup.mem_bot.mp huN.1)
      (Subgroup.mem_bot.mp (hle_comm huC).2)
  have hg0 : relCommProbAt g 1 1 H ⊤ = 0 := by
    rw [relCommProbAt_eq_zero_iff]
    rintro ⟨x, y, hxy⟩
    have hmem := hle_comm (hxy ▸ iteratedTupleComm_mem_bipartiteIteratedComm
      (fun i ↦ (x i).2) (fun j ↦ (y j).2))
    exact absurd (Subgroup.mem_bot.mp hmem.2 : g.2 = 1) (by decide)
  have hq : @QuotientGroup.mk' _ _ N hN g = 1 :=
    (@QuotientGroup.eq_one_iff _ _ N hN g).mpr ⟨rfl, trivial⟩
  have hpos : 0 < relCommProbAt (@QuotientGroup.mk' _ _ N hN g) 1 1
      (H.map (@QuotientGroup.mk' _ _ N hN)) ⊤ := by
    rw [hq]; exact relCommProbAt_pos_one 1 1 _ ⊤
  refine ⟨N, H, hN, g, le_top, prod_zmod_two_bot_prod_top_nontrivial, hcomm_ne, hdisj, hg0,
    hpos, by rw [hg0]; exact hpos.ne⟩

/-- On the non-abelian group `DihedralGroup 3 × Multiplicative (ZMod 2)`, there exist a
nontrivial normal subgroup `N`, a subgroup `H` satisfying both `H ≤ N` and `N ≤ H` (`H = N`), and
an element `g` such that `N ⊓ bipartiteIteratedComm 1 1 H ⊤ = ⊥`, yet
`relCommProbAt g 1 1 H ⊤ = 0` whereas the quotient value at `QuotientGroup.mk' N g` is `1`. -/
theorem exists_relCommProbAt_quotient_ne_of_le_normal :
    ∃ (N H : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)))
      (hN : N.Normal) (g : DihedralGroup 3 × Multiplicative (ZMod 2)),
      H ≤ N ∧ N ≤ H ∧ Nontrivial N ∧ Nontrivial H ∧
      N ⊓ bipartiteIteratedComm 1 1 H ⊤ = ⊥ ∧
      relCommProbAt g 1 1 H ⊤ = 0 ∧
      relCommProbAt (@QuotientGroup.mk' _ _ N hN g) 1 1
        (H.map (@QuotientGroup.mk' _ _ N hN)) ⊤ = 1 ∧
      relCommProbAt g 1 1 H ⊤ ≠
        relCommProbAt (@QuotientGroup.mk' _ _ N hN g) 1 1
          (H.map (@QuotientGroup.mk' _ _ N hN)) ⊤ := by
  let N : Subgroup (DihedralGroup 3 × Multiplicative (ZMod 2)) :=
    (⊥ : Subgroup (DihedralGroup 3)).prod ⊤
  let g : DihedralGroup 3 × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd (1 : ZMod 2))
  have hN : N.Normal := prod_zmod_two_bot_prod_top_normal
  have hcomm_bot : bipartiteIteratedComm 1 1 N ⊤ = ⊥ := by
    rw [bipartiteIteratedComm_one_one, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a ha; rw [Subgroup.mem_centralizer_iff]; intro b _
    exact Prod.ext (by simp [Subgroup.mem_bot.mp ha.1]) (mul_comm b.2 a.2)
  have hdisj : N ⊓ bipartiteIteratedComm 1 1 N ⊤ = ⊥ := by rw [hcomm_bot, inf_bot_eq]
  have hg0 : relCommProbAt g 1 1 N ⊤ = 0 := by
    rw [relCommProbAt_eq_zero_iff]
    rintro ⟨x, y, hxy⟩
    have hmem := iteratedTupleComm_mem_bipartiteIteratedComm (H := N) (K := ⊤)
      (fun i ↦ (x i).2) (fun j ↦ (y j).2)
    rw [hxy, hcomm_bot, Subgroup.mem_bot] at hmem
    exact absurd (congrArg Prod.snd hmem) (by decide)
  have hq : @QuotientGroup.mk' _ _ N hN g = 1 :=
    (@QuotientGroup.eq_one_iff _ _ N hN g).mpr ⟨rfl, trivial⟩
  have hmap : N.map (@QuotientGroup.mk' _ _ N hN) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, hxN, rfl⟩
    exact Subgroup.mem_bot.mpr ((@QuotientGroup.eq_one_iff _ _ N hN x).mpr hxN)
  have h1 : relCommProbAt (@QuotientGroup.mk' _ _ N hN g) 1 1
      (N.map (@QuotientGroup.mk' _ _ N hN)) ⊤ = 1 := by
    rw [hq, hmap]
    exact relCommProbAt_one_eq_one_of_bipartiteIteratedComm_eq_bot
      (bipartiteIteratedComm_bot_left (by decide) 1 ⊤)
  refine ⟨N, N, hN, g, le_rfl, le_rfl, prod_zmod_two_bot_prod_top_nontrivial,
    prod_zmod_two_bot_prod_top_nontrivial, hdisj, hg0, h1, by rw [hg0, h1]; norm_num⟩

end QuotientEqualityCounterexamples

end Papers.arxiv_1004_0934
