/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.Graph.Galois
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.GaussLemma
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Two criteria for the square of a graph's spectral radius not to be a cyclotomic integer

This file proves the two general criteria used to treat the three graph families of
Example 10.1.9 and Corollary 10.1.10 of Calegari, Morrison, Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2). Both concern a finite connected bipartite graph
`G` with a vertex `w₀` such that `G \ {w₀}` has spectral radius at most `2`, so that `G` has at
most one eigenvalue larger than `2`. Writing the characteristic polynomial of `G` as
`X ^ (|W| % 2) * Q(X ^ 2)` and `Q = R * S` with `S` free of roots `2 + ζ + ζ⁻¹` (`ζ` a root of
unity), the factor `S` is the "Salem factor" of Remark 10.1.7 (as a polynomial in `y = x ^ 2`).

## Main results

* `hensel_not_isCyclotomicInt_of_zmod_roots`: if a monic `S : ℤ[X]`, irreducible over `ℚ`, has
  modulo a prime `p` at least one root, only simple roots, and fewer than `S.natDegree` roots,
  then no complex root of `S` is a cyclotomic integer. This criterion is not stated in the
  paper; it is how the finitely many small cases of Corollary 10.1.10, which the paper handles
  by explicit enumeration, are certified here.
* `extendGraph_isBipartite`, `extendGraph_induce_ne_spectralRadius_le_two`: the hypotheses on
  `G` above are inherited by `extendGraph Γ v m` (the paper's `Γ_n`, `n = |V| + m`) from `Γ`.
* `bipartite_abs_adjEigenvalues_le_two_of_ne_ends`: all eigenvalues of `G` other than the
  largest and the smallest lie in `[-2, 2]`.
* `bipartite_salem_factor_properties`: `2 < ρ(G)`, `S(ρ(G) ^ 2) = 0`, `S` is irreducible over
  `ℚ`, and `ρ(G)` is a simple eigenvalue (the bipartite case of Remark 10.1.7).
* `bipartite_salem_large_deg_not_isCyclotomicInt`: if moreover `48 < S.natDegree` and
  `∑ (λ ^ 2 - 2) ^ 2 < (9 / 4) * (2 * S.natDegree)`, then `ρ(G) ^ 2` is not a cyclotomic
  integer. This is the closing argument of the proof of Theorem 10.0.1 (via Corollary 9.0.3),
  specialised to the bipartite Salem situation.

## Implementation notes

In the paper the exceptional values of Corollary 9.0.3 are excluded as soon as the Salem factor
has degree larger than `7`. Here the coarser sufficient condition `48 < S.natDegree` is used,
matching `nine_fourths_le_normTrace_or_card_conjFinset_le_of_real`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### The Hensel criterion -/

private lemma padic_norm_finset_sum_lt {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    {f : ι → ℚ_[p]} {B : ℝ} (hB : 0 < B) (hf : ∀ i ∈ s, ‖f i‖ < B) :
    ‖∑ i ∈ s, f i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ‖f a‖ < B := hf a (Finset.mem_insert_self a s)
    have h2 : ‖∑ i ∈ s, f i‖ < B := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h1 h2)

private lemma padic_norm_le_one_of_monic_int_root {p : ℕ} [Fact p.Prime] {S : ℤ[X]}
    (hmon : S.Monic) {r : ℚ_[p]} (hr : Polynomial.aeval r S = 0) :
    ‖r‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hS_pos : 0 < S.natDegree := by
    by_contra h0
    have hdeg0 : S.natDegree = 0 := by omega
    have hS1 : S = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg0
    rw [hS1, map_one] at hr
    exact one_ne_zero hr
  set d := S.natDegree
  have hsum : r ^ d + ∑ i ∈ Finset.range d, ((S.coeff i : ℤ) : ℚ_[p]) * r ^ i = 0 := by
    have hev := hr
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hev
    rw [Finset.sum_range_succ, hmon.coeff_natDegree, map_one, one_mul, add_comm] at hev
    simpa [d] using hev
  have hrd_eq : r ^ d = -(∑ i ∈ Finset.range d, ((S.coeff i : ℤ) : ℚ_[p]) * r ^ i) :=
    eq_neg_of_add_eq_zero_left hsum
  have hlt_each : ∀ i ∈ Finset.range d,
      ‖((S.coeff i : ℤ) : ℚ_[p]) * r ^ i‖ < ‖r‖ ^ d := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    have hci : ‖((S.coeff i : ℤ) : ℚ_[p])‖ ≤ 1 := by
      have h := PadicInt.norm_le_one (p := p) (S.coeff i : ℤ_[p])
      exact_mod_cast h
    have hri_pos : 0 ≤ ‖r‖ ^ i := by positivity
    calc
      ‖((S.coeff i : ℤ) : ℚ_[p])‖ * ‖r‖ ^ i ≤ 1 * ‖r‖ ^ i :=
        mul_le_mul_of_nonneg_right hci hri_pos
      _ = ‖r‖ ^ i := one_mul _
      _ < ‖r‖ ^ d := pow_lt_pow_right₀ hgt hi
  have hle_max : ‖∑ i ∈ Finset.range d, ((S.coeff i : ℤ) : ℚ_[p]) * r ^ i‖ < ‖r‖ ^ d :=
    padic_norm_finset_sum_lt (by positivity) hlt_each
  have hnorm_rd : ‖r ^ d‖ = ‖r‖ ^ d := norm_pow r d
  rw [hrd_eq, norm_neg] at hnorm_rd
  linarith

private lemma padicInt_norm_lt_one_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private lemma padicInt_norm_eq_one_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hnotlt : ¬ ‖x‖ < 1 := fun hlt => hx ((padicInt_norm_lt_one_iff_toZMod_eq_zero x).mp hlt)
  linarith

private lemma splits_adjoin_of_isCyclotomicInt {α : ℂ} (hcyc : IsCyclotomicInt α) :
    ((minpoly ℚ α).map (algebraMap ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)))).Splits := by
  obtain ⟨hint, N, hN, hmem⟩ := isCyclotomicInt_iff.mp hcyc
  have hsub : IntermediateField.adjoin ℚ ({α} : Set ℂ) ≤
      Complex.cyclotomicIntermediateField N := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hmem
  have : NeZero N := ⟨by omega⟩
  have hcyc_ext : IsCyclotomicExtension {N} ℚ (Complex.cyclotomicIntermediateField N) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField N
  set K := Complex.cyclotomicIntermediateField N
  have hsplit_X : Polynomial.IsSplittingField ℚ K (Polynomial.X ^ N - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one N ℚ K
  have hnormK : Normal ℚ K := Normal.of_isSplittingField (Polynomial.X ^ N - 1)
  have hfinK : Module.Finite ℚ K := IsCyclotomicExtension.finite {N} ℚ K
  have hgalK : IsGalois ℚ K := ⟨⟩
  have habK : ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ := by
    let e := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat hN)
    intro σ τ
    exact e.injective (by rw [map_mul, map_mul, mul_comm])
  let L : IntermediateField ℚ K :=
    IntermediateField.comap K.val (IntermediateField.adjoin ℚ ({α} : Set ℂ))
  let αK : K := ⟨α, hmem⟩
  have hαK_memL : αK ∈ L := IntermediateField.mem_adjoin_simple_self ℚ α
  have hmin_eq : minpoly ℚ αK = minpoly ℚ α :=
    (minpoly.algHom_eq K.val K.val.injective αK).symm
  -- Every root of `minpoly ℚ α` in `K` lies in `L` because `Gal(K/ℚ)` is abelian.
  have hsplit_K : ((minpoly ℚ α).map (algebraMap ℚ K)).Splits := by
    rw [← hmin_eq]
    exact hnormK.splits αK
  have hroots_in_L : ∀ r ∈ ((minpoly ℚ α).map (algebraMap ℚ K)).roots, r ∈ L := by
    intro r hr
    have hne : (minpoly ℚ α).map (algebraMap ℚ K) ≠ 0 :=
      ((minpoly.monic (IsIntegral.tower_top (R := ℤ) hint)).map (algebraMap ℚ K)).ne_zero
    have hroot_r : Polynomial.aeval r (minpoly ℚ α) = 0 := by
      have h1 := (Polynomial.mem_roots hne).mp hr
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at h1
    have hr_int : IsIntegral ℚ r :=
      ⟨minpoly ℚ α, minpoly.monic (IsIntegral.tower_top (R := ℤ) hint), hroot_r⟩
    have hmin_r : minpoly ℚ r = minpoly ℚ α :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (IsIntegral.tower_top (R := ℤ) hint))
        hroot_r (minpoly.monic (IsIntegral.tower_top (R := ℤ) hint))).symm
    have hαK_int : IsIntegral ℚ αK := by
      refine ⟨minpoly ℚ α, minpoly.monic (IsIntegral.tower_top (R := ℤ) hint), ?_⟩
      rw [← hmin_eq]; exact minpoly.aeval ℚ αK
    let pb := IntermediateField.adjoin.powerBasis hαK_int
    have hpb_min : minpoly ℚ pb.gen = minpoly ℚ α := by
      have hgen : (pb.gen : K) = αK := by
        rw [IntermediateField.adjoin.powerBasis_gen hαK_int]; rfl
      have h1 : minpoly ℚ pb.gen = minpoly ℚ (pb.gen : K) :=
        (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({αK} : Set K)).val
          (IntermediateField.adjoin ℚ ({αK} : Set K)).val.injective pb.gen).symm
      rw [h1, hgen, hmin_eq]
    let ψ : IntermediateField.adjoin ℚ ({αK} : Set K) →ₐ[ℚ] K :=
      pb.lift r (by rw [hpb_min]; exact hroot_r)
    let σHom : K →ₐ[ℚ] K := ψ.liftNormal K
    let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective σHom
      ⟨σHom.injective,
        (LinearMap.injective_iff_surjective (f := σHom.toLinearMap)).mp σHom.injective⟩
    have hσα : σ αK = r := by
      have h1 : σHom ((IntermediateField.adjoin ℚ ({αK} : Set K)).val pb.gen) = ψ pb.gen := by
        simpa [σHom] using AlgHom.liftNormal_commutes ψ K pb.gen
      have h2 : ((IntermediateField.adjoin ℚ ({αK} : Set K)).val pb.gen) = αK := by
        rw [IntermediateField.adjoin.powerBasis_gen hαK_int]; rfl
      rw [h2] at h1
      -- unfold `AlgEquiv.ofBijective` application to `σHom`
      change σHom αK = r
      rw [h1, pb.lift_gen]
    rw [← IsGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hcomm : (τ * σ) αK = (σ * τ) αK := by rw [habK τ σ]
    simp only [AlgEquiv.mul_apply] at hcomm
    have hτα : τ αK = αK := hτ ⟨αK, hαK_memL⟩
    rw [hτα, hσα] at hcomm
    exact hcomm
  -- Factor `minpoly ℚ α` over `K` using roots in `L`, then pull back to `L` and transport via `e`.
  have hprod_K : (minpoly ℚ α).map (algebraMap ℚ K) =
      (((minpoly ℚ α).map (algebraMap ℚ K)).roots.map
        (fun r => Polynomial.X - Polynomial.C r)).prod :=
    hsplit_K.eq_prod_roots_of_monic
      ((minpoly.monic (IsIntegral.tower_top (R := ℤ) hint)).map (algebraMap ℚ K))
  let roots_L : Multiset L :=
    ((minpoly ℚ α).map (algebraMap ℚ K)).roots.pmap (fun r hr => ⟨r, hroots_in_L r hr⟩)
      (fun _ h => h)
  have hprod_L : (minpoly ℚ α).map (algebraMap ℚ L) =
      (roots_L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.map_injective L.val.toRingHom L.val.injective
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    have hcomp : L.val.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ K :=
      RingHom.ext fun q => L.val.commutes q
    rw [hcomp, hprod_K]
    congr 1
    simp only [roots_L, Multiset.map_pmap, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    exact (Multiset.pmap_eq_map _ _ _ _).symm
  have hsplit_L : ((minpoly ℚ α).map (algebraMap ℚ L)).Splits := by
    rw [Polynomial.splits_iff_exists_multiset]
    refine ⟨roots_L, ?_⟩
    have hmonL : ((minpoly ℚ α).map (algebraMap ℚ L)).Monic :=
      (minpoly.monic (IsIntegral.tower_top (R := ℤ) hint)).map (algebraMap ℚ L)
    rw [hmonL.leadingCoeff, map_one, one_mul, hprod_L]
  let e : L ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α} : Set ℂ) :=
    { toFun := fun y => ⟨y.val.val, y.property⟩
      invFun := fun x => ⟨⟨x.val, hsub x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h1 := hsplit_L.map e.toRingHom
  have hcomp : e.toRingHom.comp (algebraMap ℚ L) =
      algebraMap ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
    RingHom.ext fun q => e.commutes q
  rw [Polynomial.map_map, hcomp] at h1
  exact h1

private lemma graphCrit_splits_Qp_of_hensel {S : ℤ[X]} (hmon : S.Monic)
    (hirr : Irreducible (S.map (Int.castRingHom ℚ)))
    {p : ℕ} [hp : Fact p.Prime]
    (hex : ∃ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0)
    (hsimp : ∀ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0 →
      (S.derivative.map (Int.castRingHom (ZMod p))).eval c ≠ 0)
    {α : ℂ} (hα : Polynomial.aeval α S = 0) (hcyc : IsCyclotomicInt α) :
    ((S.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[p])).Splits := by
  have hint : IsIntegral ℤ α := ⟨S, hmon, hα⟩
  -- Lift the simple mod-`p` root `c` to a `ℤ_[p]` root `z` of `S` via Hensel's lemma.
  obtain ⟨c, hc⟩ := hex
  set a : ℤ_[p] := (c.val : ℤ_[p])
  have ha_mod : PadicInt.toZMod a = c := by simp [a]
  have hhom_zmod : PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p]) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hS_mod : PadicInt.toZMod (Polynomial.aeval a S) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hhom_zmod, ha_mod, ← Polynomial.eval_map]
    exact hc
  have hSd_mod : PadicInt.toZMod (Polynomial.aeval a S.derivative) ≠ 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hhom_zmod, ha_mod, ← Polynomial.eval_map]
    exact hsimp c hc
  have hnorm_lt : ‖Polynomial.aeval a S‖ < ‖Polynomial.aeval a S.derivative‖ ^ 2 := by
    have h1 : ‖Polynomial.aeval a S‖ < 1 :=
      (padicInt_norm_lt_one_iff_toZMod_eq_zero _).mpr hS_mod
    have h2 : ‖Polynomial.aeval a S.derivative‖ = 1 :=
      padicInt_norm_eq_one_of_toZMod_ne_zero hSd_mod
    rw [h2, one_pow]
    exact h1
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hnorm_lt
  -- Map `ℚ⟮α⟯ →ₐ[ℚ] ℚ_[p]` sending `α ↦ (z : ℚ_[p])`.
  set S_Q : ℚ[X] := S.map (Int.castRingHom ℚ)
  have hmon_Q : S_Q.Monic := hmon.map (Int.castRingHom ℚ)
  have hα_Q : Polynomial.aeval α S_Q = 0 := by
    -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
    change Polynomial.aeval α (S.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact hα
  have hmin : minpoly ℚ α = S_Q := (minpoly.eq_of_irreducible_of_monic hirr hα_Q hmon_Q).symm
  have hz_Q : Polynomial.aeval (z : ℚ_[p]) S_Q = 0 := by
    -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
    change Polynomial.aeval (z : ℚ_[p]) (S.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    have hcoe : (Polynomial.aeval z S : ℚ_[p]) = Polynomial.aeval (z : ℚ_[p]) S := by
      have hhom : (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ ℤ_[p]) =
          algebraMap ℤ ℚ_[p] := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      have h1 := Polynomial.hom_eval₂ S (algebraMap ℤ ℤ_[p])
        (PadicInt.Coe.ringHom (p := p)) z
      rw [hhom] at h1
      exact h1
    rw [← hcoe, hz, PadicInt.coe_zero]
  have hα_int : IsIntegral ℚ α := IsIntegral.tower_top (R := ℤ) hint
  let L := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis hα_int
  have hpb_min : minpoly ℚ pb.gen = S_Q := by
    have hgen : (pb.gen : ℂ) = α := by
      rw [IntermediateField.adjoin.powerBasis_gen hα_int]; rfl
    have hmin_gen : minpoly ℚ pb.gen = minpoly ℚ α := by
      rw [← hgen]
      exact (minpoly.algHom_eq (IntermediateField.val L) (IntermediateField.val L).injective
        pb.gen).symm
    rw [hmin_gen, hmin]
  let φ : L →ₐ[ℚ] ℚ_[p] := pb.lift (z : ℚ_[p]) (by rw [hpb_min]; exact hz_Q)
  have hsplit_L : (S_Q.map (algebraMap ℚ L)).Splits := by
    rw [← hmin]; exact splits_adjoin_of_isCyclotomicInt hcyc
  have hcomp : (φ.toRingHom).comp (algebraMap ℚ L) = algebraMap ℚ ℚ_[p] :=
    RingHom.ext fun q => φ.commutes q
  have h1 := hsplit_L.map φ.toRingHom
  rw [Polynomial.map_map, hcomp] at h1
  exact h1

private lemma graphCrit_zmod_roots_card_ge_of_splits_Qp {S : ℤ[X]} (hmon : S.Monic)
    {p : ℕ} [hp : Fact p.Prime]
    (hsimp : ∀ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0 →
      (S.derivative.map (Int.castRingHom (ZMod p))).eval c ≠ 0)
    (hsplit_Qp : ((S.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[p])).Splits) :
    S.natDegree ≤ (Finset.univ.filter (fun c : ZMod p =>
      (S.map (Int.castRingHom (ZMod p))).eval c = 0)).card := by
  set S_Q : ℚ[X] := S.map (Int.castRingHom ℚ)
  have hmon_Q : S_Q.Monic := hmon.map (Int.castRingHom ℚ)
  set roots_Qp : Multiset ℚ_[p] := (S_Q.map (algebraMap ℚ ℚ_[p])).roots
  have hcard_roots : roots_Qp.card = S.natDegree := by
    have h1 : (S_Q.map (algebraMap ℚ ℚ_[p])).natDegree = roots_Qp.card :=
      hsplit_Qp.natDegree_eq_card_roots
    have hdeg_Q : (S_Q.map (algebraMap ℚ ℚ_[p])).natDegree = S.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    omega
  have hprod_Qp : S_Q.map (algebraMap ℚ ℚ_[p]) =
      (roots_Qp.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    hsplit_Qp.eq_prod_roots_of_monic (hmon_Q.map (algebraMap ℚ ℚ_[p]))
  have hroots_le : ∀ r ∈ roots_Qp, ‖r‖ ≤ 1 := by
    intro r hr
    have hne : S_Q.map (algebraMap ℚ ℚ_[p]) ≠ 0 :=
      (hmon_Q.map (algebraMap ℚ ℚ_[p])).ne_zero
    have hroot : (S_Q.map (algebraMap ℚ ℚ_[p])).IsRoot r :=
      (Polynomial.mem_roots hne).mp hr
    have haev : Polynomial.aeval r S = 0 := by
      have h1 : Polynomial.aeval r (S.map (algebraMap ℤ ℚ)) = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hroot
      rwa [Polynomial.aeval_map_algebraMap] at h1
    exact padic_norm_le_one_of_monic_int_root hmon haev
  let roots_Zp : Multiset ℤ_[p] :=
    roots_Qp.pmap (fun r hr => Padic.lift r hr) hroots_le
  have hprod_Zp : S.map (Int.castRingHom ℤ_[p]) =
      (roots_Zp.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.map_injective (PadicInt.Coe.ringHom (p := p)) Subtype.coe_injective
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    have hhom1 : (PadicInt.Coe.ringHom (p := p)).comp (Int.castRingHom ℤ_[p]) =
        (algebraMap ℚ ℚ_[p]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [hhom1, ← Polynomial.map_map]
    -- fold `S.map (Int.castRingHom ℚ)` as `S_Q`
    change S_Q.map (algebraMap ℚ ℚ_[p]) = _
    rw [hprod_Qp]
    congr 1
    simp only [roots_Zp, Multiset.map_pmap, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    -- `(Padic.lift r hr : ℚ_[p])` is definitionally `r`
    change (roots_Qp.map (fun r => Polynomial.X - Polynomial.C r)) =
      roots_Qp.pmap (fun r hr => Polynomial.X - Polynomial.C (r : ℚ_[p])) hroots_le
    exact (Multiset.pmap_eq_map _ _ _ _).symm
  set S_p : (ZMod p)[X] := S.map (Int.castRingHom (ZMod p))
  set roots_Fp : Multiset (ZMod p) := roots_Zp.map PadicInt.toZMod
  have hprod_Fp : S_p = (roots_Fp.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have hhom2 : PadicInt.toZMod.comp (Int.castRingHom ℤ_[p]) = Int.castRingHom (ZMod p) :=
      RingHom.ext_int _ _
    have h := congrArg (Polynomial.map (PadicInt.toZMod (p := p))) hprod_Zp
    rw [Polynomial.map_map, hhom2, Polynomial.map_multiset_prod, Multiset.map_map] at h
    simpa [S_p, roots_Fp, Function.comp_def] using h
  have hcard_Fp : roots_Fp.card = S.natDegree := by simp [roots_Fp, roots_Zp, hcard_roots]
  have hnodup : roots_Fp.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro c
    by_contra hgt1
    push Not at hgt1
    have hrep_le : Multiset.replicate 2 c ≤ roots_Fp := by
      rw [Multiset.le_iff_count]
      intro q
      by_cases hq : q = c
      · subst hq; rw [Multiset.count_replicate_self]; exact hgt1
      · rw [Multiset.count_replicate, ite_eq_right (fun h => absurd h.symm hq)]
        exact Nat.zero_le _
    have hsub : Multiset.replicate 2 (Polynomial.X - Polynomial.C c) ≤
        roots_Fp.map (fun r => Polynomial.X - Polynomial.C r) := by
      simpa [Multiset.map_replicate] using
        Multiset.map_le_map (f := fun r => Polynomial.X - Polynomial.C r) hrep_le
    obtain ⟨g, hg⟩ : (Polynomial.X - Polynomial.C c) ^ 2 ∣ S_p := by
      rw [hprod_Fp]
      have hprod_dvd := Multiset.prod_dvd_prod_of_le hsub
      rwa [Multiset.prod_replicate] at hprod_dvd
    have hroot_c : S_p.eval c = 0 := by
      rw [hg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
    have hderiv_c : S_p.derivative.eval c = 0 := by
      rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    rw [Polynomial.derivative_map] at hderiv_c
    exact hsimp c hroot_c hderiv_c
  have hsub_fin : roots_Fp.toFinset ⊆
      Finset.univ.filter (fun c : ZMod p => S_p.eval c = 0) := by
    intro c hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ c, ?_⟩
    rw [Multiset.mem_toFinset] at hc
    rw [hprod_Fp]
    obtain ⟨g, hg⟩ := Multiset.dvd_prod
      (Multiset.mem_map_of_mem (fun r => Polynomial.X - Polynomial.C r) hc)
    rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  have hcard_le := Finset.card_le_card hsub_fin
  rwa [Multiset.toFinset_card_of_nodup hnodup, hcard_Fp] at hcard_le

/-- **Hensel criterion.** Let `S : ℤ[X]` be monic and irreducible over `ℚ`, and let `p` be a
prime such that `S` has at least one root in `ZMod p`, strictly fewer than `S.natDegree` roots
in `ZMod p`, and every root `c` in `ZMod p` is simple (`S'(c) ≠ 0`). Then no complex root `α` of
`S` is a cyclotomic integer, and `ℚ(α)/ℚ` is not abelian. (If `ℚ(α)/ℚ` were abelian it would be
Galois, so `S` would split over `ℚ_p` as soon as it has one root there; by Hensel's lemma that
would give `S.natDegree` distinct roots modulo `p`.) This criterion is not stated in the paper. -/
theorem hensel_not_isCyclotomicInt_of_zmod_roots {S : ℤ[X]} (hmon : S.Monic)
    (hirr : Irreducible (S.map (Int.castRingHom ℚ)))
    {p : ℕ} [hp : Fact p.Prime]
    (hex : ∃ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0)
    (hsimp : ∀ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0 →
      (S.derivative.map (Int.castRingHom (ZMod p))).eval c ≠ 0)
    (hlt : (Finset.univ.filter (fun c : ZMod p =>
      (S.map (Int.castRingHom (ZMod p))).eval c = 0)).card < S.natDegree)
    {α : ℂ} (hα : Polynomial.aeval α S = 0) :
    ¬ IsCyclotomicInt α ∧
    ¬ IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) := by
  have hint : IsIntegral ℤ α := ⟨S, hmon, hα⟩
  suffices hnc : ¬ IsCyclotomicInt α from
    ⟨hnc, not_isAbelianGalois_of_not_isCyclotomicInt hint hnc⟩
  intro hcyc
  have hsplit_Qp := graphCrit_splits_Qp_of_hensel hmon hirr hex hsimp hα hcyc
  exact not_lt_of_ge (graphCrit_zmod_roots_card_ge_of_splits_Qp hmon hsimp hsplit_Qp) hlt

/-! ### Bipartite graphs with at most one eigenvalue larger than `2` -/

/-- Extending a bipartite graph by a path preserves bipartiteness. -/
theorem extendGraph_isBipartite {V : Type*} (Γ : SimpleGraph V) (hΓ : Γ.IsBipartite)
    (v : V) (m : ℕ) : (extendGraph Γ v m).IsBipartite := by
  obtain ⟨c⟩ := hΓ
  refine ⟨SimpleGraph.Coloring.mk (fun x =>
    match x with
    | .inl u => c u
    | .inr i => if i.val % 2 = 0 then (if c v = 0 then 1 else 0) else c v) ?_⟩
  intro x y hxy
  rw [extendGraph_adj] at hxy
  cases x with
  | inl u =>
    cases y with
    | inl w =>
      exact c.valid hxy
    | inr j =>
      rcases hxy with ⟨rfl, hj0⟩
      simp only [hj0, Nat.zero_mod, ↓reduceIte]
      split_ifs with hcv
      · rw [hcv]; decide
      · exact fun h => hcv h
  | inr i =>
    cases y with
    | inl w =>
      rcases hxy with ⟨rfl, hi0⟩
      simp only [hi0, Nat.zero_mod, ↓reduceIte]
      split_ifs with hcv
      · rw [hcv]; decide
      · exact fun h => hcv h.symm
    | inr j =>
      have hpar : i.val % 2 ≠ j.val % 2 := by
        rcases hxy with h1 | h2 <;> omega
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 ≠ 0 := by omega
        simp only [hi, hj, ↓reduceIte]
        split_ifs with hcv
        · rw [hcv]; decide
        · exact fun h => hcv h.symm
      · have hj : j.val % 2 = 0 := by omega
        simp only [hi, hj, ↓reduceIte]
        split_ifs with hcv
        · rw [hcv]; decide
        · exact hcv

/-- Deleting the attachment vertex `Sum.inl v` from `extendGraph Γ v m` leaves a disjoint union
of `Γ \ {v}` and `pathGraph m`, so its adjacency spectral radius is `≤ 2` whenever
`(Γ.induce {u | u ≠ v}).adjSpectralRadius ≤ 2`. -/
theorem extendGraph_induce_ne_spectralRadius_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V)
    (hdel : (Γ.induce {u : V | u ≠ v}).adjSpectralRadius ≤ 2) (m : ℕ) :
    ((extendGraph Γ v m).induce {x : V ⊕ Fin m | x ≠ Sum.inl v}).adjSpectralRadius ≤ 2 := by
  set S : Set (V ⊕ Fin m) := {x : V ⊕ Fin m | x ≠ Sum.inl v}
  set Gdel := (extendGraph Γ v m).induce S
  let e : {u : V | u ≠ v} ⊕ Fin m ≃ S :=
    { toFun := fun
        | .inl u => ⟨Sum.inl u.val, fun h => u.property (Sum.inl.inj h)⟩
        | .inr i => ⟨Sum.inr i, Sum.inr_ne_inl⟩
      invFun := fun x =>
        match hx : x.val with
        | .inl u => Sum.inl ⟨u, fun h => x.property (by rw [hx, h])⟩
        | .inr i => Sum.inr i
      left_inv := fun x => by
        cases x with
        | inl u => rfl
        | inr i => rfl
      right_inv := fun x => by
        rcases x with ⟨x, hx⟩
        cases x <;> rfl }
  let H : SimpleGraph ({u : V | u ≠ v} ⊕ Fin m) :=
    SimpleGraph.sum (Γ.induce {u : V | u ≠ v}) (pathGraph m)
  have hiso : H ≃g Gdel :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        cases x with
        | inl u =>
          cases y with
          | inl w => simp [H, Gdel, e, SimpleGraph.sum_adj, extendGraph_adj]
          | inr j =>
            have h1 : ¬ Gdel.Adj (e (Sum.inl u)) (e (Sum.inr j)) := by
              -- unfold induced graph adjacency on `e`
              change ¬ (extendGraph Γ v m).Adj (Sum.inl u.val) (Sum.inr j)
              rw [extendGraph_adj]
              intro h
              exact u.property h.left
            have h2 : ¬ H.Adj (Sum.inl u) (Sum.inr j) := by
              simp [H, SimpleGraph.sum_adj]
            exact iff_of_false h1 h2
        | inr i =>
          cases y with
          | inl w =>
            have h1 : ¬ Gdel.Adj (e (Sum.inr i)) (e (Sum.inl w)) := by
              -- unfold induced graph adjacency on `e`
              change ¬ (extendGraph Γ v m).Adj (Sum.inr i) (Sum.inl w.val)
              rw [extendGraph_adj]
              intro h
              exact w.property h.left
            have h2 : ¬ H.Adj (Sum.inr i) (Sum.inl w) := by
              simp [H, SimpleGraph.sum_adj]
            exact iff_of_false h1 h2
          | inr j =>
            simp [H, Gdel, e, SimpleGraph.sum_adj, extendGraph_adj, pathGraph_adj] }
  have hsr_eq : Gdel.adjSpectralRadius = H.adjSpectralRadius := hiso.symm.adjSpectralRadius_eq
  rw [hsr_eq]
  have hchar_H : (H.adjMatrix ℝ).charpoly =
      ((Γ.induce {u : V | u ≠ v}).adjMatrix ℝ).charpoly * ((pathGraph m).adjMatrix ℝ).charpoly := by
    have hmat : H.adjMatrix ℝ =
        Matrix.fromBlocks ((Γ.induce {u : V | u ≠ v}).adjMatrix ℝ) 0 0
          ((pathGraph m).adjMatrix ℝ) := by
      ext x y
      cases x <;> cases y <;> simp [H, SimpleGraph.adjMatrix_apply, SimpleGraph.sum_adj]
    rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂]
  have heig_le : ∀ i : Fin (Fintype.card ({u : V | u ≠ v} ⊕ Fin m)),
      |H.adjEigenvalues i| ≤ 2 := by
    intro i
    have hroot : (H.adjMatrix ℝ).charpoly.IsRoot (H.adjEigenvalues i) := by
      have hspec := SimpleGraph.charpoly_adjMatrix_real_eq_prod H
      rw [Polynomial.IsRoot, hspec, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [Polynomial.IsRoot, hchar_H, Polynomial.eval_mul, mul_eq_zero] at hroot
    rcases hroot with h1 | h2
    · have hspec1 := SimpleGraph.charpoly_adjMatrix_real_eq_prod (Γ.induce {u : V | u ≠ v})
      rw [hspec1, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨j, -, hj⟩ := h1
      have heq : H.adjEigenvalues i = (Γ.induce {u : V | u ≠ v}).adjEigenvalues j :=
        sub_eq_zero.mp (by simpa using hj)
      rw [heq]
      exact (SimpleGraph.abs_adjEigenvalues_le_adjSpectralRadius _ j).trans hdel
    · have hspec2 := SimpleGraph.charpoly_adjMatrix_real_eq_prod (pathGraph m)
      rw [hspec2, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h2
      obtain ⟨j, -, hj⟩ := h2
      have heq : H.adjEigenvalues i = (pathGraph m).adjEigenvalues j :=
        sub_eq_zero.mp (by simpa using hj)
      rw [heq]
      exact le_of_lt (abs_adjEigenvalues_pathGraph_lt_two m j)
  by_cases hne : Nonempty ({u : V | u ≠ v} ⊕ Fin m)
  · have hpos : 0 < Fintype.card ({u : V | u ≠ v} ⊕ Fin m) := Fintype.card_pos
    have htop := SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero H
    have h0 := heig_le ⟨0, hpos⟩
    rw [htop]
    exact (le_abs_self _).trans h0
  · have : IsEmpty ({u : V | u ≠ v} ⊕ Fin m) := not_nonempty_iff.mp hne
    rw [SimpleGraph.adjSpectralRadius_isEmpty H]
    norm_num

/-- For a finite bipartite graph `G` with a vertex `w₀` whose deletion has spectral radius
`≤ 2`, every eigenvalue `G.adjEigenvalues i` other than the first (`i = 0`) and the last
(`i = |W| - 1`) lies in `[-2, 2]`. -/
lemma bipartite_abs_adjEigenvalues_le_two_of_ne_ends {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.IsBipartite)
    (w₀ : W) (hdel : (G.induce {w : W | w ≠ w₀}).adjSpectralRadius ≤ 2)
    (i : Fin (Fintype.card W)) (hi0 : 0 < i.val) (hiL : i.val + 1 < Fintype.card W) :
    |G.adjEigenvalues i| ≤ 2 := by
  set S : Set W := {w : W | w ≠ w₀}
  have hcardS : Fintype.card S = Fintype.card W - 1 := by
    have hcompl : Fintype.card {w : W // w = w₀} = 1 := Fintype.card_unique
    have hsum : Fintype.card {w : W // ¬ (w = w₀)} =
        Fintype.card W - Fintype.card {w : W // w = w₀} :=
      Fintype.card_subtype_compl (fun w : W => w = w₀)
    rw [hcompl] at hsum
    exact hsum
  have hS_pos : 0 < Fintype.card S := by omega
  have h1_le : G.adjEigenvalues ⟨1, by omega⟩ ≤ 2 := by
    have hinter := SimpleGraph.adjEigenvalues_le_adjEigenvalues_induce G S ⟨0, hS_pos⟩
    have hidx : Fin.cast (Nat.add_sub_of_le
        (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ S))))
        ((⟨0, hS_pos⟩ : Fin (Fintype.card S)).addNat (Fintype.card W - Fintype.card S)) =
        ⟨1, by omega⟩ := by
      ext
      simp only [Fin.val_cast, Fin.val_addNat, hcardS]
      omega
    rw [hidx] at hinter
    exact hinter.trans ((SimpleGraph.adjEigenvalues_le_adjSpectralRadius _ _).trans hdel)
  have hupper : G.adjEigenvalues i ≤ 2 :=
    (SimpleGraph.adjEigenvalues_antitone G (Fin.mk_le_mk.mpr hi0)).trans h1_le
  have hlower : -2 ≤ G.adjEigenvalues i := by
    have hrev := hG.adjEigenvalues_rev i
    have hrev_gt : 0 < i.rev.val := by simp only [Fin.val_rev]; omega
    have hrev_le : G.adjEigenvalues i.rev ≤ 2 :=
      (SimpleGraph.adjEigenvalues_antitone G (Fin.mk_le_mk.mpr hrev_gt)).trans h1_le
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma charpoly_adjMatrix_complex_eq_prod {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ) =
      ∏ i : Fin (Fintype.card W), (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)) := by
  have h1 : (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext a b
    simp [SimpleGraph.adjMatrix_apply]
  have h2 := SimpleGraph.charpoly_adjMatrix_real_eq_prod G
  have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
    RingHom.ext_int _ _
  rw [hcomp, ← Polynomial.map_map, h1, h2, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma graphCrit_salem_factor_exists_root_gt4 {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {S f : ℤ[X]}
    (hS_root_eig : ∀ y : ℂ, Polynomial.aeval y S = 0 →
      ∃ i : Fin (Fintype.card W), y = ((G.adjEigenvalues i : ℂ) ^ 2))
    (hSnocyc : ∀ z : ℂ, Polynomial.aeval z S = 0 →
      ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z = 2 + ζ + ζ⁻¹)
    (hfmon : f.Monic) (hfdeg : 0 < f.natDegree) (hfdvd : f ∣ S) :
    ∃ y : ℂ, Polynomial.aeval y f = 0 ∧ 4 < y.re := by
  have hfC_deg : 0 < (f.map (Int.castRingHom ℂ)).degree := by
    rw [Polynomial.degree_eq_natDegree (hfmon.map (Int.castRingHom ℂ)).ne_zero,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact_mod_cast hfdeg
  obtain ⟨y₀, hy₀⟩ := Complex.exists_root hfC_deg
  have hy₀_aev : Polynomial.aeval y₀ f = 0 := by
    rw [Polynomial.aeval_def]; simpa [Polynomial.IsRoot, Polynomial.eval_map] using hy₀
  by_contra hall
  push Not at hall
  have hX2_eq : (Polynomial.X + 2 : ℤ[X]) = Polynomial.X + Polynomial.C 2 := by simp
  have hβ_int : IsIntegral ℤ (y₀ - 2) := by
    refine ⟨f.comp (Polynomial.X + 2), ?_, ?_⟩
    · have hX2 : (Polynomial.X + 2 : ℤ[X]).Monic := by
        rw [hX2_eq]; exact Polynomial.monic_X_add_C (2 : ℤ)
      have hdegX2 : (Polynomial.X + 2 : ℤ[X]).natDegree ≠ 0 := by
        rw [hX2_eq, Polynomial.natDegree_X_add_C]; omega
      exact hfmon.comp hX2 hdegX2
    · -- unfold `Polynomial.eval₂` in `IsIntegral` to `Polynomial.aeval`
      change Polynomial.aeval (y₀ - 2) (f.comp (Polynomial.X + 2)) = 0
      rw [Polynomial.aeval_comp]
      simp [map_ofNat, hy₀_aev]
  have halg : IsAlgebraic ℚ (y₀ - 2) := (IsIntegral.tower_top (R := ℤ) hβ_int).isAlgebraic
  have hconj_eig : ∀ z ∈ (minpoly ℚ (y₀ - 2)).rootSet ℂ,
      ∃ i : Fin (Fintype.card W), z = ((G.adjEigenvalues i ^ 2 - 2 : ℝ) : ℂ) ∧
        G.adjEigenvalues i ^ 2 ≤ 4 := by
    intro z hz_mem
    have hz_min : Polynomial.aeval z (minpoly ℚ (y₀ - 2)) = 0 :=
      (Polynomial.mem_rootSet.mp hz_mem).right
    have hdvd_f : minpoly ℚ (y₀ - 2) ∣
        (f.comp (Polynomial.X + 2)).map (Int.castRingHom ℚ) := by
      apply minpoly.dvd
      -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
      change Polynomial.aeval (y₀ - 2) ((f.comp (Polynomial.X + 2)).map (algebraMap ℤ ℚ)) = 0
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_comp]
      simp [map_ofNat, hy₀_aev]
    obtain ⟨g, hg⟩ := hdvd_f
    have hz2_f : Polynomial.aeval (z + 2) f = 0 := by
      have h0 : Polynomial.aeval z
          ((f.comp (Polynomial.X + 2)).map (Int.castRingHom ℚ)) = 0 := by
        rw [hg, map_mul, hz_min, zero_mul]
      -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
      change Polynomial.aeval z ((f.comp (Polynomial.X + 2)).map (algebraMap ℤ ℚ)) = 0 at h0
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_comp] at h0
      simpa [map_ofNat] using h0
    have hz2_S : Polynomial.aeval (z + 2) S = 0 := by
      obtain ⟨h, hh⟩ := hfdvd
      rw [hh, map_mul, hz2_f, zero_mul]
    obtain ⟨i, hi⟩ := hS_root_eig (z + 2) hz2_S
    have hre_le : (z + 2).re ≤ 4 := hall (z + 2) hz2_f
    have hz_eq : z = ((G.adjEigenvalues i ^ 2 - 2 : ℝ) : ℂ) := by
      have h1 : z = (z + 2) - 2 := by ring
      rw [h1, hi]; push_cast; ring
    have hsq_le : G.adjEigenvalues i ^ 2 ≤ 4 := by
      have hre_eq : (z + 2).re = G.adjEigenvalues i ^ 2 := by
        rw [hi]
        have hcast : ((G.adjEigenvalues i : ℂ) ^ 2) = ((G.adjEigenvalues i ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      linarith
    exact ⟨i, hz_eq, hsq_le⟩
  have htr : IsTotallyReal (y₀ - 2) := by
    rw [isTotallyReal_iff]
    refine ⟨halg, fun z hz => ?_⟩
    obtain ⟨i, hz_eq, -⟩ := hconj_eig z hz
    rw [hz_eq, Complex.ofReal_im]
  have hhouse : house (y₀ - 2) ≤ 2 := by
    obtain ⟨z, hz_mem, hz_norm⟩ := exists_conjugate_norm_eq_house halg
    rw [← hz_norm]
    obtain ⟨i, hz_eq, hsq_le⟩ := hconj_eig z hz_mem
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
    have hsq_nn : 0 ≤ G.adjEigenvalues i ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨ζ, hζ, hβ_eq⟩ := exists_rootOfUnity_add_inv_of_house_le_two hβ_int htr hhouse
  have hy₀_S : Polynomial.aeval y₀ S = 0 := by
    obtain ⟨h, hh⟩ := hfdvd; rw [hh, map_mul, hy₀_aev, zero_mul]
  exact hSnocyc y₀ hy₀_S ⟨ζ, hζ, by linear_combination hβ_eq⟩

private lemma graphCrit_salem_factor_vanishes {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (w₀ : W) (hdel : (G.induce {w : W | w ≠ w₀}).adjSpectralRadius ≤ 2)
    {S f : ℤ[X]}
    (hS_root_eig : ∀ y : ℂ, Polynomial.aeval y S = 0 →
      ∃ i : Fin (Fintype.card W), y = ((G.adjEigenvalues i : ℂ) ^ 2))
    (hSnocyc : ∀ z : ℂ, Polynomial.aeval z S = 0 →
      ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z = 2 + ζ + ζ⁻¹)
    (hfmon : f.Monic) (hfdeg : 0 < f.natDegree) (hfdvd : f ∣ S) :
    2 < G.adjSpectralRadius ∧ Polynomial.aeval ((G.adjSpectralRadius : ℂ) ^ 2) f = 0 := by
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
  set ρ : ℝ := G.adjSpectralRadius
  obtain ⟨y, hy_f, hy_gt4⟩ :=
    graphCrit_salem_factor_exists_root_gt4 G hS_root_eig hSnocyc hfmon hfdeg hfdvd
  have hy_S : Polynomial.aeval y S = 0 := by
    obtain ⟨h, hh⟩ := hfdvd; rw [hh, map_mul, hy_f, zero_mul]
  obtain ⟨i, hi⟩ := hS_root_eig y hy_S
  have hsq_gt4 : 4 < G.adjEigenvalues i ^ 2 := by
    have hre_eq : y.re = G.adjEigenvalues i ^ 2 := by rw [hi]; norm_cast
    linarith
  have habs_gt2 : 2 < |G.adjEigenvalues i| := by
    nlinarith [sq_abs (G.adjEigenvalues i), abs_nonneg (G.adjEigenvalues i)]
  have hρ_gt2 : 2 < ρ := lt_of_lt_of_le habs_gt2
    (SimpleGraph.abs_adjEigenvalues_le_adjSpectralRadius G i)
  have hi_end : i.val = 0 ∨ i.val + 1 = Fintype.card W := by
    by_contra hnot
    push Not at hnot
    have hle2 := bipartite_abs_adjEigenvalues_le_two_of_ne_ends G hbip w₀ hdel i
      (by omega) (by omega)
    linarith
  have hsq_eq : G.adjEigenvalues i ^ 2 = ρ ^ 2 := by
    have : Nonempty W := hconn.nonempty
    rcases hi_end with h0 | hL
    · have hi0 : i = ⟨0, hW_pos⟩ := Fin.ext h0
      rw [hi0, ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G]
    · have hiL : i = Fin.rev ⟨0, hW_pos⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hiL, hbip.adjEigenvalues_rev, ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G]
      ring
  refine ⟨hρ_gt2, ?_⟩
  have hy_eq : y = (ρ : ℂ) ^ 2 := by rw [hi]; exact_mod_cast hsq_eq
  rwa [← hy_eq]

private lemma graphCrit_bipartite_spectralRadius_mult_one {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (w₀ : W) (hdel : (G.induce {w : W | w ≠ w₀}).adjSpectralRadius ≤ 2)
    (hρ_gt2 : 2 < G.adjSpectralRadius) :
    ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).rootMultiplicity
      (G.adjSpectralRadius : ℂ) = 1 := by
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
  set ρ : ℝ := G.adjSpectralRadius
  rw [charpoly_adjMatrix_complex_eq_prod G]
  have hmult_prod : (∏ i : Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ))).rootMultiplicity (ρ : ℂ) =
      ∑ i : Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)).rootMultiplicity (ρ : ℂ) := by
    classical
    have hrec : ∀ s : Finset (Fin (Fintype.card W)),
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ))).rootMultiplicity
          (ρ : ℂ) =
        ∑ i ∈ s,
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)).rootMultiplicity (ρ : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.rootMultiplicity_mul, ih]
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)
    exact hrec Finset.univ
  have : Nonempty W := hconn.nonempty
  rw [hmult_prod, Finset.sum_eq_single ⟨0, hW_pos⟩]
  · rw [← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G,
      Polynomial.rootMultiplicity_X_sub_C]
    simp [ρ]
  · intro i _ hi0
    rw [Polynomial.rootMultiplicity_X_sub_C, ite_eq_right]
    intro heq
    exfalso
    have hreal : G.adjEigenvalues i = ρ := Complex.ofReal_injective heq.symm
    by_cases hiL : i.val + 1 = Fintype.card W
    · have hrev : i = Fin.rev ⟨0, hW_pos⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hrev, hbip.adjEigenvalues_rev,
        ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G] at hreal
      linarith
    · have hle2 := bipartite_abs_adjEigenvalues_le_two_of_ne_ends G hbip w₀ hdel i
        (Nat.pos_of_ne_zero fun h0 => hi0 (Fin.ext h0)) (by omega)
      rw [hreal] at hle2
      linarith [(le_abs_self ρ).trans hle2]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma graphCrit_salem_factor_irreducible {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {Q R S : ℤ[X]}
    (hPQ : (G.adjMatrix ℤ).charpoly =
      Polynomial.X ^ (Fintype.card W % 2) * Q.comp (Polynomial.X ^ 2))
    (hQRS : Q = R * S) (hSmon : S.Monic) (hSdeg : 0 < S.natDegree)
    (hfactor_vanishes : ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → f ∣ S →
      2 < G.adjSpectralRadius ∧ Polynomial.aeval ((G.adjSpectralRadius : ℂ) ^ 2) f = 0)
    (hmult1 : ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).rootMultiplicity
      (G.adjSpectralRadius : ℂ) = 1) :
    Irreducible (S.map (Int.castRingHom ℚ)) := by
  set ρ : ℝ := G.adjSpectralRadius
  have hprim : S.IsPrimitive := hSmon.isPrimitive
  -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
  change Irreducible (S.map (algebraMap ℤ ℚ))
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro f g hfg
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg, hSmon.leadingCoeff]
  have hfu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlc⟩
  have hgu : IsUnit g.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨f.leadingCoeff, by rw [mul_comm]; exact hlc⟩
  let f' : ℤ[X] := Polynomial.C f.leadingCoeff * f
  let g' : ℤ[X] := Polynomial.C g.leadingCoeff * g
  have hf'mon : f'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    rcases Int.isUnit_iff.mp hfu with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hg'mon : g'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    rcases Int.isUnit_iff.mp hgu with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hS_eq : S = f' * g' := by
    rw [hfg]
    calc f * g = Polynomial.C 1 * (f * g) := by simp
      _ = Polynomial.C (f.leadingCoeff * g.leadingCoeff) * (f * g) := by rw [hlc]
      _ = f' * g' := by simp only [f', g', map_mul]; ring
  by_cases hf0 : f'.natDegree = 0
  · left
    have hf'1 : f' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf'mon hf0
    have hf_eq : f = Polynomial.C f.leadingCoeff := by
      have := congrArg (fun p => Polynomial.C f.leadingCoeff * p) hf'1
      simp only [f', ← mul_assoc, ← map_mul, mul_one] at this
      rcases Int.isUnit_iff.mp hfu with h1 | hm1 <;> [simpa [h1] using this; simpa [hm1] using this]
    rw [hf_eq]
    exact Polynomial.isUnit_C.mpr hfu
  · by_cases hg0 : g'.natDegree = 0
    · right
      have hg'1 : g' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg'mon hg0
      have hg_eq : g = Polynomial.C g.leadingCoeff := by
        have := congrArg (fun p => Polynomial.C g.leadingCoeff * p) hg'1
        simp only [g', ← mul_assoc, ← map_mul, mul_one] at this
        rcases Int.isUnit_iff.mp hgu with h1 | hm1 <;>
          [simpa [h1] using this; simpa [hm1] using this]
      rw [hg_eq]
      exact Polynomial.isUnit_C.mpr hgu
    · exfalso
      have hf'_ρ := (hfactor_vanishes f' hf'mon (Nat.pos_of_ne_zero hf0) ⟨g', hS_eq⟩).right
      have hg'_ρ := (hfactor_vanishes g' hg'mon (Nat.pos_of_ne_zero hg0)
        ⟨f', by rw [mul_comm]; exact hS_eq⟩).right
      have hdvd_f' : (Polynomial.X - Polynomial.C (ρ : ℂ)) ∣
          (f'.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        -- `Polynomial.eval₂ (Int.castRingHom ℂ)` is definitionally `Polynomial.aeval`
        change Polynomial.aeval (ρ : ℂ) (f'.comp (Polynomial.X ^ 2)) = 0
        rw [Polynomial.aeval_comp]
        simpa using hf'_ρ
      have hdvd_g' : (Polynomial.X - Polynomial.C (ρ : ℂ)) ∣
          (g'.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        -- `Polynomial.eval₂ (Int.castRingHom ℂ)` is definitionally `Polynomial.aeval`
        change Polynomial.aeval (ρ : ℂ) (g'.comp (Polynomial.X ^ 2)) = 0
        rw [Polynomial.aeval_comp]
        simpa using hg'_ρ
      have hdvd_S : (Polynomial.X - Polynomial.C (ρ : ℂ)) ^ 2 ∣
          (S.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ) := by
        rw [sq, hS_eq, Polynomial.mul_comp, Polynomial.map_mul]
        exact mul_dvd_mul hdvd_f' hdvd_g'
      have hdvd_P : (Polynomial.X - Polynomial.C (ρ : ℂ)) ^ 2 ∣
          (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ) := by
        rw [hPQ, hQRS, Polynomial.mul_comp, Polynomial.map_mul, Polynomial.map_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd_S _) _
      have hPne : (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ) ≠ 0 :=
        ((Matrix.charpoly_monic _).map (Int.castRingHom ℂ)).ne_zero
      have h2le : 2 ≤ ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).rootMultiplicity
          (ρ : ℂ) := (Polynomial.le_rootMultiplicity_iff hPne).mpr hdvd_P
      omega

/-- **Salem factor** (the bipartite case of Remark 10.1.7). Let `G` be a finite connected
bipartite graph with a vertex `w₀` such that `(G \ {w₀}).adjSpectralRadius ≤ 2`, let
`(G.adjMatrix ℤ).charpoly = X ^ (|W| % 2) * Q(X ^ 2)`, and let `Q = R * S` where `S : ℤ[X]` is
monic of positive degree with no root of the form `2 + ζ + ζ⁻¹` for a root of unity `ζ`. Then
`2 < ρ(G)`, `S` vanishes at `ρ(G) ^ 2`, `S` is irreducible over `ℚ`, and `ρ(G)` is a simple
root of the characteristic polynomial of `G`, where `ρ(G) = G.adjSpectralRadius`. -/
theorem bipartite_salem_factor_properties {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (w₀ : W) (hdel : (G.induce {w : W | w ≠ w₀}).adjSpectralRadius ≤ 2)
    {Q R S : ℤ[X]}
    (hPQ : (G.adjMatrix ℤ).charpoly =
      Polynomial.X ^ (Fintype.card W % 2) * Q.comp (Polynomial.X ^ 2))
    (hQRS : Q = R * S) (hSmon : S.Monic) (hSdeg : 0 < S.natDegree)
    (hSnocyc : ∀ z : ℂ, Polynomial.aeval z S = 0 →
      ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z = 2 + ζ + ζ⁻¹) :
    2 < G.adjSpectralRadius ∧
    Polynomial.aeval ((G.adjSpectralRadius : ℂ) ^ 2) S = 0 ∧
    Irreducible (S.map (Int.castRingHom ℚ)) ∧
    (((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).rootMultiplicity
      (G.adjSpectralRadius : ℂ) = 1) := by
  have hPmap := charpoly_adjMatrix_complex_eq_prod G
  have hS_root_eig : ∀ y : ℂ, Polynomial.aeval y S = 0 →
      ∃ i : Fin (Fintype.card W), y = ((G.adjEigenvalues i : ℂ) ^ 2) := by
    intro y hy
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by omega)
    have hPx : Polynomial.aeval x (G.adjMatrix ℤ).charpoly = 0 := by
      rw [hPQ, map_mul, Polynomial.aeval_comp]
      simp only [map_pow, Polynomial.aeval_X, hx, hQRS, map_mul, hy, mul_zero]
    have hPx' : ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).eval x = 0 := by
      rw [Polynomial.eval_map]; simpa [Polynomial.aeval_def] using hPx
    rw [hPmap, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hPx'
    obtain ⟨i, -, hi⟩ := hPx'
    have hxi : x = (G.adjEigenvalues i : ℂ) := sub_eq_zero.mp (by simpa using hi)
    exact ⟨i, by rw [← hx, hxi]⟩
  have hfactor_vanishes : ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → f ∣ S →
      2 < G.adjSpectralRadius ∧ Polynomial.aeval ((G.adjSpectralRadius : ℂ) ^ 2) f = 0 :=
    fun f hfmon hfdeg hfdvd =>
      graphCrit_salem_factor_vanishes G hconn hbip w₀ hdel hS_root_eig hSnocyc hfmon hfdeg hfdvd
  obtain ⟨hρ_gt2, hS_ρ⟩ := hfactor_vanishes S hSmon hSdeg dvd_rfl
  have hmult1 := graphCrit_bipartite_spectralRadius_mult_one G hconn hbip w₀ hdel hρ_gt2
  have hirr_Q :=
    graphCrit_salem_factor_irreducible G hPQ hQRS hSmon hSdeg hfactor_vanishes hmult1
  exact ⟨hρ_gt2, hS_ρ, hirr_Q, hmult1⟩

private lemma graphCrit_shift_add_two_irreducible {S : ℤ[X]}
    (hirr_Q : Irreducible (S.map (Int.castRingHom ℚ))) :
    Irreducible ((S.comp (Polynomial.X + 2)).map (Int.castRingHom ℚ)) := by
  have hcomp : (S.comp (Polynomial.X + 2)).map (Int.castRingHom ℚ) =
      (S.map (Int.castRingHom ℚ)).comp (Polynomial.X + 2) := by
    simp [Polynomial.map_comp]
  rw [hcomp]
  let shiftEquiv : ℚ[X] ≃+* ℚ[X] :=
    { toFun := fun p => p.comp (Polynomial.X + 2)
      invFun := fun p => p.comp (Polynomial.X - 2)
      left_inv := fun p => by
        dsimp only
        rw [Polynomial.comp_assoc]
        have h1 : (Polynomial.X + 2 : ℚ[X]).comp (Polynomial.X - 2) = Polynomial.X := by
          rw [Polynomial.add_comp, Polynomial.X_comp]
          have h2 : (2 : ℚ[X]) = Polynomial.C 2 := (Polynomial.C_ofNat 2).symm
          rw [h2, Polynomial.C_comp]; ring
        rw [h1, Polynomial.comp_X]
      right_inv := fun p => by
        dsimp only
        rw [Polynomial.comp_assoc]
        have h1 : (Polynomial.X - 2 : ℚ[X]).comp (Polynomial.X + 2) = Polynomial.X := by
          rw [Polynomial.sub_comp, Polynomial.X_comp]
          have h2 : (2 : ℚ[X]) = Polynomial.C 2 := (Polynomial.C_ofNat 2).symm
          rw [h2, Polynomial.C_comp]; ring
        rw [h1, Polynomial.comp_X]
      map_mul' := fun p q => Polynomial.mul_comp p q _
      map_add' := fun p q => Polynomial.add_comp }
  exact (MulEquiv.irreducible_iff shiftEquiv.toMulEquiv).mpr hirr_Q

private lemma graphCrit_two_mul_conj_normSq_le_trace {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    {Q R S : ℤ[X]}
    (hPQ : (G.adjMatrix ℤ).charpoly =
      Polynomial.X ^ (Fintype.card W % 2) * Q.comp (Polynomial.X ^ 2))
    (hQRS : Q = R * S)
    (hSnocyc : ∀ z : ℂ, Polynomial.aeval z S = 0 →
      ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z = 2 + ζ + ζ⁻¹)
    {β : ℂ} (hβ_alg : IsAlgebraic ℚ β)
    (hmin_β : minpoly ℚ β = (S.comp (Polynomial.X + 2)).map (Int.castRingHom ℚ)) :
    2 * ∑ z ∈ conjFinset β, ‖z‖ ^ 2 ≤
      ∑ i : Fin (Fintype.card W), (G.adjEigenvalues i ^ 2 - 2) ^ 2 := by
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
  have hPmap := charpoly_adjMatrix_complex_eq_prod G
  have hz_pos : ∀ z ∈ conjFinset β,
      ∃ i : Fin (Fintype.card W), (z + 2) = ((G.adjEigenvalues i : ℂ) ^ 2) ∧
        0 < G.adjEigenvalues i := by
    intro z hz
    have hz_min : Polynomial.aeval z (minpoly ℚ β) = 0 :=
      (Polynomial.mem_rootSet.mp ((mem_conjFinset_iff hβ_alg).mp hz)).right
    rw [hmin_β] at hz_min
    -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
    change Polynomial.aeval z ((S.comp (Polynomial.X + 2)).map (algebraMap ℤ ℚ)) = 0 at hz_min
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_comp] at hz_min
    have hz2_S : Polynomial.aeval (z + 2) S = 0 := by simpa [map_ofNat] using hz_min
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (z + 2) (show 0 < 2 by omega)
    have hPx : ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).eval x = 0 := by
      have haev : Polynomial.aeval x (G.adjMatrix ℤ).charpoly = 0 := by
        rw [hPQ, map_mul, Polynomial.aeval_comp]
        simp only [map_pow, Polynomial.aeval_X, hx, hQRS, map_mul, hz2_S, mul_zero]
      rw [Polynomial.eval_map]; simpa [Polynomial.aeval_def] using haev
    rw [hPmap, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hPx
    obtain ⟨i, -, hi⟩ := hPx
    have hxi : x = (G.adjEigenvalues i : ℂ) := sub_eq_zero.mp (by simpa using hi)
    have hne0 : G.adjEigenvalues i ≠ 0 := by
      intro h0
      have hz2_0 : z + 2 = 0 := by rw [← hx, hxi, h0]; norm_num
      exact hSnocyc (z + 2) hz2_S ⟨-1, isRootOfUnity_neg_one, by rw [hz2_0]; norm_num⟩
    by_cases hpos : 0 < G.adjEigenvalues i
    · exact ⟨i, by rw [← hx, hxi], hpos⟩
    · refine ⟨i.rev, ?_, ?_⟩
      · rw [hbip.adjEigenvalues_rev, ← hx, hxi]; push_cast; ring
      · rw [hbip.adjEigenvalues_rev]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hne0]
  classical
  choose idx hidx_eq hidx_pos using hz_pos
  set fpos : ℂ → Fin (Fintype.card W) :=
    fun z => if hz : z ∈ conjFinset β then idx z hz else ⟨0, hW_pos⟩
  have hfpos_eq : ∀ z (hz : z ∈ conjFinset β), fpos z = idx z hz := fun z hz => by
    simp only [fpos, hz, ↓reduceDIte]
  have hidx_inj : Set.InjOn fpos (conjFinset β) := by
    intro z1 hz1 z2 hz2 heq
    have h1 := hidx_eq z1 hz1
    have h2 := hidx_eq z2 hz2
    rw [hfpos_eq z1 hz1, hfpos_eq z2 hz2] at heq
    rw [heq] at h1
    linear_combination h1 - h2
  set fneg : ℂ → Fin (Fintype.card W) := fun z => (fpos z).rev
  have hfneg_inj : Set.InjOn fneg (conjFinset β) := fun z1 hz1 z2 hz2 h =>
    hidx_inj hz1 hz2 (Fin.rev_injective h)
  have hdisj : Disjoint ((conjFinset β).image fpos) ((conjFinset β).image fneg) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_image] at hj1 hj2
    obtain ⟨z1, hz1, rfl⟩ := hj1
    obtain ⟨z2, hz2, h2⟩ := hj2
    have hp1 : 0 < G.adjEigenvalues (fpos z1) := by rw [hfpos_eq z1 hz1]; exact hidx_pos z1 hz1
    have hp2 : 0 < G.adjEigenvalues (fpos z2) := by rw [hfpos_eq z2 hz2]; exact hidx_pos z2 hz2
    have hneg : G.adjEigenvalues (fneg z2) = -G.adjEigenvalues (fpos z2) :=
      hbip.adjEigenvalues_rev (fpos z2)
    rw [h2] at hneg
    linarith
  have hnorm_eq : ∀ z ∈ conjFinset β, (G.adjEigenvalues (fpos z) ^ 2 - 2) ^ 2 = ‖z‖ ^ 2 := by
    intro z hz
    have h1 : z + 2 = ((G.adjEigenvalues (fpos z) : ℂ) ^ 2) := by
      rw [hfpos_eq z hz]; exact hidx_eq z hz
    have heq : z = ((G.adjEigenvalues (fpos z) ^ 2 - 2 : ℝ) : ℂ) := by
      calc z = (z + 2) - 2 := by ring
        _ = ((G.adjEigenvalues (fpos z) : ℂ) ^ 2) - 2 := by rw [h1]
        _ = ((G.adjEigenvalues (fpos z) ^ 2 - 2 : ℝ) : ℂ) := by push_cast; ring
    have hnorm : ‖z‖ = |G.adjEigenvalues (fpos z) ^ 2 - 2| :=
      (congrArg norm heq).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
    rw [hnorm, sq_abs]
  have hsum_pos : ∑ j ∈ (conjFinset β).image fpos, (G.adjEigenvalues j ^ 2 - 2) ^ 2 =
      ∑ z ∈ conjFinset β, ‖z‖ ^ 2 := by
    rw [Finset.sum_image hidx_inj]; exact Finset.sum_congr rfl fun z hz => hnorm_eq z hz
  have hsum_neg : ∑ j ∈ (conjFinset β).image fneg, (G.adjEigenvalues j ^ 2 - 2) ^ 2 =
      ∑ z ∈ conjFinset β, ‖z‖ ^ 2 := by
    rw [Finset.sum_image hfneg_inj]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [show G.adjEigenvalues (fneg z) ^ 2 = G.adjEigenvalues (fpos z) ^ 2 by
      simp only [fneg, hbip.adjEigenvalues_rev, neg_sq]]
    exact hnorm_eq z hz
  have hunion := Finset.sum_le_univ_sum_of_nonneg (s := ((conjFinset β).image fpos) ∪
      ((conjFinset β).image fneg)) (f := fun i => (G.adjEigenvalues i ^ 2 - 2) ^ 2)
    (fun _ => sq_nonneg _)
  rw [Finset.sum_union hdisj, hsum_pos, hsum_neg] at hunion
  linarith

/-- **Large-degree criterion** (the closing argument of the proof of Theorem 10.0.1, for a
bipartite graph with a Salem factor). Under the hypotheses of
`bipartite_salem_factor_properties`, suppose in addition that `48 < S.natDegree` and
`2 * |W| + K < (9 / 4) * (2 * S.natDegree)`, where `∑ i, (λ_i ^ 2 - 2) ^ 2 = 2 * |W| + K` is the
sum over all eigenvalues `λ_i` of `G`. Then `ρ(G)` is a simple root of the characteristic
polynomial, `ρ(G) ^ 2` is not a cyclotomic integer, and `ℚ(ρ(G) ^ 2)/ℚ` is not abelian.
The proof applies Corollary 9.0.3 to `β = ρ(G) ^ 2 - 2`, whose conjugates `μ ^ 2 - 2` each arise
from the two eigenvalues `±μ`. -/
theorem bipartite_salem_large_deg_not_isCyclotomicInt {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (w₀ : W) (hdel : (G.induce {w : W | w ≠ w₀}).adjSpectralRadius ≤ 2)
    {Q R S : ℤ[X]}
    (hPQ : (G.adjMatrix ℤ).charpoly =
      Polynomial.X ^ (Fintype.card W % 2) * Q.comp (Polynomial.X ^ 2))
    (hQRS : Q = R * S) (hSmon : S.Monic) (hSdeg : 48 < S.natDegree)
    (hSnocyc : ∀ z : ℂ, Polynomial.aeval z S = 0 →
      ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z = 2 + ζ + ζ⁻¹)
    {K : ℝ}
    (htrace : ∑ i : Fin (Fintype.card W), (G.adjEigenvalues i ^ 2 - 2) ^ 2 =
      2 * (Fintype.card W : ℝ) + K)
    (hineq : 2 * (Fintype.card W : ℝ) + K < (9 / 4 : ℝ) * (2 * (S.natDegree : ℝ))) :
    (((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)).rootMultiplicity
      (G.adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt ((G.adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ ({((G.adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  obtain ⟨_, hS_ρ, hirr_Q, hmult1⟩ :=
    bipartite_salem_factor_properties G hconn hbip w₀ hdel hPQ hQRS hSmon (by omega) hSnocyc
  set ρ : ℝ := G.adjSpectralRadius
  have hint : IsIntegral ℤ ((ρ : ℂ) ^ 2) := ⟨S, hSmon, hS_ρ⟩
  suffices hnc : ¬ IsCyclotomicInt ((ρ : ℂ) ^ 2) from
    ⟨hmult1, hnc, not_isAbelianGalois_of_not_isCyclotomicInt hint hnc⟩
  intro hcyc
  set β : ℂ := (ρ : ℂ) ^ 2 - 2
  have hβ_cyc : IsCyclotomicInt β := by
    have h2 : IsCyclotomicInt (2 : ℂ) := by
      simpa [one_add_one_eq_two] using IsCyclotomicInt.one.add IsCyclotomicInt.one
    exact hcyc.sub h2
  have hβ_real : β.im = 0 := by
    have h1 : β = ((ρ ^ 2 - 2 : ℝ) : ℂ) := by simp [β]
    rw [h1, Complex.ofReal_im]
  set S2 : ℤ[X] := S.comp (Polynomial.X + 2)
  have hX2_eq : (Polynomial.X + 2 : ℤ[X]) = Polynomial.X + Polynomial.C 2 := by simp
  have hX2_mon : (Polynomial.X + 2 : ℤ[X]).Monic := by
    rw [hX2_eq]; exact Polynomial.monic_X_add_C (2 : ℤ)
  have hX2_deg : (Polynomial.X + 2 : ℤ[X]).natDegree = 1 := by
    rw [hX2_eq, Polynomial.natDegree_X_add_C]
  have hS2_mon : S2.Monic := hSmon.comp hX2_mon (by omega)
  have hS2_deg : S2.natDegree = S.natDegree := by
    rw [Polynomial.natDegree_comp, hX2_deg, mul_one]
  have hS2_irr : Irreducible (S2.map (Int.castRingHom ℚ)) :=
    graphCrit_shift_add_two_irreducible hirr_Q
  have hβ_root : Polynomial.aeval β (S2.map (Int.castRingHom ℚ)) = 0 := by
    -- `Int.castRingHom ℚ` is definitionally `algebraMap ℤ ℚ`
    change Polynomial.aeval β (S2.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_comp]
    simpa [β, map_ofNat] using hS_ρ
  have hmin_β : minpoly ℚ β = S2.map (Int.castRingHom ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hS2_irr hβ_root (hS2_mon.map (Int.castRingHom ℚ))).symm
  have hβ_alg : IsAlgebraic ℚ β := (IsIntegral.tower_top (R := ℤ) ⟨S2, hS2_mon, by
    -- unfold `Polynomial.eval₂` in `IsIntegral` to `Polynomial.aeval`
    change Polynomial.aeval β (S.comp (Polynomial.X + 2)) = 0
    rw [Polynomial.aeval_comp]; simpa [β, map_ofNat] using hS_ρ⟩).isAlgebraic
  have hcard_conj : (conjFinset β).card = S.natDegree := by
    rw [card_conjFinset hβ_alg, hmin_β,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hS2_deg]
  have hnt_ge : (9 / 4 : ℝ) ≤ normTrace β := by
    rcases nine_fourths_le_normTrace_or_card_conjFinset_le_of_real hβ_cyc hβ_real with
      ⟨ζ, hζ, hβ_eq⟩ | hge | ⟨hle48, -⟩
    · exfalso; exact hSnocyc ((ρ : ℂ) ^ 2) hS_ρ ⟨ζ, hζ, by linear_combination hβ_eq⟩
    · exact hge
    · omega
  have hsum_le := graphCrit_two_mul_conj_normSq_le_trace G hconn hbip hPQ hQRS hSnocyc hβ_alg hmin_β
  have hnt_def : normTrace β = (∑ z ∈ conjFinset β, ‖z‖ ^ 2) / (conjFinset β).card :=
    normTrace_of_isAlgebraic hβ_alg
  have hcard_pos : (0 : ℝ) < (conjFinset β).card := by rw [hcard_conj]; positivity
  have hsum_ge : (9 / 4 : ℝ) * (S.natDegree : ℝ) ≤ ∑ z ∈ conjFinset β, ‖z‖ ^ 2 := by
    have h1 := (le_div_iff₀ hcard_pos).mp (hnt_def ▸ hnt_ge)
    rwa [hcard_conj] at h1
  linarith

end Papers.arxiv_1004_0665
