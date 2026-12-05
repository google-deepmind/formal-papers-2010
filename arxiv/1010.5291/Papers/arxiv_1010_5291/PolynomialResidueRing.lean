module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenping Ma, Shaohui Sun, "New Class of
   Optimal Frequency-Hopping Sequences by Polynomial Residue Class Rings", arXiv:1010.5291 (v1),
   https://arxiv.org/abs/1010.5291. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Section 2 (Part 1): Polynomial Residue Class Rings and Galois Ring Extensions

This module formalizes the algebraic foundations of Section 2 (lines 122–197) of Wenping Ma and
Shaohui Sun, *"New Class of Optimal Frequency-Hopping Sequences by Polynomial Residue Class Rings"*
(`arXiv:1010.5291v1`):

* **Definition 2 (`PolyResidueRing`, `ResidueField`)**: The polynomial residue class ring
  $\Re = GF(p)[\xi] / (\omega(\xi)^k)$ and its residue field $F = GF(p)[\xi] / (\omega(\xi))$
  modeled on `AdjoinRoot (ω ^ k)` and `AdjoinRoot ω` over `ZMod p`.
* **Natural Reduction $\mu$ (`residueHom`)**: The canonical quotient homomorphism
  $\mu : \Re \to+* F$ with kernel $(\bar{\omega})$ (`ker_residueHom`), nilpotency of $\ker \mu$
  (`pow_k_eq_zero_of_mem_ker_residueHom`), and unit criterion (`isUnit_iff_residueHom_ne_zero`).
* **Frobenius Coefficient-Field Embedding (`coeffFieldEmbedding`), Unit Decomposition, Lemma 4,
  and Equation (1)**: The canonical ring homomorphism $\tau : F \to+* \Re$ splitting $\mu$, the
  direct product decomposition $\Re^\times \simeq G_{PRC} \times G_{PRA}$ (`unitsProdEquiv`),
  Lemma 4 (`lemma4_coeffFieldSubring_equiv`, `lemma4_coeffFieldSubring_carrier`), and the unique
  $\omega$-adic representation $\Re = F + F\omega + \cdots + F\omega^{k-1}$
  (`polyResidueCoordEquiv`, `polyResidueCoords`).
* **Definition 3 (`GaloisRingExt`, `ExtResidueField`)**: Polynomial reduction
  $\hat{\mu} : \Re[x] \to+* F[x]$ (`polyReductionHom`), basic irreducible polynomials
  (`IsBasicIrreducible`), the Galois ring extension $GR(\Re, r) = \Re[x]/(f(x))$ and residue field
  $GF(p^{mr}) = F[x]/(\hat{\mu}(f(x)))$, the unit group decomposition
  $GR^\times(\Re, r) \simeq G_C \times G_A$ (`extUnitsProdEquiv`), and Equations (2)–(3)
  (`galoisRingCoordEquiv`, `galoisRingCoords`, `mem_G_A_iff_coords_zero`,
  `mem_G_A_iff_exists_one_add_extOmegaElem_mul`).
-/

public section

open Polynomial

namespace Papers.arxiv_1010_5291

/-! ### Private General Helpers for Nilpotent-Kernel Reductions over Finite Fields -/

private lemma le_prime_pow_mul {p : ℕ} (hp : p.Prime) (d k : ℕ) (hd : 1 ≤ d) :
    k ≤ p ^ (d * k) := by
  have h1 : k ≤ p ^ k := (Nat.lt_pow_self hp.one_lt).le
  have h2 : k ≤ d * k := Nat.le_mul_of_pos_left k hd
  exact h1.trans (Nat.pow_le_pow_right hp.pos h2)

private lemma pow_k_eq_zero_of_ker_eq_span {R K : Type*} [CommRing R] [CommRing K]
    (π : R →+* K) (ϖ : R) {k : ℕ} (hker : RingHom.ker π = Ideal.span {ϖ})
    (hϖ : ϖ ^ k = 0) {z : R} (hz : π z = 0) : z ^ k = 0 := by
  have hmem : z ∈ Ideal.span ({ϖ} : Set R) := by
    rw [← hker]
    exact hz
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  rw [mul_pow, hϖ, zero_mul]

private lemma isUnit_iff_map_ne_zero_of_nilpotent_ker {R K : Type*} [CommRing R] [Field K]
    (π : R →+* K) (hπ : Function.Surjective π) {k : ℕ}
    (hnil : ∀ z : R, π z = 0 → z ^ k = 0) (z : R) :
    IsUnit z ↔ π z ≠ 0 := by
  refine ⟨fun hu => (hu.map π).ne_zero, fun hz => ?_⟩
  obtain ⟨b, hb⟩ := hπ (π z)⁻¹
  have h_sub : π (1 - z * b) = 0 := by
    rw [map_sub, map_one, map_mul, hb, mul_inv_cancel₀ hz, sub_self]
  have h_nil : IsNilpotent (1 - z * b) := ⟨k, hnil (1 - z * b) h_sub⟩
  have h_unit : IsUnit (z * b) := by
    have h1 : 1 - (1 - z * b) = z * b := sub_sub_cancel 1 (z * b)
    exact h1 ▸ h_nil.isUnit_one_sub
  exact isUnit_of_mul_isUnit_left h_unit

private lemma iterateFrobenius_eq_of_map_eq {R K : Type*} [CommRing R] [CommRing K]
    (p : ℕ) [Fact p.Prime] [CharP R p] (π : R →+* K) {d k : ℕ} (hd : 1 ≤ d)
    (hnil : ∀ z : R, π z = 0 → z ^ k = 0) {y₁ y₂ : R} (hy : π y₁ = π y₂) :
    iterateFrobenius R p (d * k) y₁ = iterateFrobenius R p (d * k) y₂ := by
  have hsub : π (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
  have hpow : (y₁ - y₂) ^ p ^ (d * k) = 0 :=
    pow_eq_zero_of_le (le_prime_pow_mul Fact.out d k hd) (hnil (y₁ - y₂) hsub)
  have hmap : iterateFrobenius R p (d * k) (y₁ - y₂) = 0 := by
    rwa [iterateFrobenius_def]
  rwa [map_sub, sub_eq_zero] at hmap

private noncomputable def frobeniusSection {R K : Type*} [CommRing R] [CommRing K]
    (p : ℕ) [Fact p.Prime] [CharP R p] (π : R →+* K) (hπ : Function.Surjective π)
    (d k : ℕ) (hd : 1 ≤ d) (hnil : ∀ z : R, π z = 0 → z ^ k = 0) : K →+* R where
  toFun x := iterateFrobenius R p (d * k) (hπ x).choose
  map_one' := by
    have h1 : iterateFrobenius R p (d * k) (hπ 1).choose = iterateFrobenius R p (d * k) 1 :=
      iterateFrobenius_eq_of_map_eq p π hd hnil ((hπ 1).choose_spec.trans (map_one π).symm)
    rw [h1, map_one]
  map_mul' x y := by
    have hm : iterateFrobenius R p (d * k) (hπ (x * y)).choose =
        iterateFrobenius R p (d * k) ((hπ x).choose * (hπ y).choose) :=
      iterateFrobenius_eq_of_map_eq p π hd hnil <| by
        rw [(hπ (x * y)).choose_spec, map_mul, (hπ x).choose_spec, (hπ y).choose_spec]
    rw [hm, map_mul]
  map_zero' := by
    have h0 : iterateFrobenius R p (d * k) (hπ 0).choose = iterateFrobenius R p (d * k) 0 :=
      iterateFrobenius_eq_of_map_eq p π hd hnil ((hπ 0).choose_spec.trans (map_zero π).symm)
    rw [h0, map_zero]
  map_add' x y := by
    have ha : iterateFrobenius R p (d * k) (hπ (x + y)).choose =
        iterateFrobenius R p (d * k) ((hπ x).choose + (hπ y).choose) :=
      iterateFrobenius_eq_of_map_eq p π hd hnil <| by
        rw [(hπ (x + y)).choose_spec, map_add, (hπ x).choose_spec, (hπ y).choose_spec]
    rw [ha, map_add]

private lemma frobeniusSection_apply_of_map_eq {R K : Type*} [CommRing R] [CommRing K]
    (p : ℕ) [Fact p.Prime] [CharP R p] (π : R →+* K) (hπ : Function.Surjective π)
    (d k : ℕ) (hd : 1 ≤ d) (hnil : ∀ z : R, π z = 0 → z ^ k = 0)
    {x : K} {y : R} (hy : π y = x) :
    frobeniusSection p π hπ d k hd hnil x = iterateFrobenius R p (d * k) y :=
  iterateFrobenius_eq_of_map_eq p π hd hnil ((hπ x).choose_spec.trans hy.symm)

private lemma map_frobeniusSection {R K : Type*} [CommRing R] [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP R p] (π : R →+* K) (hπ : Function.Surjective π)
    (d k : ℕ) (hd : 1 ≤ d) (hcard : Fintype.card K = p ^ d)
    (hnil : ∀ z : R, π z = 0 → z ^ k = 0) (x : K) :
    π (frobeniusSection p π hπ d k hd hnil x) = x := by
  change π (iterateFrobenius R p (d * k) (hπ x).choose) = x
  rw [iterateFrobenius_def, map_pow, (hπ x).choose_spec, pow_mul, ← hcard,
    FiniteField.pow_card_pow]

private noncomputable def unitsRangeEquivOfRightInverse {R K : Type*} [CommRing R] [Field K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x) :
    Kˣ ≃* MonoidHom.range (Units.map τ.toMonoidHom) where
  toFun := (Units.map τ.toMonoidHom).rangeRestrict
  invFun u := Units.map π.toMonoidHom u.1
  left_inv v := Units.ext (hπτ v.1)
  right_inv := by
    rintro ⟨_, ⟨v, rfl⟩⟩
    exact Subtype.ext (Units.ext (congr_arg τ (hπτ v.1)))
  map_mul' := (Units.map τ.toMonoidHom).rangeRestrict.map_mul

private noncomputable def splitUnitsProdEquiv {R K : Type*} [CommRing R] [Field K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x) :
    MonoidHom.range (Units.map τ.toMonoidHom) × MonoidHom.ker (Units.map π.toMonoidHom) ≃* Rˣ where
  toFun p := p.1.1 * p.2.1
  invFun u :=
    (⟨Units.map τ.toMonoidHom (Units.map π.toMonoidHom u),
      MonoidHom.mem_range.mpr ⟨Units.map π.toMonoidHom u, rfl⟩⟩,
     ⟨u * (Units.map τ.toMonoidHom (Units.map π.toMonoidHom u))⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        have h : Units.map π.toMonoidHom
            (Units.map τ.toMonoidHom (Units.map π.toMonoidHom u)) =
            Units.map π.toMonoidHom u := Units.ext (hπτ (π u.1))
        rw [h, mul_inv_cancel]⟩)
  left_inv := by
    rintro ⟨⟨c, hc⟩, ⟨a, ha⟩⟩
    obtain ⟨v, rfl⟩ := MonoidHom.mem_range.mp hc
    have ha' : Units.map π.toMonoidHom a = 1 := MonoidHom.mem_ker.mp ha
    have hv : Units.map π.toMonoidHom (Units.map τ.toMonoidHom v * a) = v := by
      rw [map_mul, ha', mul_one]
      exact Units.ext (hπτ v.1)
    ext
    · change (Units.map τ.toMonoidHom
        (Units.map π.toMonoidHom (Units.map τ.toMonoidHom v * a))).1 =
        (Units.map τ.toMonoidHom v).1
      rw [hv]
    · change (Units.map τ.toMonoidHom v * a *
        (Units.map τ.toMonoidHom
          (Units.map π.toMonoidHom (Units.map τ.toMonoidHom v * a)))⁻¹).1 = a.1
      rw [hv, mul_comm (Units.map τ.toMonoidHom v) a, mul_inv_cancel_right]
  right_inv u := by
    change Units.map τ.toMonoidHom (Units.map π.toMonoidHom u) *
      (u * (Units.map τ.toMonoidHom (Units.map π.toMonoidHom u))⁻¹) = u
    rw [mul_comm u, mul_inv_cancel_left]
  map_mul' p q := mul_mul_mul_comm p.1.1 q.1.1 p.2.1 q.2.1

private noncomputable def ringProdKerUnitsEquiv {R K : Type*} [CommRing R] [Field K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x)
    (hunit : ∀ z : R, IsUnit z ↔ π z ≠ 0) :
    K × MonoidHom.ker (Units.map π.toMonoidHom) ≃ R where
  toFun p := τ p.1 + ((p.2.1 : R) - 1)
  invFun z :=
    have hu : IsUnit (1 + (z - τ (π z))) :=
      (hunit _).mpr (by rw [map_add, map_one, map_sub, hπτ, sub_self, add_zero]; exact one_ne_zero)
    (π z, ⟨hu.unit, MonoidHom.mem_ker.mpr (Units.ext (by
      change π (hu.unit : R) = 1
      rw [IsUnit.unit_spec, map_add, map_one, map_sub, hπτ, sub_self, add_zero]))⟩)
  left_inv := by
    rintro ⟨x, ⟨u, hu⟩⟩
    have hu' : π (u : R) = 1 := congr_arg Units.val (MonoidHom.mem_ker.mp hu)
    have hπ_sum : π (τ x + ((u : R) - 1)) = x := by
      rw [map_add, hπτ, map_sub, hu', map_one, sub_self, add_zero]
    have hval : 1 + (τ x + ((u : R) - 1) - τ (π (τ x + ((u : R) - 1)))) = (u : R) := by
      rw [hπ_sum, add_sub_cancel_left, add_sub_cancel]
    refine Prod.ext hπ_sum (Subtype.ext (Units.ext ?_))
    exact (IsUnit.unit_spec _).trans hval
  right_inv z := by
    dsimp only
    rw [IsUnit.unit_spec, add_sub_cancel_left, add_sub_cancel]

private lemma card_kerUnits_eq {R K : Type*} [CommRing R] [Field K] [Fintype R] [Fintype K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x)
    (hunit : ∀ z : R, IsUnit z ↔ π z ≠ 0) {p d k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hK : Fintype.card K = p ^ d) (hR : Fintype.card R = p ^ (d * k)) :
    Nat.card (MonoidHom.ker (Units.map π.toMonoidHom)) = p ^ (d * (k - 1)) := by
  have heq := Nat.card_congr (ringProdKerUnitsEquiv π τ hπτ hunit)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := K),
    Nat.card_eq_fintype_card (α := R), hK, hR] at heq
  have hmul : d * k = d + d * (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, mul_add, mul_one, add_comm]
  rw [hmul, pow_add] at heq
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos d) heq

private noncomputable def adicFromCoords {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) (k : ℕ) (a : Fin k → K) : R :=
  ∑ i : Fin k, τ (a i) * ϖ ^ (i : ℕ)

private lemma adicFromCoords_add {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) (k : ℕ) (a b : Fin k → K) :
    adicFromCoords τ ϖ k (a + b) = adicFromCoords τ ϖ k a + adicFromCoords τ ϖ k b := by
  simp only [adicFromCoords, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma adicFromCoords_sub {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) (k : ℕ) (a b : Fin k → K) :
    adicFromCoords τ ϖ k (a - b) = adicFromCoords τ ϖ k a - adicFromCoords τ ϖ k b := by
  simp only [adicFromCoords, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma adicFromCoords_zero {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) (k : ℕ) :
    adicFromCoords τ ϖ k 0 = 0 := by
  simp [adicFromCoords]

private lemma adicFromCoords_smul {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) (k : ℕ) (c : K) (a : Fin k → K) :
    adicFromCoords τ ϖ k (fun i => c * a i) = τ c * adicFromCoords τ ϖ k a := by
  simp only [adicFromCoords, map_mul, mul_assoc, ← Finset.mul_sum]

private lemma map_adicFromCoords {R K : Type*} [CommRing R] [CommRing K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x)
    (ϖ : R) (hπϖ : π ϖ = 0) {k : ℕ} (hk : 1 ≤ k) (a : Fin k → K) :
    π (adicFromCoords τ ϖ k a) = a ⟨0, hk⟩ := by
  rw [adicFromCoords, map_sum, Finset.sum_eq_single ⟨0, hk⟩]
  · simp [hπτ]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [map_mul, map_pow, hπϖ, zero_pow hi0, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma adicCoords_add {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) {k : ℕ} (e : (Fin k → K) ≃ R)
    (he : ∀ c, e c = adicFromCoords τ ϖ k c) (a b : R) :
    e.symm (a + b) = e.symm a + e.symm b :=
  e.injective <| by
    rw [e.apply_symm_apply, he, adicFromCoords_add, ← he, ← he,
      e.apply_symm_apply, e.apply_symm_apply]

private lemma adicCoords_zero {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) {k : ℕ} (e : (Fin k → K) ≃ R)
    (he : ∀ c, e c = adicFromCoords τ ϖ k c) :
    e.symm 0 = 0 :=
  e.injective <| by rw [e.apply_symm_apply, he, adicFromCoords_zero]

private lemma adicCoords_smul {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) {k : ℕ} (e : (Fin k → K) ≃ R)
    (he : ∀ c, e c = adicFromCoords τ ϖ k c) (c : K) (a : R) (i : Fin k) :
    e.symm (τ c * a) i = c * e.symm a i := by
  revert i
  rw [← funext_iff]
  exact e.injective <| by
    rw [e.apply_symm_apply, he, adicFromCoords_smul, ← he, e.apply_symm_apply]

private lemma adicFromCoords_one {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) {k : ℕ} (hk : 1 ≤ k) :
    adicFromCoords τ ϖ k (fun i : Fin k => if (i : ℕ) = 0 then 1 else 0) = 1 := by
  rw [adicFromCoords, Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma adicFromCoords_mul {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) {k : ℕ} (hϖ : ϖ ^ k = 0) (a b : Fin k → K) :
    adicFromCoords τ ϖ k a * adicFromCoords τ ϖ k b =
      adicFromCoords τ ϖ k (fun l : Fin k =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) ≤ (l : ℕ)),
          a i * b ⟨(l : ℕ) - (i : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩) := by
  unfold adicFromCoords
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hzero : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
      (fun p => ¬ (p.1 : ℕ) + (p.2 : ℕ) < k),
      τ (a p.1) * ϖ ^ (p.1 : ℕ) * (τ (b p.2) * ϖ ^ (p.2 : ℕ)) = 0 := by
    intro p hp
    have hge : k ≤ (p.1 : ℕ) + (p.2 : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    calc
      τ (a p.1) * ϖ ^ (p.1 : ℕ) * (τ (b p.2) * ϖ ^ (p.2 : ℕ))
        = τ (a p.1 * b p.2) * ϖ ^ ((p.1 : ℕ) + (p.2 : ℕ)) := by
          rw [map_mul, pow_add]; ring
      _ = 0 := by rw [pow_eq_zero_of_le hge hϖ, mul_zero]
  rw [Finset.univ_product_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin k × Fin k => (p.1 : ℕ) + (p.2 : ℕ) < k),
      Finset.sum_eq_zero hzero, add_zero]
  simp_rw [map_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (x : Σ l : Fin k, Fin k) _ =>
      (x.2, ⟨(x.1 : ℕ) - (x.2 : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.1.2⟩)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rw [Nat.add_sub_of_le hx.2.2]
    exact x.1.2
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
    have h2 : x₁.2 = x₂.2 := congr_arg Prod.fst heq
    have hsub : (x₁.1 : ℕ) - (x₁.2 : ℕ) = (x₂.1 : ℕ) - (x₂.2 : ℕ) :=
      congr_arg (fun p : Fin k × Fin k => (p.2 : ℕ)) heq
    have h1 : x₁.1 = x₂.1 := Fin.ext (by
      have := hx₁.2.2; have := hx₂.2.2; have h2v : (x₁.2 : ℕ) = (x₂.2 : ℕ) := congr_arg Fin.val h2
      omega)
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨⟨⟨(p.1 : ℕ) + (p.2 : ℕ), hp.2⟩, p.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, Nat.le_add_right _ _⟩
    · refine Prod.ext rfl (Fin.ext ?_)
      simp
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter] at hx
    dsimp only
    have hpow : ϖ ^ (x.1 : ℕ) = ϖ ^ (x.2 : ℕ) * ϖ ^ ((x.1 : ℕ) - (x.2 : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le hx.2.2]
    rw [map_mul, hpow]
    ring

private lemma adicCoords_mul {R K : Type*} [CommRing R] [CommRing K]
    (τ : K →+* R) (ϖ : R) {k : ℕ} (hϖ : ϖ ^ k = 0) (e : (Fin k → K) ≃ R)
    (he : ∀ c, e c = adicFromCoords τ ϖ k c) (a b : R) (l : Fin k) :
    e.symm (a * b) l =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) ≤ (l : ℕ)),
        e.symm a i * e.symm b ⟨(l : ℕ) - (i : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ := by
  revert l
  rw [← funext_iff]
  exact e.injective <| by
    rw [e.apply_symm_apply, he, ← adicFromCoords_mul τ ϖ hϖ, ← he, ← he,
      e.apply_symm_apply, e.apply_symm_apply]

private lemma adicFromCoords_injective {R K : Type*} [CommRing R] [Field K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x)
    (ϖ : R) (hπϖ : π ϖ = 0) {k : ℕ} (hϖ_ne : ∀ i < k, ϖ ^ i ≠ 0)
    (hunit : ∀ z : R, IsUnit z ↔ π z ≠ 0) :
    Function.Injective (adicFromCoords τ ϖ k) := by
  intro a b hab
  suffices ∀ c : Fin k → K, adicFromCoords τ ϖ k c = 0 →
      ∀ n < k, ∀ j : Fin k, (j : ℕ) = n → c j = 0 by
    ext j
    rw [← sub_eq_zero]
    exact this (a - b) (by rw [adicFromCoords_sub, hab, sub_self]) j.1 j.2 j rfl
  intro c hc n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn j hjn
    have hsum : adicFromCoords τ ϖ k c =
        ϖ ^ n * ∑ i ∈ Finset.univ.filter (fun i : Fin k => n ≤ (i : ℕ)),
          τ (c i) * ϖ ^ ((i : ℕ) - n) := by
      rw [adicFromCoords, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => n ≤ (i : ℕ))]
      have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬n ≤ (i : ℕ)),
          τ (c i) * ϖ ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hil : (i : ℕ) < n := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
        rw [ih i.1 hil (hil.trans hn) i rfl, map_zero, zero_mul]
      rw [hlt, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : n ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hle]
    have hπu : π (∑ i ∈ Finset.univ.filter (fun i : Fin k => n ≤ (i : ℕ)),
        τ (c i) * ϖ ^ ((i : ℕ) - n)) = c j := by
      rw [map_sum, Finset.sum_eq_single j]
      · simp [hjn, hπτ]
      · intro i hi hij
        have hle : n ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        have hne : (i : ℕ) - n ≠ 0 := by
          have hij' : (i : ℕ) ≠ n := fun h => hij (Fin.ext (h.trans hjn.symm))
          omega
        rw [map_mul, map_pow, hπϖ, zero_pow hne, mul_zero]
      · intro hj_not
        exfalso
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjn.symm.le⟩)
    by_contra hcj
    have hu_unit : IsUnit (∑ i ∈ Finset.univ.filter (fun i : Fin k => n ≤ (i : ℕ)),
        τ (c i) * ϖ ^ ((i : ℕ) - n)) := (hunit _).mpr (hπu.symm ▸ hcj)
    have hmul0 : ϖ ^ n * ∑ i ∈ Finset.univ.filter (fun i : Fin k => n ≤ (i : ℕ)),
        τ (c i) * ϖ ^ ((i : ℕ) - n) = 0 := hsum.symm.trans hc
    exact hϖ_ne n hn ((hu_unit.mul_left_eq_zero).mp hmul0)

private lemma adicFromCoords_bijective {R K : Type*} [CommRing R] [Field K] [Fintype R] [Fintype K]
    (π : R →+* K) (τ : K →+* R) (hπτ : ∀ x : K, π (τ x) = x)
    (ϖ : R) (hπϖ : π ϖ = 0) {k : ℕ} (hϖ_ne : ∀ i < k, ϖ ^ i ≠ 0)
    (hunit : ∀ z : R, IsUnit z ↔ π z ≠ 0)
    (hcard : Fintype.card R = Fintype.card K ^ k) :
    Function.Bijective (adicFromCoords τ ϖ k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨adicFromCoords_injective π τ hπτ ϖ hπϖ hϖ_ne hunit, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, hcard]

/-! ### Part 1: Definition 2 and Natural Reduction Homomorphism $\mu$ (lines 127–138) -/

variable (p : ℕ) [Fact p.Prime] (ω : (ZMod p)[X]) [Fact (Irreducible ω)] (k : ℕ)

/-- **Definition 2** (Ma–Sun, Section 2, lines 127–133):
The polynomial residue class ring $\Re = GF(p)[\xi] / (\omega(\xi)^k)$, modeled as
`AdjoinRoot (ω ^ k)`. -/
abbrev PolyResidueRing : Type := AdjoinRoot (ω ^ k)

/-- The residue field $F = GF(p)[\xi] / (\omega(\xi))$ of $\Re$ (Section 2, lines 135–136),
modeled as `AdjoinRoot ω`. -/
abbrev ResidueField : Type := AdjoinRoot ω

/-- The image $\bar{\omega}$ of $\omega(\xi)$ in $\Re = GF(p)[\xi] / (\omega(\xi)^k)$. -/
noncomputable def omegaElem : PolyResidueRing p ω k :=
  AdjoinRoot.mk (ω ^ k) ω

variable {p ω k}

omit [Fact (Irreducible ω)] in
/-- In $\Re = GF(p)[\xi] / (\omega(\xi)^k)$, $\bar{\omega}^k = 0$. -/
@[simp]
theorem omegaElem_pow_eq_zero : (omegaElem p ω k) ^ k = 0 := by
  rw [omegaElem, ← map_pow, AdjoinRoot.mk_self]

/-- For $i < k$, $\bar{\omega}^i \ne 0$ in $\Re = GF(p)[\xi] / (\omega(\xi)^k)$. -/
theorem omegaElem_pow_ne_zero {i : ℕ} (hi : i < k) :
    (omegaElem p ω k) ^ i ≠ 0 := by
  rw [omegaElem, ← map_pow, ne_eq, AdjoinRoot.mk_eq_zero]
  intro hdvd
  have hω_irr : Irreducible ω := Fact.out
  have hω_pos : 0 < ω.natDegree := hω_irr.natDegree_pos
  have h_le := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero i hω_irr.ne_zero)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h_le
  exact (Nat.mul_lt_mul_of_pos_right hi hω_pos).not_ge h_le

/-- The natural reduction homomorphism $\mu : \Re \to+* F$ given by $\mu(a) = a \bmod \omega(\xi)$
(Section 2, lines 135–138). -/
noncomputable def residueHom (hk : 1 ≤ k) :
    PolyResidueRing p ω k →+* ResidueField p ω :=
  AdjoinRoot.lift (algebraMap (ZMod p) (ResidueField p ω)) (AdjoinRoot.root ω) <| by
    rw [← Polynomial.aeval_def, map_pow, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_pow (Nat.ne_of_gt hk)]

@[simp]
theorem residueHom_mk (hk : 1 ≤ k) (g : (ZMod p)[X]) :
    residueHom hk (AdjoinRoot.mk (ω ^ k) g) = AdjoinRoot.mk ω g := by
  rw [residueHom, AdjoinRoot.lift_mk, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

@[simp]
theorem residueHom_root (hk : 1 ≤ k) :
    residueHom hk (AdjoinRoot.root (ω ^ k)) = AdjoinRoot.root ω := by
  rw [residueHom, AdjoinRoot.lift_root]

theorem residueHom_surjective (hk : 1 ≤ k) :
    Function.Surjective (residueHom (p := p) (ω := ω) hk) := by
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih g => exact ⟨AdjoinRoot.mk (ω ^ k) g, residueHom_mk hk g⟩

@[simp]
theorem residueHom_omegaElem (hk : 1 ≤ k) :
    residueHom hk (omegaElem p ω k) = 0 := by
  rw [omegaElem, residueHom_mk, AdjoinRoot.mk_self]

private lemma exists_omegaElem_mul_of_residueHom_eq_zero (hk : 1 ≤ k)
    {a : PolyResidueRing p ω k} (ha : residueHom hk a = 0) :
    ∃ c : PolyResidueRing p ω k, a = omegaElem p ω k * c := by
  induction a using AdjoinRoot.induction_on with
  | ih g =>
    rw [residueHom_mk, AdjoinRoot.mk_eq_zero] at ha
    obtain ⟨q, rfl⟩ := ha
    exact ⟨AdjoinRoot.mk (ω ^ k) q, by rw [map_mul, omegaElem]⟩

/-- The kernel of the reduction homomorphism $\mu : \Re \to+* F$ is the principal ideal generated
by $\bar{\omega} = \text{omegaElem } p\ \omega\ k$. -/
theorem ker_residueHom (hk : 1 ≤ k) :
    RingHom.ker (residueHom (p := p) (ω := ω) hk) = Ideal.span {omegaElem p ω k} := by
  refine le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (residueHom_omegaElem hk)))
  intro x hx
  obtain ⟨c, rfl⟩ := exists_omegaElem_mul_of_residueHom_eq_zero hk hx
  exact Ideal.mem_span_singleton.mpr ⟨c, rfl⟩

/-- Any element $a \in \ker \mu$ satisfies $a^k = 0$ in $\Re$. -/
theorem pow_k_eq_zero_of_mem_ker_residueHom (hk : 1 ≤ k) {a : PolyResidueRing p ω k}
    (ha : residueHom hk a = 0) : a ^ k = 0 :=
  pow_k_eq_zero_of_ker_eq_span (residueHom hk) (omegaElem p ω k) (ker_residueHom hk)
    omegaElem_pow_eq_zero ha

/-- An element $a \in \Re$ is a unit if and only if $\mu(a) \ne 0$. -/
theorem isUnit_iff_residueHom_ne_zero (hk : 1 ≤ k) (a : PolyResidueRing p ω k) :
    IsUnit a ↔ residueHom hk a ≠ 0 :=
  isUnit_iff_map_ne_zero_of_nilpotent_ker (residueHom hk) (residueHom_surjective hk)
    (fun _ hz => pow_k_eq_zero_of_mem_ker_residueHom hk hz) a

variable (p ω k)

/-- `Fintype` structure on $F = GF(p)[\xi] / (\omega(\xi))$ from `AdjoinRoot.powerBasis`. -/
noncomputable scoped instance fintypeResidueField : Fintype (ResidueField p ω) :=
  Module.fintypeOfFintype (AdjoinRoot.powerBasis (Fact.out : Irreducible ω).ne_zero).basis

/-- The residue field $F = GF(p)[\xi] / (\omega(\xi))$ has cardinality $p^m$, where
$m = \deg(\omega)$. -/
theorem card_residueField : Fintype.card (ResidueField p ω) = p ^ ω.natDegree := by
  have hω : ω ≠ 0 := (Fact.out : Irreducible ω).ne_zero
  rw [Module.card_fintype (AdjoinRoot.powerBasis hω).basis, ZMod.card, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim]

/-- `Fintype` structure on $\Re = GF(p)[\xi] / (\omega(\xi)^k)$ from `AdjoinRoot.powerBasis`. -/
noncomputable scoped instance fintypePolyResidueRing : Fintype (PolyResidueRing p ω k) :=
  Module.fintypeOfFintype
    (AdjoinRoot.powerBasis (pow_ne_zero k (Fact.out : Irreducible ω).ne_zero)).basis

/-- The polynomial residue class ring $\Re = GF(p)[\xi] / (\omega(\xi)^k)$ has cardinality
$p^{mk}$, where $m = \deg(\omega)$. -/
theorem card_polyResidueRing :
    Fintype.card (PolyResidueRing p ω k) = p ^ (ω.natDegree * k) := by
  have hωk : ω ^ k ≠ 0 := pow_ne_zero k (Fact.out : Irreducible ω).ne_zero
  rw [Module.card_fintype (AdjoinRoot.powerBasis hωk).basis, ZMod.card, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim, Polynomial.natDegree_pow, mul_comm]

scoped instance charPResidueField : CharP (ResidueField p ω) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueField p ω)).injective p

variable {p ω k}

theorem nontrivial_polyResidueRing (hk : 1 ≤ k) : Nontrivial (PolyResidueRing p ω k) := by
  refine AdjoinRoot.nontrivial (ω ^ k) ?_
  have hpos : 0 < (ω ^ k).natDegree := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_pos hk (Fact.out : Irreducible ω).natDegree_pos
  exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hpos)

/-- For $1 \le k$, $\Re = GF(p)[\xi] / (\omega(\xi)^k)$ has characteristic $p$. -/
theorem charP_polyResidueRing (hk : 1 ≤ k) : CharP (PolyResidueRing p ω k) p := by
  have _ : Nontrivial (PolyResidueRing p ω k) := nontrivial_polyResidueRing hk
  exact charP_of_injective_algebraMap (algebraMap (ZMod p) (PolyResidueRing p ω k)).injective p

/-! ### Part 2: Frobenius Coefficient-Field Embedding $\tau : F \to+* \Re$, Unit Groups
$G_{PRC}, G_{PRA}$, Lemma 4, and Equation (1) (lines 138–155) -/

/-- The canonical Frobenius coefficient-field embedding $\tau : F \to+* \Re$ lifting any residue
class $x = g \bmod \omega \in F$ to $(g \bmod \omega^k)^{p^{mk}} \in \Re$. -/
noncomputable def coeffFieldEmbedding (hk : 1 ≤ k) :
    ResidueField p ω →+* PolyResidueRing p ω k :=
  let _ : CharP (PolyResidueRing p ω k) p := charP_polyResidueRing hk
  frobeniusSection p (residueHom hk) (residueHom_surjective hk) ω.natDegree k
    (Fact.out : Irreducible ω).natDegree_pos
    (fun _ hz => pow_k_eq_zero_of_mem_ker_residueHom hk hz)

theorem coeffFieldEmbedding_mk (hk : 1 ≤ k) (g : (ZMod p)[X]) :
    let _ : CharP (PolyResidueRing p ω k) p := charP_polyResidueRing hk
    coeffFieldEmbedding hk (AdjoinRoot.mk ω g) =
      iterateFrobenius (PolyResidueRing p ω k) p (ω.natDegree * k) (AdjoinRoot.mk (ω ^ k) g) := by
  let _ : CharP (PolyResidueRing p ω k) p := charP_polyResidueRing hk
  exact frobeniusSection_apply_of_map_eq p (residueHom hk) (residueHom_surjective hk)
    ω.natDegree k (Fact.out : Irreducible ω).natDegree_pos
    (fun _ hz => pow_k_eq_zero_of_mem_ker_residueHom hk hz) (residueHom_mk hk g)

@[simp]
theorem residueHom_coeffFieldEmbedding (hk : 1 ≤ k) (x : ResidueField p ω) :
    residueHom hk (coeffFieldEmbedding hk x) = x := by
  let _ : CharP (PolyResidueRing p ω k) p := charP_polyResidueRing hk
  exact map_frobeniusSection p (residueHom hk) (residueHom_surjective hk) ω.natDegree k
    (Fact.out : Irreducible ω).natDegree_pos (card_residueField p ω)
    (fun _ hz => pow_k_eq_zero_of_mem_ker_residueHom hk hz) x

theorem coeffFieldEmbedding_injective (hk : 1 ≤ k) :
    Function.Injective (coeffFieldEmbedding (p := p) (ω := ω) hk) :=
  Function.LeftInverse.injective (residueHom_coeffFieldEmbedding hk)

/-- The cyclic unit subgroup $G_{PRC} \le \Re^\times$ of order $p^m - 1$ (Section 2, lines 145–148),
defined as the image of $F^\times$ under the coefficient-field embedding $\tau : F \to+* \Re$. -/
@[expose]
noncomputable def G_PRC (hk : 1 ≤ k) : Subgroup (PolyResidueRing p ω k)ˣ :=
  MonoidHom.range (Units.map (coeffFieldEmbedding hk).toMonoidHom)

/-- The Abelian 1-unit subgroup $G_{PRA} = \ker(\mu^\times) \le \Re^\times$ of order $p^{m(k-1)}$
(Section 2, lines 145–148). -/
@[expose]
noncomputable def G_PRA (hk : 1 ≤ k) : Subgroup (PolyResidueRing p ω k)ˣ :=
  MonoidHom.ker (Units.map (residueHom hk).toMonoidHom)

/-- Multiplicative isomorphism $F^\times \simeq* G_{PRC}$. -/
noncomputable def G_PRC_mulEquiv_units (hk : 1 ≤ k) :
    (ResidueField p ω)ˣ ≃* G_PRC (p := p) (ω := ω) hk :=
  unitsRangeEquivOfRightInverse (residueHom hk) (coeffFieldEmbedding hk)
    (residueHom_coeffFieldEmbedding hk)

/-- $G_{PRC}$ is a cyclic group (Section 2, line 147). -/
theorem isCyclic_G_PRC (hk : 1 ≤ k) : IsCyclic (G_PRC (p := p) (ω := ω) hk) :=
  (G_PRC_mulEquiv_units hk).isCyclic.mp inferInstance

/-- $G_{PRC}$ has order $p^m - 1$, where $m = \deg(\omega)$ (Section 2, line 147). -/
theorem card_G_PRC (hk : 1 ≤ k) :
    Nat.card (G_PRC (p := p) (ω := ω) hk) = p ^ ω.natDegree - 1 := by
  rw [← Nat.card_congr (G_PRC_mulEquiv_units hk).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units, card_residueField]

/-- Direct product decomposition of the unit group $\Re^\times \simeq* G_{PRC} \times G_{PRA}$
(Section 2, lines 145–148). -/
noncomputable def unitsProdEquiv (hk : 1 ≤ k) :
    G_PRC (p := p) (ω := ω) hk × G_PRA (p := p) (ω := ω) hk ≃* (PolyResidueRing p ω k)ˣ :=
  splitUnitsProdEquiv (residueHom hk) (coeffFieldEmbedding hk)
    (residueHom_coeffFieldEmbedding hk)

/-- $G_{PRA}$ has order $p^{m(k-1)}$, where $m = \deg(\omega)$ (Section 2, lines 147–148). -/
theorem card_G_PRA (hk : 1 ≤ k) :
    Nat.card (G_PRA (p := p) (ω := ω) hk) = p ^ (ω.natDegree * (k - 1)) :=
  card_kerUnits_eq (residueHom hk) (coeffFieldEmbedding hk)
    (residueHom_coeffFieldEmbedding hk) (isUnit_iff_residueHom_ne_zero hk) hk
    (card_residueField p ω) (card_polyResidueRing p ω k)

/-- The coefficient-field subring $\{G_{PRC}, 0\} \le \Re$ (Lemma 4, lines 149–151). -/
noncomputable def coeffFieldSubring (hk : 1 ≤ k) : Subring (PolyResidueRing p ω k) :=
  (coeffFieldEmbedding hk).range

/-- **Lemma 4** (Ma–Sun, Section 2, lines 149–151):
The subring $\{G_{PRC}, 0\}$ of $\Re$ is isomorphic as a ring to the residue field $F$. -/
noncomputable def lemma4_coeffFieldSubring_equiv (hk : 1 ≤ k) :
    ResidueField p ω ≃+* coeffFieldSubring (p := p) (ω := ω) hk where
  toFun := (coeffFieldEmbedding hk).rangeRestrict
  invFun y := residueHom hk y.1
  left_inv := residueHom_coeffFieldEmbedding hk
  right_inv := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact Subtype.ext (congr_arg (coeffFieldEmbedding hk) (residueHom_coeffFieldEmbedding hk x))
  map_mul' := (coeffFieldEmbedding hk).rangeRestrict.map_mul
  map_add' := (coeffFieldEmbedding hk).rangeRestrict.map_add

/-- **Lemma 4 (Carrier Identification)** (Ma–Sun, Section 2, lines 149–151):
The underlying set of `coeffFieldSubring hk` is $\{0\} \cup G_{PRC}$. -/
theorem lemma4_coeffFieldSubring_carrier (hk : 1 ≤ k) :
    (coeffFieldSubring (p := p) (ω := ω) hk : Set (PolyResidueRing p ω k)) =
      {0} ∪ { a : PolyResidueRing p ω k |
        ∃ u ∈ G_PRC (p := p) (ω := ω) hk, (u : PolyResidueRing p ω k) = a } := by
  ext a
  simp only [coeffFieldSubring, RingHom.coe_range, Set.mem_range, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · left
      rw [hx, map_zero]
    · right
      exact ⟨Units.map (coeffFieldEmbedding hk).toMonoidHom (Units.mk0 x hx),
        ⟨Units.mk0 x hx, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨v, rfl⟩, rfl⟩)
    · exact ⟨0, map_zero _⟩
    · exact ⟨v.1, rfl⟩

/-- **Equation (1)** (Ma–Sun, Section 2, lines 138–144):
Evaluation of an $\omega$-adic coordinate tuple $a = (a_0, \ldots, a_{k-1}) \in F^k$ as
$\sum_{i=0}^{k-1} \tau(a_i) \bar{\omega}^i \in \Re$. -/
noncomputable def polyResidueFromCoords (hk : 1 ≤ k)
    (a : Fin k → ResidueField p ω) : PolyResidueRing p ω k :=
  ∑ i : Fin k, coeffFieldEmbedding hk (a i) * (omegaElem p ω k) ^ (i : ℕ)

theorem polyResidueFromCoords_apply (hk : 1 ≤ k) (a : Fin k → ResidueField p ω) :
    polyResidueFromCoords hk a =
      ∑ i : Fin k, coeffFieldEmbedding hk (a i) * (omegaElem p ω k) ^ (i : ℕ) := by rfl

theorem polyResidueFromCoords_injective (hk : 1 ≤ k) :
    Function.Injective (polyResidueFromCoords (p := p) (ω := ω) hk) :=
  adicFromCoords_injective (residueHom hk) (coeffFieldEmbedding hk)
    (residueHom_coeffFieldEmbedding hk) (omegaElem p ω k) (residueHom_omegaElem hk)
    (fun _ hi => omegaElem_pow_ne_zero hi) (isUnit_iff_residueHom_ne_zero hk)

theorem polyResidueFromCoords_bijective (hk : 1 ≤ k) :
    Function.Bijective (polyResidueFromCoords (p := p) (ω := ω) hk) :=
  adicFromCoords_bijective (residueHom hk) (coeffFieldEmbedding hk)
    (residueHom_coeffFieldEmbedding hk) (omegaElem p ω k) (residueHom_omegaElem hk)
    (fun _ hi => omegaElem_pow_ne_zero hi) (isUnit_iff_residueHom_ne_zero hk)
    (by rw [card_polyResidueRing, card_residueField, pow_mul])

/-- **Equation (1)** (Ma–Sun, Section 2, lines 138–144):
The unique $\omega$-adic representation equivalence
$(F^k) \simeq \Re = F + F\omega + \cdots + F\omega^{k-1}$. -/
noncomputable def polyResidueCoordEquiv (hk : 1 ≤ k) :
    (Fin k → ResidueField p ω) ≃ PolyResidueRing p ω k :=
  Equiv.ofBijective (polyResidueFromCoords hk) (polyResidueFromCoords_bijective hk)

/-- The $\omega$-adic coordinate extraction map $\Re \to (F^k)$ inverse to
`polyResidueFromCoords`. -/
noncomputable def polyResidueCoords (hk : 1 ≤ k) :
    PolyResidueRing p ω k → (Fin k → ResidueField p ω) :=
  (polyResidueCoordEquiv hk).symm

@[simp]
theorem polyResidueCoordEquiv_apply (hk : 1 ≤ k) (c : Fin k → ResidueField p ω) :
    polyResidueCoordEquiv hk c = polyResidueFromCoords hk c := by rfl

@[simp]
theorem polyResidueCoordEquiv_symm_apply (hk : 1 ≤ k) (a : PolyResidueRing p ω k) :
    (polyResidueCoordEquiv hk).symm a = polyResidueCoords hk a := by rfl

@[simp]
theorem polyResidueFromCoords_polyResidueCoords (hk : 1 ≤ k) (a : PolyResidueRing p ω k) :
    polyResidueFromCoords hk (polyResidueCoords hk a) = a :=
  (polyResidueCoordEquiv hk).apply_symm_apply a

@[simp]
theorem polyResidueCoords_polyResidueFromCoords (hk : 1 ≤ k)
    (c : Fin k → ResidueField p ω) :
    polyResidueCoords hk (polyResidueFromCoords hk c) = c :=
  (polyResidueCoordEquiv hk).symm_apply_apply c

@[simp]
theorem polyResidueCoords_zero_eq_residueHom (hk : 1 ≤ k) (a : PolyResidueRing p ω k) :
    polyResidueCoords hk a ⟨0, hk⟩ = residueHom hk a := by
  have h := map_adicFromCoords (residueHom hk) (coeffFieldEmbedding hk)
    (residueHom_coeffFieldEmbedding hk) (omegaElem p ω k) (residueHom_omegaElem hk) hk
    (polyResidueCoords hk a)
  change residueHom hk (polyResidueFromCoords hk (polyResidueCoords hk a)) = _ at h
  rw [polyResidueFromCoords_polyResidueCoords] at h
  exact h.symm

theorem polyResidueCoords_add (hk : 1 ≤ k) (a b : PolyResidueRing p ω k) :
    polyResidueCoords hk (a + b) = polyResidueCoords hk a + polyResidueCoords hk b :=
  adicCoords_add (coeffFieldEmbedding hk) (omegaElem p ω k) (polyResidueCoordEquiv hk)
    (fun _ => rfl) a b

@[simp]
theorem polyResidueCoords_zero (hk : 1 ≤ k) :
    polyResidueCoords (p := p) (ω := ω) hk 0 = 0 :=
  adicCoords_zero (coeffFieldEmbedding hk) (omegaElem p ω k) (polyResidueCoordEquiv hk)
    (fun _ => rfl)

theorem polyResidueCoords_coeffFieldEmbedding_mul (hk : 1 ≤ k)
    (c : ResidueField p ω) (a : PolyResidueRing p ω k) (i : Fin k) :
    polyResidueCoords hk (coeffFieldEmbedding hk c * a) i = c * polyResidueCoords hk a i :=
  adicCoords_smul (coeffFieldEmbedding hk) (omegaElem p ω k) (polyResidueCoordEquiv hk)
    (fun _ => rfl) c a i

theorem polyResidueCoords_one (hk : 1 ≤ k) (i : Fin k) :
    polyResidueCoords (p := p) (ω := ω) hk 1 i = if (i : ℕ) = 0 then 1 else 0 := by
  have h : polyResidueCoords (p := p) (ω := ω) hk 1 =
      fun j : Fin k => if (j : ℕ) = 0 then 1 else 0 :=
    (polyResidueCoordEquiv hk).injective <| by
      rw [polyResidueCoordEquiv_apply, polyResidueFromCoords_polyResidueCoords]
      exact (adicFromCoords_one (coeffFieldEmbedding hk) (omegaElem p ω k) hk).symm
  exact congr_fun h i

theorem polyResidueCoords_mul (hk : 1 ≤ k) (a b : PolyResidueRing p ω k) (l : Fin k) :
    polyResidueCoords hk (a * b) l =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) ≤ (l : ℕ)),
        polyResidueCoords hk a i *
          polyResidueCoords hk b ⟨(l : ℕ) - (i : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ :=
  adicCoords_mul (coeffFieldEmbedding hk) (omegaElem p ω k) omegaElem_pow_eq_zero
    (polyResidueCoordEquiv hk) (fun _ => rfl) a b l

/-! ### Part 3: Polynomial Reduction $\hat{\mu}$, Basic Irreducibles, Definition 3 ($GR(\Re, r)$),
$G_C \times G_A$, and Equations (2)–(3) (lines 156–197) -/

/-- The polynomial reduction homomorphism $\hat{\mu} : \Re[x] \to+* F[x]$ induced by
$\mu : \Re \to+* F$ (Section 2, lines 156–166). -/
noncomputable def polyReductionHom (hk : 1 ≤ k) :
    (PolyResidueRing p ω k)[X] →+* (ResidueField p ω)[X] :=
  Polynomial.mapRingHom (residueHom hk)

theorem polyReductionHom_apply (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) :
    polyReductionHom hk f = f.map (residueHom hk) := by
  rw [polyReductionHom, Polynomial.coe_mapRingHom]

@[simp]
theorem coeff_polyReductionHom (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) (n : ℕ) :
    (polyReductionHom hk f).coeff n = residueHom hk (f.coeff n) :=
  Polynomial.coeff_map (residueHom hk) n

/-- A polynomial $f(x) \in \Re[x]$ is basic irreducible if $\hat{\mu}(f(x))$ is irreducible in
$F[x]$ (Section 2, lines 167–168). -/
@[expose]
def IsBasicIrreducible (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) : Prop :=
  Irreducible (polyReductionHom hk f)

/-- **Definition 3** (Ma–Sun, Section 2, lines 171–174):
The Galois ring extension $GR(\Re, r) = \Re[x] / (f(x))$, modeled as `AdjoinRoot f`. -/
abbrev GaloisRingExt (f : (PolyResidueRing p ω k)[X]) : Type :=
  AdjoinRoot f

/-- The extension residue field $GF(p^{mr}) = F[x] / (\hat{\mu}(f(x)))$ of $GR(\Re, r)$
(Section 2, lines 181–183), modeled as `AdjoinRoot (polyReductionHom hk f)`. -/
abbrev ExtResidueField (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) : Type :=
  AdjoinRoot (polyReductionHom hk f)

scoped instance factIrreduciblePolyReductionHom (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
    [h : Fact (IsBasicIrreducible hk f)] : Fact (Irreducible (polyReductionHom hk f)) :=
  h

/-- `Fintype` structure on $GF(p^{mr}) = \text{ExtResidueField } hk\ f$. -/
noncomputable scoped instance fintypeExtResidueField (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
    [Fact (IsBasicIrreducible hk f)] : Fintype (ExtResidueField hk f) :=
  Module.fintypeOfFintype
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (polyReductionHom hk f)).ne_zero).basis

scoped instance charPExtResidueField (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
    [Fact (IsBasicIrreducible hk f)] : CharP (ExtResidueField hk f) p :=
  charP_of_injective_algebraMap
    (algebraMap (ResidueField p ω) (ExtResidueField hk f)).injective p

theorem natDegree_polyReductionHom (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) : (polyReductionHom hk f).natDegree = f.natDegree :=
  hf_monic.natDegree_map (residueHom hk)

/-- The extension residue field $GF(p^{mr}) = F[x] / (\hat{\mu}(f(x)))$ has cardinality $p^{mr}$,
where $m = \deg(\omega)$ and $r = \deg(f)$ (Section 2, lines 182–183). -/
theorem card_extResidueField (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) [Fact (IsBasicIrreducible hk f)] :
    Fintype.card (ExtResidueField hk f) = p ^ (ω.natDegree * f.natDegree) := by
  have hne : polyReductionHom hk f ≠ 0 :=
    (Fact.out : Irreducible (polyReductionHom hk f)).ne_zero
  rw [Module.card_fintype (AdjoinRoot.powerBasis hne).basis, card_residueField,
    Fintype.card_fin, AdjoinRoot.powerBasis_dim, natDegree_polyReductionHom hk hf_monic,
    ← pow_mul]

/-- `Fintype` structure on $GR(\Re, r) = \Re[x] / (f(x))$ for monic $f$, via
`AdjoinRoot.powerBasis'`. -/
@[instance_reducible]
noncomputable def fintypeGaloisRingExt {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) : Fintype (GaloisRingExt f) :=
  Module.fintypeOfFintype (AdjoinRoot.powerBasis' hf_monic).basis

/-- The Galois ring extension $GR(\Re, r) = \Re[x] / (f(x))$ has cardinality $p^{mkr}$, where
$m = \deg(\omega)$ and $r = \deg(f)$. -/
theorem card_galoisRingExt {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) :
    @Fintype.card (GaloisRingExt f) (fintypeGaloisRingExt hf_monic) =
      p ^ (ω.natDegree * k * f.natDegree) := by
  let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
  rw [Module.card_fintype (AdjoinRoot.powerBasis' hf_monic).basis, card_polyResidueRing,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim, ← pow_mul]

/-- For $1 \le k$, monic $f$, and $1 \le \deg(f)$, the natural algebra map
$\Re \to+* GR(\Re, r)$ is injective. -/
theorem algebraMap_galoisRingExt_injective (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) :
    Function.Injective (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)) := by
  have _ : Nontrivial (PolyResidueRing p ω k) := nontrivial_polyResidueRing hk
  exact AdjoinRoot.of.injective_of_monic_of_degree_pos hf_monic
    (Polynomial.natDegree_pos_iff_degree_pos.mp hr)

/-- For $1 \le k$, monic $f$, and $1 \le \deg(f)$, $GR(\Re, r)$ has characteristic $p$. -/
theorem charP_galoisRingExt (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) : CharP (GaloisRingExt f) p := by
  have _ : CharP (PolyResidueRing p ω k) p := charP_polyResidueRing hk
  exact charP_of_injective_algebraMap (algebraMap_galoisRingExt_injective hk hf_monic hr) p

/-- The natural reduction homomorphism $\mu_E : GR(\Re, r) \to+* GF(p^{mr})$ induced by
$\mu : \Re \to+* F$. -/
noncomputable def extResidueHom (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) :
    GaloisRingExt f →+* ExtResidueField hk f :=
  AdjoinRoot.lift ((AdjoinRoot.of (polyReductionHom hk f)).comp (residueHom hk))
    (AdjoinRoot.root (polyReductionHom hk f)) <| by
    rw [← Polynomial.eval₂_map, ← polyReductionHom_apply, AdjoinRoot.eval₂_root]

@[simp]
theorem extResidueHom_mk (hk : 1 ≤ k) (f g : (PolyResidueRing p ω k)[X]) :
    extResidueHom hk f (AdjoinRoot.mk f g) =
      AdjoinRoot.mk (polyReductionHom hk f) (polyReductionHom hk g) := by
  rw [extResidueHom, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← polyReductionHom_apply,
    ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

@[simp]
theorem extResidueHom_of (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
    (a : PolyResidueRing p ω k) :
    extResidueHom hk f (AdjoinRoot.of f a) =
      AdjoinRoot.of (polyReductionHom hk f) (residueHom hk a) := by
  rw [extResidueHom, AdjoinRoot.lift_of, RingHom.comp_apply]

private lemma polyReductionHom_map_coeffFieldEmbedding (hk : 1 ≤ k)
    (g : (ResidueField p ω)[X]) :
    polyReductionHom hk (g.map (coeffFieldEmbedding hk)) = g := by
  ext n
  rw [coeff_polyReductionHom, Polynomial.coeff_map, residueHom_coeffFieldEmbedding]

theorem extResidueHom_surjective (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) :
    Function.Surjective (extResidueHom hk f) := by
  intro y
  induction y using AdjoinRoot.induction_on with
  | ih g =>
    refine ⟨AdjoinRoot.mk f (g.map (coeffFieldEmbedding hk)), ?_⟩
    rw [extResidueHom_mk, polyReductionHom_map_coeffFieldEmbedding]

/-- The image of $\bar{\omega} \in \Re$ in the Galois ring extension $GR(\Re, r)$. -/
noncomputable def extOmegaElem (f : (PolyResidueRing p ω k)[X]) : GaloisRingExt f :=
  AdjoinRoot.of f (omegaElem p ω k)

omit [Fact (Irreducible ω)] in
@[simp]
theorem extOmegaElem_pow_eq_zero (f : (PolyResidueRing p ω k)[X]) :
    (extOmegaElem f) ^ k = 0 := by
  rw [extOmegaElem, ← map_pow, omegaElem_pow_eq_zero, map_zero]

@[simp]
theorem extResidueHom_extOmegaElem (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) :
    extResidueHom hk f (extOmegaElem f) = 0 := by
  rw [extOmegaElem, extResidueHom_of, residueHom_omegaElem, map_zero]

/-- For $1 \le k$, monic $f$, and $1 \le \deg(f)$, $(\text{extOmegaElem } f)^i \ne 0$ for all
$i < k$. -/
theorem extOmegaElem_pow_ne_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) {i : ℕ} (hi : i < k) :
    (extOmegaElem f) ^ i ≠ 0 := by
  rw [extOmegaElem, ← map_pow]
  exact (map_ne_zero_iff _ (algebraMap_galoisRingExt_injective hk hf_monic hr)).mpr
    (omegaElem_pow_ne_zero hi)

private lemma mk_mem_span_extOmegaElem_of_polyReductionHom_eq_zero (hk : 1 ≤ k)
    (f h : (PolyResidueRing p ω k)[X]) (hh_red : polyReductionHom hk h = 0) :
    AdjoinRoot.mk f h ∈ Ideal.span ({extOmegaElem f} : Set (GaloisRingExt f)) := by
  rw [h.as_sum_support_C_mul_X_pow, map_sum]
  refine Ideal.sum_mem _ fun n _ => ?_
  have hn0 : residueHom hk (h.coeff n) = 0 := by
    rw [← coeff_polyReductionHom hk h n, hh_red, Polynomial.coeff_zero]
  obtain ⟨c, hc⟩ := exists_omegaElem_mul_of_residueHom_eq_zero hk hn0
  refine Ideal.mem_span_singleton.mpr ⟨AdjoinRoot.of f c * (AdjoinRoot.root f) ^ n, ?_⟩
  have hC : AdjoinRoot.mk f (C (h.coeff n)) = AdjoinRoot.of f (h.coeff n) := rfl
  rw [map_mul, hC, hc, map_mul, map_pow, AdjoinRoot.mk_X, extOmegaElem, mul_assoc]

/-- The kernel of the reduction homomorphism $\mu_E : GR(\Re, r) \to+* GF(p^{mr})$ is the
principal ideal generated by $\bar{\omega} = \text{extOmegaElem } f$. -/
theorem ker_extResidueHom (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) :
    RingHom.ker (extResidueHom hk f) = Ideal.span {extOmegaElem f} := by
  refine le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (extResidueHom_extOmegaElem hk f)))
  intro z hz
  induction z using AdjoinRoot.induction_on with
  | ih g =>
    change extResidueHom hk f (AdjoinRoot.mk f g) = 0 at hz
    rw [extResidueHom_mk, AdjoinRoot.mk_eq_zero] at hz
    obtain ⟨qF, hqF⟩ := hz
    have ⟨h, hmk_eq, hh_red⟩ : ∃ h : (PolyResidueRing p ω k)[X],
        AdjoinRoot.mk f g = AdjoinRoot.mk f h ∧ polyReductionHom hk h = 0 := by
      refine ⟨g - f * qF.map (coeffFieldEmbedding hk), ?_, ?_⟩
      · rw [AdjoinRoot.mk_eq_mk, sub_sub_cancel]
        exact dvd_mul_right f _
      · rw [map_sub, map_mul, polyReductionHom_map_coeffFieldEmbedding, hqF, sub_self]
    rw [hmk_eq]
    exact mk_mem_span_extOmegaElem_of_polyReductionHom_eq_zero hk f h hh_red

/-- Any element $z \in \ker \mu_E$ satisfies $z^k = 0$ in $GR(\Re, r)$. -/
theorem pow_k_eq_zero_of_mem_ker_extResidueHom (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    {z : GaloisRingExt f} (hz : extResidueHom hk f z = 0) : z ^ k = 0 :=
  pow_k_eq_zero_of_ker_eq_span (extResidueHom hk f) (extOmegaElem f)
    (ker_extResidueHom hk f) (extOmegaElem_pow_eq_zero f) hz

/-- An element $z \in GR(\Re, r)$ is a unit if and only if $\mu_E(z) \ne 0$. -/
theorem isUnit_iff_extResidueHom_ne_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    [Fact (IsBasicIrreducible hk f)] (z : GaloisRingExt f) :
    IsUnit z ↔ extResidueHom hk f z ≠ 0 :=
  isUnit_iff_map_ne_zero_of_nilpotent_ker (extResidueHom hk f) (extResidueHom_surjective hk f)
    (fun _ hz => pow_k_eq_zero_of_mem_ker_extResidueHom hk hz) z

/-- The Frobenius coefficient-field embedding $\tau_E : GF(p^{mr}) \to+* GR(\Re, r)$ splitting
$\mu_E : GR(\Re, r) \to+* GF(p^{mr})$. -/
noncomputable def extCoeffFieldEmbedding (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    ExtResidueField hk f →+* GaloisRingExt f :=
  let _ : CharP (GaloisRingExt f) p := charP_galoisRingExt hk hf_monic hr
  frobeniusSection p (extResidueHom hk f) (extResidueHom_surjective hk f)
    (ω.natDegree * f.natDegree) k
    (Nat.mul_pos (Fact.out : Irreducible ω).natDegree_pos hr)
    (fun _ hz => pow_k_eq_zero_of_mem_ker_extResidueHom hk hz)

@[simp]
theorem extResidueHom_extCoeffFieldEmbedding (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (x : ExtResidueField hk f) :
    extResidueHom hk f (extCoeffFieldEmbedding hk hf_monic hr x) = x := by
  let _ : CharP (GaloisRingExt f) p := charP_galoisRingExt hk hf_monic hr
  exact map_frobeniusSection p (extResidueHom hk f) (extResidueHom_surjective hk f)
    (ω.natDegree * f.natDegree) k
    (Nat.mul_pos (Fact.out : Irreducible ω).natDegree_pos hr)
    (card_extResidueField hk hf_monic)
    (fun _ hz => pow_k_eq_zero_of_mem_ker_extResidueHom hk hz) x

theorem extCoeffFieldEmbedding_injective (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Function.Injective (extCoeffFieldEmbedding hk hf_monic hr) :=
  Function.LeftInverse.injective (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr)

/-- Compatibility of the Frobenius coefficient-field embeddings
$\tau_E : GF(p^{mr}) \to+* GR(\Re, r)$ and $\tau : F \to+* \Re$ on scalars $c \in F$. -/
theorem extCoeffFieldEmbedding_algebraMap (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (c : ResidueField p ω) :
    extCoeffFieldEmbedding hk hf_monic hr
        (algebraMap (ResidueField p ω) (ExtResidueField hk f) c) =
      algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) (coeffFieldEmbedding hk c) := by
  let _ : CharP (GaloisRingExt f) p := charP_galoisRingExt hk hf_monic hr
  have hmap : extResidueHom hk f (AdjoinRoot.of f (coeffFieldEmbedding hk c)) =
      AdjoinRoot.of (polyReductionHom hk f) c := by
    rw [extResidueHom_of, residueHom_coeffFieldEmbedding]
  change extCoeffFieldEmbedding hk hf_monic hr (AdjoinRoot.of (polyReductionHom hk f) c) =
    AdjoinRoot.of f (coeffFieldEmbedding hk c)
  rw [extCoeffFieldEmbedding, frobeniusSection_apply_of_map_eq p (extResidueHom hk f)
    (extResidueHom_surjective hk f) (ω.natDegree * f.natDegree) k
    (Nat.mul_pos (Fact.out : Irreducible ω).natDegree_pos hr)
    (fun _ hz => pow_k_eq_zero_of_mem_ker_extResidueHom hk hz) hmap]
  rw [iterateFrobenius_def, ← map_pow, ← map_pow, mul_assoc, pow_mul, ← card_residueField p ω,
    FiniteField.pow_card_pow]

/-- The cyclic unit subgroup $G_C \le GR^\times(\Re, r)$ of order $p^{mr} - 1$
(Section 2, lines 177–181). -/
@[expose]
noncomputable def G_C (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Subgroup (GaloisRingExt f)ˣ :=
  MonoidHom.range (Units.map (extCoeffFieldEmbedding hk hf_monic hr).toMonoidHom)

/-- The Abelian 1-unit subgroup $G_A = \ker(\mu_E^\times) \le GR^\times(\Re, r)$ of order
$p^{m(k-1)r}$ (Section 2, lines 177–181). -/
@[expose]
noncomputable def G_A (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X]) :
    Subgroup (GaloisRingExt f)ˣ :=
  MonoidHom.ker (Units.map (extResidueHom hk f).toMonoidHom)

/-- Multiplicative isomorphism $GF(p^{mr})^\times \simeq* G_C$. -/
noncomputable def G_C_mulEquiv_units (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    (ExtResidueField hk f)ˣ ≃* G_C hk hf_monic hr :=
  unitsRangeEquivOfRightInverse (extResidueHom hk f) (extCoeffFieldEmbedding hk hf_monic hr)
    (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr)

@[simp]
theorem coe_G_C_mulEquiv_units_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (u : (ExtResidueField hk f)ˣ) :
    (((G_C_mulEquiv_units hk hf_monic hr u : G_C hk hf_monic hr) :
      (GaloisRingExt f)ˣ) : GaloisRingExt f) =
      extCoeffFieldEmbedding hk hf_monic hr (u : ExtResidueField hk f) := by rfl

/-- $G_C$ is a cyclic group (Section 2, line 180). -/
theorem isCyclic_G_C (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    IsCyclic (G_C hk hf_monic hr) :=
  (G_C_mulEquiv_units hk hf_monic hr).isCyclic.mp inferInstance

/-- $G_C$ has order $p^{mr} - 1$ (Section 2, line 180). -/
theorem card_G_C (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Nat.card (G_C hk hf_monic hr) = p ^ (ω.natDegree * f.natDegree) - 1 := by
  rw [← Nat.card_congr (G_C_mulEquiv_units hk hf_monic hr).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units, card_extResidueField hk hf_monic]

/-- Direct product decomposition of the unit group $GR^\times(\Re, r) \simeq* G_C \times G_A$
(Section 2, lines 177–181). -/
noncomputable def extUnitsProdEquiv (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    G_C hk hf_monic hr × G_A hk f ≃* (GaloisRingExt f)ˣ :=
  splitUnitsProdEquiv (extResidueHom hk f) (extCoeffFieldEmbedding hk hf_monic hr)
    (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr)

@[simp]
theorem extUnitsProdEquiv_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (q : G_C hk hf_monic hr × G_A hk f) :
    extUnitsProdEquiv hk hf_monic hr q = q.1.1 * q.2.1 := by rfl

/-- $G_A$ has order $p^{m(k-1)r}$, where $m = \deg(\omega)$ and $r = \deg(f)$
(Section 2, lines 180–181). -/
theorem card_G_A (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Nat.card (G_A hk f) = p ^ (ω.natDegree * (k - 1) * f.natDegree) := by
  let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
  have hcard : Nat.card (G_A hk f) = p ^ (ω.natDegree * f.natDegree * (k - 1)) :=
    card_kerUnits_eq (extResidueHom hk f) (extCoeffFieldEmbedding hk hf_monic hr)
      (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr)
      (isUnit_iff_extResidueHom_ne_zero hk) hk
      (card_extResidueField hk hf_monic)
      (by rw [card_galoisRingExt hf_monic, mul_right_comm])
  rw [hcard, mul_right_comm]

/-- **Equation (2)** (Ma–Sun, Section 2, lines 185–192):
Evaluation of an $\omega$-adic coordinate tuple $\alpha = (\alpha_0, \ldots, \alpha_{k-1}) \in E^k$
in $GR(\Re, r)$ as $\sum_{i=0}^{k-1} \tau_E(\alpha_i) \bar{\omega}^i$. -/
noncomputable def galoisRingFromCoords (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : Fin k → ExtResidueField hk f) : GaloisRingExt f :=
  ∑ i : Fin k, extCoeffFieldEmbedding hk hf_monic hr (α i) * (extOmegaElem f) ^ (i : ℕ)

theorem galoisRingFromCoords_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : Fin k → ExtResidueField hk f) :
    galoisRingFromCoords hk hf_monic hr α =
      ∑ i : Fin k, extCoeffFieldEmbedding hk hf_monic hr (α i) * (extOmegaElem f) ^ (i : ℕ) := by
  rfl

theorem algebraMap_polyResidueFromCoords (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (a : Fin k → ResidueField p ω) :
    algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) (polyResidueFromCoords hk a) =
      galoisRingFromCoords hk hf_monic hr
        (fun j => algebraMap (ResidueField p ω) (ExtResidueField hk f) (a j)) := by
  simp only [polyResidueFromCoords, galoisRingFromCoords, map_sum, map_mul, map_pow,
    extCoeffFieldEmbedding_algebraMap]
  rfl

theorem galoisRingFromCoords_injective (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Function.Injective (galoisRingFromCoords hk hf_monic hr) :=
  adicFromCoords_injective (extResidueHom hk f) (extCoeffFieldEmbedding hk hf_monic hr)
    (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr)
    (extOmegaElem f) (extResidueHom_extOmegaElem hk f)
    (fun _ hi => extOmegaElem_pow_ne_zero hk hf_monic hr hi)
    (isUnit_iff_extResidueHom_ne_zero hk)

theorem galoisRingFromCoords_bijective (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Function.Bijective (galoisRingFromCoords hk hf_monic hr) := by
  let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
  exact adicFromCoords_bijective (extResidueHom hk f) (extCoeffFieldEmbedding hk hf_monic hr)
    (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr)
    (extOmegaElem f) (extResidueHom_extOmegaElem hk f)
    (fun _ hi => extOmegaElem_pow_ne_zero hk hf_monic hr hi)
    (isUnit_iff_extResidueHom_ne_zero hk)
    (by rw [card_galoisRingExt hf_monic, card_extResidueField hk hf_monic, ← pow_mul,
      mul_right_comm])

/-- **Equation (2)** (Ma–Sun, Section 2, lines 185–192):
The unique $\omega$-adic representation equivalence
$(GF(p^{mr})^k) \simeq GR(\Re, r) =
GF(p^{mr}) + \omega GF(p^{mr}) + \cdots + \omega^{k-1} GF(p^{mr})$. -/
noncomputable def galoisRingCoordEquiv (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    (Fin k → ExtResidueField hk f) ≃ GaloisRingExt f :=
  Equiv.ofBijective (galoisRingFromCoords hk hf_monic hr)
    (galoisRingFromCoords_bijective hk hf_monic hr)

/-- The $\omega$-adic coordinate extraction map $GR(\Re, r) \to (GF(p^{mr})^k)$ inverse to
`galoisRingFromCoords`. -/
noncomputable def galoisRingCoords (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    GaloisRingExt f → (Fin k → ExtResidueField hk f) :=
  (galoisRingCoordEquiv hk hf_monic hr).symm

@[simp]
theorem galoisRingCoordEquiv_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : Fin k → ExtResidueField hk f) :
    galoisRingCoordEquiv hk hf_monic hr α = galoisRingFromCoords hk hf_monic hr α := by rfl

@[simp]
theorem galoisRingCoordEquiv_symm_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (z : GaloisRingExt f) :
    (galoisRingCoordEquiv hk hf_monic hr).symm z = galoisRingCoords hk hf_monic hr z := by rfl

@[simp]
theorem galoisRingFromCoords_galoisRingCoords (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (z : GaloisRingExt f) :
    galoisRingFromCoords hk hf_monic hr (galoisRingCoords hk hf_monic hr z) = z :=
  (galoisRingCoordEquiv hk hf_monic hr).apply_symm_apply z

@[simp]
theorem galoisRingCoords_galoisRingFromCoords (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : Fin k → ExtResidueField hk f) :
    galoisRingCoords hk hf_monic hr (galoisRingFromCoords hk hf_monic hr α) = α :=
  (galoisRingCoordEquiv hk hf_monic hr).symm_apply_apply α

@[simp]
theorem galoisRingCoords_zero_eq_extResidueHom (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (z : GaloisRingExt f) :
    galoisRingCoords hk hf_monic hr z ⟨0, hk⟩ = extResidueHom hk f z := by
  have h := map_adicFromCoords (extResidueHom hk f) (extCoeffFieldEmbedding hk hf_monic hr)
    (extResidueHom_extCoeffFieldEmbedding hk hf_monic hr) (extOmegaElem f)
    (extResidueHom_extOmegaElem hk f) hk (galoisRingCoords hk hf_monic hr z)
  change extResidueHom hk f
    (galoisRingFromCoords hk hf_monic hr (galoisRingCoords hk hf_monic hr z)) = _ at h
  rw [galoisRingFromCoords_galoisRingCoords] at h
  exact h.symm

theorem galoisRingCoords_add (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α β : GaloisRingExt f) :
    galoisRingCoords hk hf_monic hr (α + β) =
      galoisRingCoords hk hf_monic hr α + galoisRingCoords hk hf_monic hr β :=
  adicCoords_add (extCoeffFieldEmbedding hk hf_monic hr) (extOmegaElem f)
    (galoisRingCoordEquiv hk hf_monic hr) (fun _ => rfl) α β

@[simp]
theorem galoisRingCoords_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    galoisRingCoords hk hf_monic hr 0 = 0 :=
  adicCoords_zero (extCoeffFieldEmbedding hk hf_monic hr) (extOmegaElem f)
    (galoisRingCoordEquiv hk hf_monic hr) (fun _ => rfl)

theorem galoisRingCoords_extCoeffFieldEmbedding_mul (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (c : ExtResidueField hk f) (α : GaloisRingExt f) (i : Fin k) :
    galoisRingCoords hk hf_monic hr (extCoeffFieldEmbedding hk hf_monic hr c * α) i =
      c * galoisRingCoords hk hf_monic hr α i :=
  adicCoords_smul (extCoeffFieldEmbedding hk hf_monic hr) (extOmegaElem f)
    (galoisRingCoordEquiv hk hf_monic hr) (fun _ => rfl) c α i

theorem galoisRingCoords_one (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] (i : Fin k) :
    galoisRingCoords hk hf_monic hr 1 i = if (i : ℕ) = 0 then 1 else 0 := by
  have h : galoisRingCoords hk hf_monic hr 1 =
      fun j : Fin k => if (j : ℕ) = 0 then 1 else 0 :=
    (galoisRingCoordEquiv hk hf_monic hr).injective <| by
      rw [galoisRingCoordEquiv_apply, galoisRingFromCoords_galoisRingCoords]
      exact (adicFromCoords_one (extCoeffFieldEmbedding hk hf_monic hr) (extOmegaElem f) hk).symm
  exact congr_fun h i

theorem galoisRingCoords_mul (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α β : GaloisRingExt f) (l : Fin k) :
    galoisRingCoords hk hf_monic hr (α * β) l =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) ≤ (l : ℕ)),
        galoisRingCoords hk hf_monic hr α i *
          galoisRingCoords hk hf_monic hr β
            ⟨(l : ℕ) - (i : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ :=
  adicCoords_mul (extCoeffFieldEmbedding hk hf_monic hr) (extOmegaElem f)
    (extOmegaElem_pow_eq_zero f) (galoisRingCoordEquiv hk hf_monic hr) (fun _ => rfl) α β l

theorem galoisRingCoords_algebraMap (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (a : PolyResidueRing p ω k) (j : Fin k) :
    galoisRingCoords hk hf_monic hr (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) a) j =
      algebraMap (ResidueField p ω) (ExtResidueField hk f) (polyResidueCoords hk a j) := by
  have h := algebraMap_polyResidueFromCoords hk hf_monic hr (polyResidueCoords hk a)
  rw [polyResidueFromCoords_polyResidueCoords] at h
  rw [h, galoisRingCoords_galoisRingFromCoords]

/-- **Equation (3) (Coordinate-0 Form)** (Ma–Sun, Section 2, lines 194–197):
A unit $u \in GR^\times(\Re, r)$ belongs to $G_A$ if and only if its $0$-th $\omega$-adic
coordinate in $GF(p^{mr})$ is $1$. -/
theorem mem_G_A_iff_coords_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (u : (GaloisRingExt f)ˣ) :
    u ∈ G_A hk f ↔ galoisRingCoords hk hf_monic hr (u : GaloisRingExt f) ⟨0, hk⟩ = 1 := by
  rw [G_A, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  change extResidueHom hk f (u : GaloisRingExt f) = 1 ↔ _
  rw [galoisRingCoords_zero_eq_extResidueHom]

/-- **Equation (3) ($1 + \omega \gamma$ Form)** (Ma–Sun, Section 2, lines 194–197):
A unit $u \in GR^\times(\Re, r)$ belongs to $G_A$ if and only if
$(u : GR(\Re, r)) = 1 + \bar{\omega} \gamma$ for some $\gamma \in GR(\Re, r)$. -/
theorem mem_G_A_iff_exists_one_add_extOmegaElem_mul (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (u : (GaloisRingExt f)ˣ) :
    u ∈ G_A hk f ↔ ∃ γ : GaloisRingExt f, (u : GaloisRingExt f) = 1 + extOmegaElem f * γ := by
  rw [G_A, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  change extResidueHom hk f (u : GaloisRingExt f) = 1 ↔ _
  constructor
  · intro hu
    have hmem : (u : GaloisRingExt f) - 1 ∈
        Ideal.span ({extOmegaElem f} : Set (GaloisRingExt f)) := by
      rw [← ker_extResidueHom hk f, RingHom.mem_ker, map_sub, hu, map_one, sub_self]
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨γ, eq_add_of_sub_eq' hγ⟩
  · rintro ⟨γ, hγ⟩
    rw [hγ, map_add, map_one, map_mul, extResidueHom_extOmegaElem, zero_mul, add_zero]

/-- **Equation (3) (Explicit $\omega$-adic Sum Form)** (Ma–Sun, Section 2, line 197):
A unit $u \in GR^\times(\Re, r)$ belongs to $G_A$ if and only if
$(u : GR(\Re, r)) = 1 + \bar{\omega} \sum_{j=0}^{k-2} \tau_E(\gamma_j) \bar{\omega}^j$ for some
$\gamma_0, \ldots, \gamma_{k-2} \in GF(p^{mr})$. -/
theorem mem_G_A_iff_exists_one_add_extOmegaElem_sum (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (u : (GaloisRingExt f)ˣ) :
    u ∈ G_A hk f ↔
      ∃ γ : Fin (k - 1) → ExtResidueField hk f,
        (u : GaloisRingExt f) =
          1 + extOmegaElem f *
            ∑ j : Fin (k - 1),
              extCoeffFieldEmbedding hk hf_monic hr (γ j) * (extOmegaElem f) ^ (j : ℕ) := by
  constructor
  · intro hu
    refine ⟨fun j => galoisRingCoords hk hf_monic hr (u : GaloisRingExt f)
      ⟨(j : ℕ) + 1, by omega⟩, ?_⟩
    conv_lhs => rw [← galoisRingFromCoords_galoisRingCoords hk hf_monic hr (u : GaloisRingExt f)]
    rw [galoisRingFromCoords_apply]
    have h0 : galoisRingCoords hk hf_monic hr (u : GaloisRingExt f) ⟨0, hk⟩ = 1 :=
      (mem_G_A_iff_coords_zero hk hf_monic hr u).mp hu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
    simp only [h0, map_one, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij
      (fun (i : Fin k) (hi : i ∈ Finset.univ.erase ⟨0, hk⟩) =>
        ⟨(i : ℕ) - 1, by
          have hi0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (i₁ : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
      have h2 : (i₂ : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
      have hsub : (i₁ : ℕ) - 1 = (i₂ : ℕ) - 1 := congr_arg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨(j : ℕ) + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      rw [Finset.mem_erase]
      exact ⟨fun h => Nat.succ_ne_zero _ (congr_arg Fin.val h), Finset.mem_univ _⟩
    · intro i hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hidx : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin k) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0))
      rw [hidx, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  · rintro ⟨γ, hγ⟩
    exact (mem_G_A_iff_exists_one_add_extOmegaElem_mul hk u).mpr ⟨_, hγ⟩

end Papers.arxiv_1010_5291
