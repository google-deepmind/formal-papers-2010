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

public import Mathlib.FieldTheory.Finite.Trace
public import Papers.arxiv_1010_5291.PolynomialResidueRing

/-!
# Section 2 (Part 2): Galois Ring Frobenius Automorphisms and Generalized Trace

This module formalizes the Frobenius automorphisms, intermediate Galois subrings $GR(\Re, s)$,
and generalized trace functions $\mathrm{Tr}^r_s$ from Section 2 (lines 198–219) of Wenping Ma
and Shaohui Sun, *"New Class of Optimal Frequency-Hopping Sequences by Polynomial Residue Class
Rings"* (`arXiv:1010.5291v1`):

* **Frobenius Automorphism $\sigma^s$** (`galoisFrobenius`, `galoisFrobeniusAlgEquiv`):
  The relative $q = p^m$-Frobenius $\Re$-algebra automorphism of $GR(\Re, r)$ acting coordinatewise
  by $\alpha_j \mapsto \alpha_j^{q^s}$, with order $r / s$ over $GR(\Re, s)$ when $s \mid r$.
* **Intermediate Subring $GR(\Re, s)$** (`galoisRingIntermediateSubring`):
  The fixed subring of $\sigma^s$ in $GR(\Re, r)$, of cardinality $p^{mks}$ when $s \mid r$.
* **Formalization Note #1 Witnesses** (`galoisFrobeniusLiteral`, `genTraceLiteral`,
  `exists_galoisFrobeniusLiteral_ne_self_of_one_lt_natDegree`,
  `exists_not_linear_genTraceLiteral_m_gt_one`):
  Verification that the printed $p^s$ / $p^{si}$ exponents coincide with the relative $q$-Frobenius
  when $m = 1$ and fail to fix $\Re$ (and fail $F$-linearity of $\mathrm{Tr}^2_1$) when $m > 1$.
* **Generalized Trace $\mathrm{Tr}^r_s$ and Base Trace $\mathrm{Tr}^r_1$** (`genTrace`,
  `traceToBase`): Galois invariance (`genTrace_galoisFrobenius`, `traceToBase_galoisFrobenius`),
  landing in $GR(\Re, s)$ (`genTrace_mem_intermediateSubring`), $GR(\Re, s)$-linearity
  (`genTrace_add`, `genTrace_mul_left`, `traceToBase_algebraMap_mul`), equidistribution
  (`card_genTrace_fiber` showing $p^{mk(r-s)}$ solutions for any $s \mid r$ and $b \in GR(\Re, s)$,
  and `card_traceToBase_fiber`), and tower transitivity (`genTrace_one_eq_sum_genTrace`).
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_1010_5291

variable {p : ℕ} [Fact p.Prime] {ω : (ZMod p)[X]} [Fact (Irreducible ω)] {k : ℕ}

private lemma polyResidueCoords_injective (hk : 1 ≤ k) :
    Function.Injective (polyResidueCoords (p := p) (ω := ω) hk) :=
  Function.LeftInverse.injective (polyResidueFromCoords_polyResidueCoords hk)

private lemma galoisRingCoords_injective (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Function.Injective (galoisRingCoords hk hf_monic hr) :=
  Function.LeftInverse.injective (galoisRingFromCoords_galoisRingCoords hk hf_monic hr)

private lemma mod_add_sub_mod_eq {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : t < m) (i : ℕ) :
    ((t + i % m) % m + (m - i % m)) % m = t := by
  rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_sub_assoc (Nat.mod_lt i hm).le,
    Nat.add_sub_cancel_left, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma mod_sub_add_mod_eq {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : t < m) (i : ℕ) :
    ((t + (m - i % m)) % m + i % m) % m = t := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (Nat.mod_lt i hm).le,
    Nat.add_mod_right, Nat.mod_eq_of_lt ht]

/-! ### Part 1: Extension Dimension and Relative Frobenius Automorphism $\sigma^s$
(lines 198–203) -/

scoped instance finiteDimensionalExtResidueField (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
    [Fact (IsBasicIrreducible hk f)] :
    FiniteDimensional (ResidueField p ω) (ExtResidueField hk f) :=
  Module.Finite.of_basis
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (polyReductionHom hk f)).ne_zero).basis

@[simp]
theorem finrank_extResidueField (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) [Fact (IsBasicIrreducible hk f)] :
    Module.finrank (ResidueField p ω) (ExtResidueField hk f) = f.natDegree := by
  have hne : polyReductionHom hk f ≠ 0 :=
    (Fact.out : Irreducible (polyReductionHom hk f)).ne_zero
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis hne), AdjoinRoot.powerBasis_dim,
    natDegree_polyReductionHom hk hf_monic]

/-- The relative Frobenius map $\sigma^s : GR(\Re, r) \to GR(\Re, r)$ over $\Re$ acting on
$\omega$-adic coordinates in $GF(p^{mr})$ by $\alpha_j \mapsto \alpha_j^{q^s}$, where
$q = p^m = p^{\deg(\omega)}$ (Section 2, lines 198–203). -/
noncomputable def galoisFrobenius (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) : GaloisRingExt f :=
  galoisRingFromCoords hk hf_monic hr
    (fun j => (galoisRingCoords hk hf_monic hr α j) ^ ((p ^ ω.natDegree) ^ s))

@[simp]
theorem galoisRingCoords_galoisFrobenius (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) (j : Fin k) :
    galoisRingCoords hk hf_monic hr (galoisFrobenius hk hf_monic hr s α) j =
      (galoisRingCoords hk hf_monic hr α j) ^ ((p ^ ω.natDegree) ^ s) := by
  rw [galoisFrobenius, galoisRingCoords_galoisRingFromCoords]

@[simp]
theorem galoisFrobenius_zero_exp (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr 0 α = α := by
  simp only [galoisFrobenius, pow_zero, pow_one, galoisRingFromCoords_galoisRingCoords]

@[simp]
theorem galoisFrobenius_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) :
    galoisFrobenius hk hf_monic hr s 0 = 0 := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_zero, Pi.zero_apply,
    zero_pow (pow_ne_zero s (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))]

@[simp]
theorem galoisFrobenius_one (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) :
    galoisFrobenius hk hf_monic hr s 1 = 1 := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_one]
  split_ifs
  · exact one_pow _
  · exact zero_pow (pow_ne_zero s (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

theorem galoisFrobenius_add_exp (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s₁ s₂ : ℕ) (α : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr (s₁ + s₂) α =
      galoisFrobenius hk hf_monic hr s₁ (galoisFrobenius hk hf_monic hr s₂ α) := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_galoisFrobenius,
    galoisRingCoords_galoisFrobenius, add_comm s₁ s₂, pow_add, pow_mul]

theorem galoisFrobenius_add (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α β : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr s (α + β) =
      galoisFrobenius hk hf_monic hr s α + galoisFrobenius hk hf_monic hr s β := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_add, galoisRingCoords_add,
    Pi.add_apply, Pi.add_apply, galoisRingCoords_galoisFrobenius,
    galoisRingCoords_galoisFrobenius, ← pow_mul p, add_pow_char_pow]

theorem galoisFrobenius_mul (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α β : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr s (α * β) =
      galoisFrobenius hk hf_monic hr s α * galoisFrobenius hk hf_monic hr s β := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext l
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_mul, galoisRingCoords_mul]
  have hpow : (p ^ ω.natDegree) ^ s = p ^ (ω.natDegree * s) := (pow_mul p _ _).symm
  rw [hpow, ← iterateFrobenius_def (R := ExtResidueField hk f) p (ω.natDegree * s), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← hpow,
    galoisRingCoords_galoisFrobenius, galoisRingCoords_galoisFrobenius]

theorem galoisFrobenius_algebraMap (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (a : PolyResidueRing p ω k) :
    galoisFrobenius hk hf_monic hr s (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) a) =
      algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) a := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_algebraMap, ← map_pow,
    ← card_residueField p ω, FiniteField.pow_card_pow]

theorem galoisFrobenius_natDegree (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr f.natDegree α = α := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, ← pow_mul, ← card_extResidueField hk hf_monic,
    FiniteField.pow_card]

theorem galoisFrobenius_mod_natDegree (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr s α =
      galoisFrobenius hk hf_monic hr (s % f.natDegree) α := by
  apply galoisRingCoords_injective hk hf_monic hr
  ext j
  rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_galoisFrobenius]
  conv_lhs => rw [← Nat.div_add_mod s f.natDegree]
  rw [pow_add, pow_mul, pow_mul, ← pow_mul p, ← card_extResidueField hk hf_monic,
    FiniteField.pow_card_pow]

/-- The relative Frobenius map $\sigma^s$ bundled as an $\Re$-algebra automorphism of
$GR(\Re, r)$ (Section 2, lines 198–203). -/
noncomputable def galoisFrobeniusAlgEquiv (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) : GaloisRingExt f ≃ₐ[PolyResidueRing p ω k] GaloisRingExt f where
  toFun := galoisFrobenius hk hf_monic hr s
  invFun := galoisFrobenius hk hf_monic hr (f.natDegree - s % f.natDegree)
  left_inv α := by
    rw [← galoisFrobenius_add_exp, galoisFrobenius_mod_natDegree hk hf_monic hr]
    have hdiv := Nat.div_add_mod s f.natDegree
    have hlt := Nat.mod_lt s hr
    have h0 : (f.natDegree - s % f.natDegree + s) % f.natDegree = 0 := by
      rw [show f.natDegree - s % f.natDegree + s = f.natDegree * (s / f.natDegree + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
    rw [h0, galoisFrobenius_zero_exp]
  right_inv α := by
    rw [← galoisFrobenius_add_exp, galoisFrobenius_mod_natDegree hk hf_monic hr]
    have hdiv := Nat.div_add_mod s f.natDegree
    have hlt := Nat.mod_lt s hr
    have h0 : (s + (f.natDegree - s % f.natDegree)) % f.natDegree = 0 := by
      rw [show s + (f.natDegree - s % f.natDegree) = f.natDegree * (s / f.natDegree + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
    rw [h0, galoisFrobenius_zero_exp]
  map_mul' := galoisFrobenius_mul hk hf_monic hr s
  map_add' := galoisFrobenius_add hk hf_monic hr s
  commutes' := galoisFrobenius_algebraMap hk hf_monic hr s

@[simp]
theorem galoisFrobeniusAlgEquiv_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) :
    galoisFrobeniusAlgEquiv hk hf_monic hr s α = galoisFrobenius hk hf_monic hr s α := rfl

/-- When $s \mid r$ with $s > 0$, the relative Frobenius automorphism $\sigma^s$ has order $r / s$
in $\mathrm{Aut}_\Re(GR(\Re, r))$ (Section 2, lines 198–202). -/
theorem orderOf_galoisFrobeniusAlgEquiv (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (hs_pos : 0 < s) :
    orderOf (galoisFrobeniusAlgEquiv hk hf_monic hr s) = f.natDegree / s := by
  have hpow_apply : ∀ n : ℕ, ∀ α : GaloisRingExt f,
      ((galoisFrobeniusAlgEquiv hk hf_monic hr s) ^ n) α =
        galoisFrobenius hk hf_monic hr (s * n) α := by
    intro n
    induction n with
    | zero => intro α; simp
    | succ n ih =>
      intro α
      rw [pow_succ', AlgEquiv.mul_apply, ih, galoisFrobeniusAlgEquiv_apply,
        ← galoisFrobenius_add_exp, mul_add, mul_one, add_comm]
  have hq_pos : 0 < f.natDegree / s := Nat.div_pos (Nat.le_of_dvd hr hs) hs_pos
  have hpow_one : (galoisFrobeniusAlgEquiv hk hf_monic hr s) ^ (f.natDegree / s) = 1 := by
    ext α
    rw [hpow_apply, Nat.mul_div_cancel' hs, galoisFrobenius_natDegree, AlgEquiv.one_apply]
  have hdvd_ord : ∀ n : ℕ, 0 < n →
      (galoisFrobeniusAlgEquiv hk hf_monic hr s) ^ n = 1 → f.natDegree / s ≤ n := by
    intro n hn h1
    by_contra hlt
    have hsn_lt : s * n < f.natDegree := by
      calc
        s * n < s * (f.natDegree / s) := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hlt) hs_pos
        _ = f.natDegree := Nat.mul_div_cancel' hs
    obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ExtResidueField hk f)ˣ)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_extResidueField hk hf_monic] at hu
    let α : GaloisRingExt f := extCoeffFieldEmbedding hk hf_monic hr (u : ExtResidueField hk f)
    have hα := AlgEquiv.congr_fun h1 α
    rw [hpow_apply, AlgEquiv.one_apply] at hα
    have h0 := congr_arg (fun z => galoisRingCoords hk hf_monic hr z ⟨0, hk⟩) hα
    rw [galoisRingCoords_galoisFrobenius, galoisRingCoords_zero_eq_extResidueHom,
      extResidueHom_extCoeffFieldEmbedding] at h0
    have hupow : u ^ ((p ^ ω.natDegree) ^ (s * n) - 1) = 1 := by
      have hpos : 1 ≤ (p ^ ω.natDegree) ^ (s * n) :=
        Nat.one_le_pow _ _ (Nat.pow_pos (Fact.out : p.Prime).pos)
      apply Units.ext
      have hmul : (u ^ ((p ^ ω.natDegree) ^ (s * n) - 1) : (ExtResidueField hk f)ˣ) * u =
          1 * u := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]
        exact Units.ext h0
      exact congr_arg Units.val (mul_right_cancel hmul)
    have hle : orderOf u ≤ (p ^ ω.natDegree) ^ (s * n) - 1 := by
      have hlt1 : 1 < (p ^ ω.natDegree) ^ (s * n) := by
        have hm : 0 < ω.natDegree := (Fact.out : Irreducible ω).natDegree_pos
        rw [← pow_mul]
        exact Nat.one_lt_pow (Nat.mul_pos hm (Nat.mul_pos hs_pos hn)).ne'
          (Fact.out : p.Prime).one_lt
      exact orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hlt1) hupow
    have hstrict : (p ^ ω.natDegree) ^ (s * n) - 1 < p ^ (ω.natDegree * f.natDegree) - 1 := by
      rw [← pow_mul]
      have hm : 0 < ω.natDegree := (Fact.out : Irreducible ω).natDegree_pos
      have hltp : p ^ (ω.natDegree * (s * n)) < p ^ (ω.natDegree * f.natDegree) :=
        Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.mul_lt_mul_of_pos_left hsn_lt hm)
      have hpos : 1 ≤ p ^ (ω.natDegree * (s * n)) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      omega
    exact (hu ▸ hle).not_gt hstrict
  have hord_pos : 0 < orderOf (galoisFrobeniusAlgEquiv hk hf_monic hr s) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hq_pos, hpow_one⟩).orderOf_pos
  exact le_antisymm
    (Nat.le_of_dvd hq_pos (orderOf_dvd_of_pow_eq_one hpow_one))
    (hdvd_ord _ hord_pos (pow_orderOf_eq_one _))

/-! ### Part 2: Intermediate Subring $GR(\Re, s)$ and Fixed Subfield $GF(p^{ms})$ -/

/-- The fixed subfield $E_s = \{x \in GF(p^{mr}) \mid x^{q^s} = x\} \cong GF(p^{ms})$ inside
$GF(p^{mr})$. -/
noncomputable def extResidueFixedSubfield (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    [Fact (IsBasicIrreducible hk f)] (s : ℕ) : Subfield (ExtResidueField hk f) where
  carrier := { x : ExtResidueField hk f | x ^ ((p ^ ω.natDegree) ^ s) = x }
  mul_mem' {a b} ha hb := by
    change (a * b) ^ _ = a * b
    rw [mul_pow, ha, hb]
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change (a + b) ^ _ = a + b
    rw [← pow_mul p, add_pow_char_pow, pow_mul p, ha, hb]
  zero_mem' := zero_pow (pow_ne_zero s (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  neg_mem' {a} ha := by
    change (-a) ^ _ = -a
    have hsub : (0 - a) ^ ((p ^ ω.natDegree) ^ s) = 0 - a := by
      rw [← pow_mul p, sub_pow_char_pow, pow_mul p,
        zero_pow (pow_ne_zero s (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)), ha]
    simpa using hsub
  inv_mem' {a} ha := by
    change a⁻¹ ^ _ = a⁻¹
    rw [inv_pow, ha]

theorem card_extResidueFixedSubfield (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (hs_pos : 0 < s) :
    Nat.card (extResidueFixedSubfield hk (f := f) s) = p ^ (ω.natDegree * s) := by
  classical
  let E := ExtResidueField hk f
  let q := p ^ ω.natDegree
  have hq_ge : 2 ≤ q := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hm : 1 ≤ ω.natDegree := (Fact.out : Irreducible ω).natDegree_pos
    calc
      2 ≤ p ^ 1 := by rw [pow_one]; exact hp
      _ ≤ p ^ ω.natDegree := Nat.pow_le_pow_right (by omega) hm
  have hqs_ge : 2 ≤ q ^ s := by
    calc
      2 ≤ q ^ 1 := by rw [pow_one]; exact hq_ge
      _ ≤ q ^ s := Nat.pow_le_pow_right (by omega) hs_pos
  have hdvd : q ^ s - 1 ∣ q ^ f.natDegree - 1 := by
    obtain ⟨t, ht⟩ := hs
    rw [ht, pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (q ^ s) 1 t
  have hqr_eq : q ^ f.natDegree = p ^ (ω.natDegree * f.natDegree) := (pow_mul p _ _).symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_extResidueField hk hf_monic,
    ← hqr_eq] at hg
  let m := (q ^ f.natDegree - 1) / (q ^ s - 1)
  have hm_mul : (q ^ s - 1) * m = q ^ f.natDegree - 1 := Nat.mul_div_cancel' hdvd
  let h : Eˣ := g ^ m
  have hh_pow : ∀ j : ℕ, h ^ j = 1 ↔ (q ^ s - 1) ∣ j := by
    intro j
    rw [show h ^ j = g ^ (m * j) from (pow_mul g m j).symm, ← orderOf_dvd_iff_pow_eq_one,
      hg, ← hm_mul]
    have hm_pos : 0 < m := by
      have hqr_pos : 0 < q ^ f.natDegree - 1 := by
        have : 2 ≤ q ^ f.natDegree := by
          calc
            2 ≤ q ^ 1 := by rw [pow_one]; exact hq_ge
            _ ≤ q ^ f.natDegree := Nat.pow_le_pow_right (by omega) hr
        omega
      exact Nat.pos_of_mul_pos_left (hm_mul.symm ▸ hqr_pos)
    rw [mul_comm (q ^ s - 1) m, mul_dvd_mul_iff_left hm_pos.ne']
  have hbij : Option (Fin (q ^ s - 1)) ≃ extResidueFixedSubfield hk (f := f) s :=
    Equiv.ofBijective
      (fun o => match o with
        | none => ⟨0, (extResidueFixedSubfield hk (f := f) s).zero_mem⟩
        | some j => ⟨((h ^ (j : ℕ) : Eˣ) : E), by
            change ((h ^ (j : ℕ) : Eˣ) : E) ^ (q ^ s) = ((h ^ (j : ℕ) : Eˣ) : E)
            have h1 : h ^ (q ^ s - 1) = 1 := (hh_pow _).mpr dvd_rfl
            have h2 : (h ^ (j : ℕ)) ^ (q ^ s - 1) = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
            have h3 : (h ^ (j : ℕ)) ^ (q ^ s) = h ^ (j : ℕ) := by
              calc
                (h ^ (j : ℕ)) ^ (q ^ s)
                  = (h ^ (j : ℕ)) ^ ((q ^ s - 1) + 1) :=
                    congrArg ((h ^ (j : ℕ)) ^ ·) (Nat.sub_add_cancel (by omega : 1 ≤ q ^ s)).symm
                _ = h ^ (j : ℕ) := by rw [pow_add, h2, one_mul, pow_one]
            exact congr_arg Units.val h3⟩)
      ⟨by
        rintro (rfl | j₁) (rfl | j₂) heq
        · rfl
        · exfalso
          exact Units.ne_zero (h ^ (j₂ : ℕ)) (congr_arg Subtype.val heq).symm
        · exfalso
          exact Units.ne_zero (h ^ (j₁ : ℕ)) (congr_arg Subtype.val heq)
        · congr 1
          have hu : h ^ (j₁ : ℕ) = h ^ (j₂ : ℕ) := Units.ext (congr_arg Subtype.val heq)
          have hord : orderOf h = q ^ s - 1 := by
            apply Nat.dvd_antisymm
            · rw [orderOf_dvd_iff_pow_eq_one]; exact (hh_pow _).mpr dvd_rfl
            · exact (hh_pow _).mp (pow_orderOf_eq_one h)
          exact Fin.ext (pow_injOn_Iio_orderOf (hord.symm ▸ j₁.2) (hord.symm ▸ j₂.2) hu),
       by
        rintro ⟨x, hx⟩
        by_cases hx0 : x = 0
        · exact ⟨none, Subtype.ext hx0.symm⟩
        · let u := Units.mk0 x hx0
          have hu_pow : u ^ (q ^ s - 1) = 1 := by
            apply Units.ext
            have hmul : (u ^ (q ^ s - 1) : Eˣ) * u = 1 * u := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q ^ s), one_mul]
              exact Units.ext hx
            exact congr_arg Units.val (mul_right_cancel hmul)
          have hmem : ∃ t : ℕ, g ^ t = u := by
            have hgen : ∀ v : Eˣ, ∃ t : ℕ, g ^ t = v := by
              have htop : Subgroup.zpowers g = ⊤ := by
                apply Subgroup.eq_top_of_card_eq
                rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, Fintype.card_units,
                  card_extResidueField hk hf_monic, ← hqr_eq]
              intro v
              have hv : v ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top v
              obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hv
              have hord_pos : 0 < orderOf g := by
                rw [hg]
                have : 2 ≤ q ^ f.natDegree := by
                  calc
                    2 ≤ q ^ 1 := by rw [pow_one]; exact hq_ge
                    _ ≤ q ^ f.natDegree := Nat.pow_le_pow_right (by omega) hr
                omega
              refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
              rw [← zpow_natCast, Int.toNat_of_nonneg
                (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne')),
                zpow_mod_orderOf, hz]
            exact hgen u
          obtain ⟨t, ht⟩ := hmem
          have ht_dvd : (q ^ f.natDegree - 1) ∣ t * (q ^ s - 1) := by
            rw [← hg, orderOf_dvd_iff_pow_eq_one, pow_mul, ht, hu_pow]
          rw [← hm_mul, mul_comm (q ^ s - 1) m, mul_dvd_mul_iff_right (by omega : q ^ s - 1 ≠ 0)]
            at ht_dvd
          obtain ⟨j, rfl⟩ := ht_dvd
          have hj_lt : j % (q ^ s - 1) < q ^ s - 1 := Nat.mod_lt j (by omega)
          refine ⟨some ⟨j % (q ^ s - 1), hj_lt⟩, Subtype.ext ?_⟩
          change ((h ^ (j % (q ^ s - 1)) : Eˣ) : E) = x
          have hmod : h ^ (j % (q ^ s - 1)) = h ^ j := by
            have h1 : h ^ (q ^ s - 1) = 1 := (hh_pow _).mpr dvd_rfl
            conv_rhs => rw [← Nat.div_add_mod j (q ^ s - 1), pow_add, pow_mul, h1, one_pow,
              one_mul]
          rw [hmod, show h ^ j = g ^ (m * j) from (pow_mul g m j).symm, ht]
          rfl⟩
  rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin,
    Nat.sub_add_cancel (by omega : 1 ≤ q ^ s), pow_mul]

/-- The intermediate Galois subring $GR(\Re, s) \le GR(\Re, r)$ (for $s \mid r$), defined as the
fixed subring of the relative Frobenius automorphism $\sigma^s$ (Section 2, lines 198–206). -/
noncomputable def galoisRingIntermediateSubring (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) : Subring (GaloisRingExt f) where
  carrier := { α : GaloisRingExt f | galoisFrobenius hk hf_monic hr s α = α }
  mul_mem' {a b} ha hb := by
    change galoisFrobenius hk hf_monic hr s (a * b) = a * b
    rw [galoisFrobenius_mul, ha, hb]
  one_mem' := galoisFrobenius_one hk hf_monic hr s
  add_mem' {a b} ha hb := by
    change galoisFrobenius hk hf_monic hr s (a + b) = a + b
    rw [galoisFrobenius_add, ha, hb]
  zero_mem' := galoisFrobenius_zero hk hf_monic hr s
  neg_mem' {a} ha := by
    change galoisFrobenius hk hf_monic hr s (-a) = -a
    have h0 := galoisFrobenius_add hk hf_monic hr s a (-a)
    rw [add_neg_cancel, galoisFrobenius_zero, ha] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm

theorem mem_galoisRingIntermediateSubring_iff (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) :
    α ∈ galoisRingIntermediateSubring hk hf_monic hr s ↔
      ∀ j : Fin k, galoisRingCoords hk hf_monic hr α j ∈ extResidueFixedSubfield hk (f := f) s := by
  constructor
  · intro hα j
    change (galoisRingCoords hk hf_monic hr α j) ^ ((p ^ ω.natDegree) ^ s) = _
    rw [← galoisRingCoords_galoisFrobenius hk hf_monic hr s α j, hα]
  · intro hcoords
    apply galoisRingCoords_injective hk hf_monic hr
    ext j
    rw [galoisRingCoords_galoisFrobenius]
    exact hcoords j

/-- The intermediate subring $GR(\Re, s)$ has cardinality $p^{mks}$ when $s \mid r$ and
$s > 0$. -/
theorem card_galoisRingIntermediateSubring (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (hs_pos : 0 < s) :
    Nat.card (galoisRingIntermediateSubring hk hf_monic hr s) = p ^ (ω.natDegree * k * s) := by
  let e : (Fin k → extResidueFixedSubfield hk (f := f) s) ≃
      galoisRingIntermediateSubring hk hf_monic hr s :=
    { toFun := fun c => ⟨galoisRingFromCoords hk hf_monic hr (fun j => (c j).1),
        (mem_galoisRingIntermediateSubring_iff hk hf_monic hr s _).mpr fun j => by
          rw [galoisRingCoords_galoisRingFromCoords]; exact (c j).2⟩
      invFun := fun α j => ⟨galoisRingCoords hk hf_monic hr α.1 j,
        (mem_galoisRingIntermediateSubring_iff hk hf_monic hr s α.1).mp α.2 j⟩
      left_inv := fun c => by
        ext j
        change galoisRingCoords hk hf_monic hr
          (galoisRingFromCoords hk hf_monic hr (fun j => (c j).1)) j = (c j).1
        rw [galoisRingCoords_galoisRingFromCoords]
      right_inv := fun α => Subtype.ext (galoisRingFromCoords_galoisRingCoords hk hf_monic hr α.1) }
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin,
    card_extResidueFixedSubfield hk hf_monic hr hs hs_pos, ← pow_mul, mul_right_comm]

/-! ### Part 3: Generalized Trace $\mathrm{Tr}^r_s$, Base Trace $\mathrm{Tr}^r_1$, and
Formalization Note #1 -/

/-- The generalized trace $\mathrm{Tr}^r_s(\alpha) = \sum_{i=0}^{r/s - 1} \sigma^{si}(\alpha)$
(Section 2, lines 204–208). -/
noncomputable def genTrace (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) : GaloisRingExt f :=
  ∑ i ∈ Finset.range (f.natDegree / s), galoisFrobenius hk hf_monic hr (s * i) α

/-- The trace map $\mathrm{Tr}^r_1 : GR(\Re, r) \to \Re$ to the base polynomial residue ring $\Re$,
defined coordinatewise by the field trace $\mathrm{Tr}_{GF(p^{mr})/F}$ on each $\omega$-adic
component (Section 2, lines 204–219). -/
noncomputable def traceToBase (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : GaloisRingExt f) : PolyResidueRing p ω k :=
  polyResidueFromCoords hk (fun j =>
    Algebra.trace (ResidueField p ω) (ExtResidueField hk f)
      (galoisRingCoords hk hf_monic hr α j))

@[simp]
theorem polyResidueCoords_traceToBase (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : GaloisRingExt f) (j : Fin k) :
    polyResidueCoords hk (traceToBase hk hf_monic hr α) j =
      Algebra.trace (ResidueField p ω) (ExtResidueField hk f)
        (galoisRingCoords hk hf_monic hr α j) := by
  rw [traceToBase, polyResidueCoords_polyResidueFromCoords]

/-- The image of `traceToBase` under `algebraMap : \Re \to+* GR(\Re, r)` agrees with
`genTrace hk hf_monic hr 1`. -/
theorem algebraMap_traceToBase_eq_genTrace_one (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α : GaloisRingExt f) :
    algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) (traceToBase hk hf_monic hr α) =
      genTrace hk hf_monic hr 1 α := by
  rw [traceToBase, algebraMap_polyResidueFromCoords hk hf_monic hr, galoisRingFromCoords_apply]
  have h_term : ∀ j : Fin k,
      extCoeffFieldEmbedding hk hf_monic hr
          (algebraMap (ResidueField p ω) (ExtResidueField hk f)
            (Algebra.trace (ResidueField p ω) (ExtResidueField hk f)
              (galoisRingCoords hk hf_monic hr α j))) * (extOmegaElem f) ^ (j : ℕ) =
        ∑ i ∈ Finset.range f.natDegree,
          extCoeffFieldEmbedding hk hf_monic hr
            ((galoisRingCoords hk hf_monic hr α j) ^ ((p ^ ω.natDegree) ^ i)) *
            (extOmegaElem f) ^ (j : ℕ) := by
    intro j
    rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_extResidueField hk hf_monic,
      Nat.card_eq_fintype_card, card_residueField, map_sum, Finset.sum_mul]
  simp_rw [h_term]
  rw [Finset.sum_comm]
  simp only [genTrace, Nat.div_one, one_mul, galoisFrobenius, galoisRingFromCoords_apply]

/-- The literal $p^s$-power coordinate map written in the display equation on line 201,
which coincides with `galoisFrobenius` when $m = \deg(\omega) = 1$. -/
noncomputable def galoisFrobeniusLiteral (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) : GaloisRingExt f :=
  galoisRingFromCoords hk hf_monic hr
    (fun j => (galoisRingCoords hk hf_monic hr α j) ^ (p ^ s))

/-- The literal $p^{si}$-power trace sum written on line 207, which coincides with `genTrace`
when $m = \deg(\omega) = 1$. -/
noncomputable def genTraceLiteral (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) : GaloisRingExt f :=
  ∑ i ∈ Finset.range (f.natDegree / s), galoisFrobeniusLiteral hk hf_monic hr (s * i) α

theorem galoisFrobenius_eq_literal_of_natDegree_eq_one (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (hm : ω.natDegree = 1) (s : ℕ) (α : GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr s α = galoisFrobeniusLiteral hk hf_monic hr s α := by
  simp only [galoisFrobenius, galoisFrobeniusLiteral, hm, pow_one]

theorem genTrace_eq_literal_of_natDegree_eq_one (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (hm : ω.natDegree = 1) (s : ℕ) (α : GaloisRingExt f) :
    genTrace hk hf_monic hr s α = genTraceLiteral hk hf_monic hr s α := by
  refine Finset.sum_congr rfl fun i _ =>
    galoisFrobenius_eq_literal_of_natDegree_eq_one hk hf_monic hr hm (s * i) α

/-- **Formalization Note Witness ($m > 1$)** (Ma–Sun, Section 2, lines 201 & 207):
When $m = \deg(\omega) > 1$, there exists an element $c \in F = GF(p^m)$ such that $c^p \ne c$. -/
theorem exists_pow_p_ne_self_of_one_lt_natDegree (hm : 1 < ω.natDegree) :
    ∃ c : ResidueField p ω, c ^ p ≠ c := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ResidueField p ω)ˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_residueField] at hu
  refine ⟨(u : ResidueField p ω), ?_⟩
  intro hpow
  have hp_prime : p.Prime := Fact.out
  have h_upow : u ^ (p - 1) = 1 := by
    apply Units.ext
    have hmul : (u ^ (p - 1) : (ResidueField p ω)ˣ) * u = 1 * u := by
      rw [← pow_succ, Nat.sub_add_cancel hp_prime.pos, one_mul]
      exact Units.ext hpow
    exact congr_arg Units.val (mul_right_cancel hmul)
  have hle : orderOf u ≤ p - 1 :=
    orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hp_prime.one_lt) h_upow
  have hlt : p - 1 < p ^ ω.natDegree - 1 := by
    have hpow_lt : p ^ 1 < p ^ ω.natDegree := Nat.pow_lt_pow_right hp_prime.one_lt hm
    rw [pow_one] at hpow_lt
    exact Nat.sub_lt_sub_right hp_prime.pos hpow_lt
  exact (hu ▸ hle).not_gt hlt

/-- **Formalization Note Witness ($m > 1$)** (Ma–Sun, Section 2, lines 201–203):
When $m = \deg(\omega) > 1$, the literal $p^1$-power map `galoisFrobeniusLiteral` fails to fix
the base ring $\Re$ (so it does not lie in the Galois group of $GR(\Re, r)$ over $\Re$). -/
theorem exists_galoisFrobeniusLiteral_ne_self_of_one_lt_natDegree (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (hm : 1 < ω.natDegree) :
    ∃ a : PolyResidueRing p ω k,
      galoisFrobeniusLiteral hk hf_monic hr 1
        (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) a) ≠
      algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) a := by
  obtain ⟨c, hc⟩ := exists_pow_p_ne_self_of_one_lt_natDegree hm
  refine ⟨coeffFieldEmbedding hk c, fun h_eq => ?_⟩
  have h0 := congr_arg (fun z => galoisRingCoords hk hf_monic hr z ⟨0, hk⟩) h_eq
  rw [galoisFrobeniusLiteral, galoisRingCoords_galoisRingFromCoords, pow_one,
    galoisRingCoords_algebraMap, polyResidueCoords_zero_eq_residueHom,
    residueHom_coeffFieldEmbedding, ← map_pow] at h0
  exact hc ((algebraMap (ResidueField p ω) (ExtResidueField hk f)).injective h0)

/-- **Formalization Note Witness ($m > 1$, $r = 2$)**
(Ma–Sun, Section 2, lines 201, 207, 213–215):
When $m = \deg(\omega) > 1$ and $r = \deg(f) = 2$, the literal $p^{si}$-exponent trace
`genTraceLiteral hk hf_monic hr 1` fails $F$-linearity on $GR(\Re, 2)$. -/
theorem exists_not_linear_genTraceLiteral_m_gt_one (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr2 : f.natDegree = 2)
    [Fact (IsBasicIrreducible hk f)] (hm : 1 < ω.natDegree) :
    have hr : 1 ≤ f.natDegree := by omega
    ∃ c : ResidueField p ω,
      let cE := algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) (coeffFieldEmbedding hk c)
      genTraceLiteral hk hf_monic hr 1 (cE * 1) ≠ cE * genTraceLiteral hk hf_monic hr 1 1 := by
  have hr : 1 ≤ f.natDegree := by omega
  obtain ⟨c, hc⟩ := exists_pow_p_ne_self_of_one_lt_natDegree hm
  refine ⟨c, ?_⟩
  intro cE h_eq
  have h_sum : ∀ z : GaloisRingExt f,
      genTraceLiteral hk hf_monic hr 1 z = z + galoisFrobeniusLiteral hk hf_monic hr 1 z := by
    intro z
    rw [genTraceLiteral, Nat.div_one, hr2, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [mul_zero, mul_one]
    congr 1
    simp only [galoisFrobeniusLiteral, pow_zero, pow_one, galoisRingFromCoords_galoisRingCoords]
  rw [mul_one, h_sum, h_sum] at h_eq
  have h0 := congr_arg (extResidueHom hk f) h_eq
  have h_lit : ∀ z : GaloisRingExt f,
      extResidueHom hk f (galoisFrobeniusLiteral hk hf_monic hr 1 z) =
        (extResidueHom hk f z) ^ p := by
    intro z
    rw [← galoisRingCoords_zero_eq_extResidueHom hk hf_monic hr,
      galoisFrobeniusLiteral, galoisRingCoords_galoisRingFromCoords, pow_one,
      galoisRingCoords_zero_eq_extResidueHom]
  have hcE : extResidueHom hk f cE = algebraMap (ResidueField p ω) (ExtResidueField hk f) c := by
    dsimp only [cE]
    rw [← extCoeffFieldEmbedding_algebraMap hk hf_monic hr, extResidueHom_extCoeffFieldEmbedding]
  simp only [map_add, map_mul, map_one, h_lit, hcE, one_pow, mul_add, mul_one] at h0
  rw [← map_pow, ← map_add, ← map_add] at h0
  have hinj := (algebraMap (ResidueField p ω) (ExtResidueField hk f)).injective
  exact hc (add_left_cancel (hinj h0))

/-! ### Part 4: Trace Properties (Galois Invariance, Linearity, Equidistribution, Transitivity) -/

/-- **Trace Property 1 (Galois Invariance on Base Trace)** (Ma–Sun, Section 2, line 212):
$\mathrm{Tr}^r_1(\sigma^i(\alpha)) = \mathrm{Tr}^r_1(\alpha)$ for all $i \in \mathbb{N}$. -/
theorem traceToBase_galoisFrobenius (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (i : ℕ) (α : GaloisRingExt f) :
    traceToBase hk hf_monic hr (galoisFrobenius hk hf_monic hr i α) =
      traceToBase hk hf_monic hr α := by
  apply algebraMap_galoisRingExt_injective hk hf_monic hr
  rw [algebraMap_traceToBase_eq_genTrace_one, algebraMap_traceToBase_eq_genTrace_one]
  simp only [genTrace, Nat.div_one, one_mul, ← galoisFrobenius_add_exp]
  rw [← Fin.sum_univ_eq_sum_range (fun t => galoisFrobenius hk hf_monic hr (t + i) α),
    ← Fin.sum_univ_eq_sum_range (fun t => galoisFrobenius hk hf_monic hr t α)]
  have hpos : 0 < f.natDegree := hr
  let shift : Fin f.natDegree ≃ Fin f.natDegree :=
    { toFun := fun t => ⟨(t.1 + i % f.natDegree) % f.natDegree, Nat.mod_lt _ hpos⟩
      invFun := fun t =>
        ⟨(t.1 + (f.natDegree - i % f.natDegree)) % f.natDegree, Nat.mod_lt _ hpos⟩
      left_inv := fun t => Fin.ext (mod_add_sub_mod_eq hpos t.2 i)
      right_inv := fun t => Fin.ext (mod_sub_add_mod_eq hpos t.2 i) }
  refine ((Equiv.sum_comp shift
    (fun t : Fin f.natDegree => galoisFrobenius hk hf_monic hr t.1 α)).symm.trans ?_).symm
  refine Finset.sum_congr rfl fun t _ => ?_
  change galoisFrobenius hk hf_monic hr ((t.1 + i % f.natDegree) % f.natDegree) α =
    galoisFrobenius hk hf_monic hr (t.1 + i) α
  rw [galoisFrobenius_mod_natDegree hk hf_monic hr (t.1 + i),
    Nat.add_mod t.1 (i % f.natDegree), Nat.mod_mod, ← Nat.add_mod]

/-- **Trace Property 1 (Galois Invariance on $\mathrm{Tr}^r_s$)** (Ma–Sun, Section 2, line 212):
When $s \mid r$, $\mathrm{Tr}^r_s(\sigma^{si}(\alpha)) = \mathrm{Tr}^r_s(\alpha)$ for all $i$. -/
theorem genTrace_galoisFrobenius (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (i : ℕ) (α : GaloisRingExt f) :
    genTrace hk hf_monic hr s (galoisFrobenius hk hf_monic hr (s * i) α) =
      genTrace hk hf_monic hr s α := by
  by_cases hs0 : s = 0
  · simp [genTrace, hs0]
  have hq_pos : 0 < f.natDegree / s := Nat.div_pos (Nat.le_of_dvd hr hs) (Nat.pos_of_ne_zero hs0)
  simp only [genTrace, ← galoisFrobenius_add_exp, ← mul_add]
  rw [← Fin.sum_univ_eq_sum_range
      (fun t => galoisFrobenius hk hf_monic hr (s * (t + i)) α),
    ← Fin.sum_univ_eq_sum_range (fun t => galoisFrobenius hk hf_monic hr (s * t) α)]
  let m := f.natDegree / s
  have hsm : s * m = f.natDegree := Nat.mul_div_cancel' hs
  let shift : Fin m ≃ Fin m :=
    { toFun := fun t => ⟨(t.1 + i % m) % m, Nat.mod_lt _ hq_pos⟩
      invFun := fun t => ⟨(t.1 + (m - i % m)) % m, Nat.mod_lt _ hq_pos⟩
      left_inv := fun t => Fin.ext (mod_add_sub_mod_eq hq_pos t.2 i)
      right_inv := fun t => Fin.ext (mod_sub_add_mod_eq hq_pos t.2 i) }
  refine ((Equiv.sum_comp shift
    (fun t : Fin m => galoisFrobenius hk hf_monic hr (s * t.1) α)).symm.trans ?_).symm
  refine Finset.sum_congr rfl fun t _ => ?_
  change galoisFrobenius hk hf_monic hr (s * ((t.1 + i % m) % m)) α =
    galoisFrobenius hk hf_monic hr (s * (t.1 + i)) α
  rw [galoisFrobenius_mod_natDegree hk hf_monic hr (s * (t.1 + i)), ← hsm,
    Nat.mul_mod_mul_left, Nat.add_mod t.1 (i % m), Nat.mod_mod, ← Nat.add_mod]

private lemma galoisFrobenius_sum (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) {ι : Type*} (S : Finset ι) (g : ι → GaloisRingExt f) :
    galoisFrobenius hk hf_monic hr s (∑ i ∈ S, g i) =
      ∑ i ∈ S, galoisFrobenius hk hf_monic hr s (g i) := by
  exact map_sum (galoisFrobeniusAlgEquiv hk hf_monic hr s) g S

/-- When $s \mid r$, $\mathrm{Tr}^r_s(\alpha)$ lies in the intermediate subring $GR(\Re, s)$
(Section 2, lines 204–206). -/
theorem genTrace_mem_intermediateSubring (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (α : GaloisRingExt f) :
    genTrace hk hf_monic hr s α ∈ galoisRingIntermediateSubring hk hf_monic hr s := by
  change galoisFrobenius hk hf_monic hr s (genTrace hk hf_monic hr s α) =
    genTrace hk hf_monic hr s α
  rw [genTrace, galoisFrobenius_sum]
  have h1 : ∑ i ∈ Finset.range (f.natDegree / s),
      galoisFrobenius hk hf_monic hr s (galoisFrobenius hk hf_monic hr (s * i) α) =
      genTrace hk hf_monic hr s (galoisFrobenius hk hf_monic hr (s * 1) α) := by
    rw [genTrace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← galoisFrobenius_add_exp, ← galoisFrobenius_add_exp, mul_one, add_comm]
  rw [h1]
  exact genTrace_galoisFrobenius hk hf_monic hr hs 1 α

/-- **Trace Property 2 ($GR(\Re, s)$-Additivity)** (Ma–Sun, Section 2, lines 213–215):
$\mathrm{Tr}^r_s(\alpha + \beta) = \mathrm{Tr}^r_s(\alpha) + \mathrm{Tr}^r_s(\beta)$. -/
theorem genTrace_add (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α β : GaloisRingExt f) :
    genTrace hk hf_monic hr s (α + β) =
      genTrace hk hf_monic hr s α + genTrace hk hf_monic hr s β := by
  simp only [genTrace, galoisFrobenius_add, Finset.sum_add_distrib]

@[simp]
theorem genTrace_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) :
    genTrace hk hf_monic hr s 0 = 0 := by
  simp [genTrace]

/-- **Trace Property 2 ($GR(\Re, s)$-Linearity)** (Ma–Sun, Section 2, lines 213–215):
For any $a \in GR(\Re, s)$ (fixed by $\sigma^s$) and $\alpha \in GR(\Re, r)$,
$\mathrm{Tr}^r_s(a \alpha) = a \mathrm{Tr}^r_s(\alpha)$. -/
theorem genTrace_mul_left (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) {a : GaloisRingExt f} (ha : a ∈ galoisRingIntermediateSubring hk hf_monic hr s)
    (α : GaloisRingExt f) :
    genTrace hk hf_monic hr s (a * α) = a * genTrace hk hf_monic hr s α := by
  have hfix : ∀ i : ℕ, galoisFrobenius hk hf_monic hr (s * i) a = a := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [mul_add, mul_one, galoisFrobenius_add_exp, ha, ih]
  simp only [genTrace, galoisFrobenius_mul, hfix, Finset.mul_sum]

/-- **Trace Property 2 (Additivity on Base Trace)** (Ma–Sun, Section 2, lines 213–215):
$\mathrm{Tr}^r_1(\alpha + \beta) = \mathrm{Tr}^r_1(\alpha) + \mathrm{Tr}^r_1(\beta)$. -/
theorem traceToBase_add (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (α β : GaloisRingExt f) :
    traceToBase hk hf_monic hr (α + β) =
      traceToBase hk hf_monic hr α + traceToBase hk hf_monic hr β := by
  apply polyResidueCoords_injective hk
  ext j
  rw [polyResidueCoords_traceToBase, polyResidueCoords_add, Pi.add_apply,
    polyResidueCoords_traceToBase, polyResidueCoords_traceToBase, galoisRingCoords_add,
    Pi.add_apply, map_add]

@[simp]
theorem traceToBase_zero (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    traceToBase hk hf_monic hr 0 = 0 := by
  apply polyResidueCoords_injective hk
  ext j
  rw [polyResidueCoords_traceToBase, galoisRingCoords_zero, polyResidueCoords_zero,
    Pi.zero_apply, Pi.zero_apply, map_zero]

/-- **Trace Property 2 ($\Re$-Linearity of Base Trace)** (Ma–Sun, Section 2, lines 213–215):
For any $a \in \Re$ and $\alpha \in GR(\Re, r)$,
$\mathrm{Tr}^r_1(a \alpha) = a \mathrm{Tr}^r_1(\alpha)$. -/
theorem traceToBase_algebraMap_mul (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (a : PolyResidueRing p ω k) (α : GaloisRingExt f) :
    traceToBase hk hf_monic hr
        (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) a * α) =
      a * traceToBase hk hf_monic hr α := by
  apply algebraMap_galoisRingExt_injective hk hf_monic hr
  rw [map_mul, algebraMap_traceToBase_eq_genTrace_one, algebraMap_traceToBase_eq_genTrace_one]
  exact genTrace_mul_left hk hf_monic hr 1 (galoisFrobenius_algebraMap hk hf_monic hr 1 a) α

/-- **Trace Property 2 ($F$-Linearity)** (Ma–Sun, Section 2, lines 213–215):
For any scalar $c \in F$, $\mathrm{Tr}^r_1(\tau_E(c) \alpha) = \tau(c) \mathrm{Tr}^r_1(\alpha)$. -/
theorem traceToBase_extCoeffFieldEmbedding_algebraMap_mul (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (c : ResidueField p ω) (α : GaloisRingExt f) :
    traceToBase hk hf_monic hr
        (extCoeffFieldEmbedding hk hf_monic hr
          (algebraMap (ResidueField p ω) (ExtResidueField hk f) c) * α) =
      coeffFieldEmbedding hk c * traceToBase hk hf_monic hr α := by
  rw [extCoeffFieldEmbedding_algebraMap hk hf_monic hr, traceToBase_algebraMap_mul]

/-- **Trace Property 2 (Base Coefficient-Field Linearity)** (Ma–Sun, Section 2, lines 213–215):
For any $c \in F$, $\mathrm{Tr}^r_1(\tau(c) \alpha) = \tau(c) \mathrm{Tr}^r_1(\alpha)$. -/
theorem traceToBase_coeffFieldEmbedding_mul (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (c : ResidueField p ω) (α : GaloisRingExt f) :
    traceToBase hk hf_monic hr
        (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) (coeffFieldEmbedding hk c) * α) =
      coeffFieldEmbedding hk c * traceToBase hk hf_monic hr α :=
  traceToBase_algebraMap_mul hk hf_monic hr (coeffFieldEmbedding hk c) α

/-- Coordinatewise relative trace $\mathrm{Tr}_{GF(p^{mr})/GF(p^{ms})}(x) =
\sum_{i=0}^{r/s - 1} x^{q^{si}}$ on $GF(p^{mr})$. -/
private noncomputable def extResidueGenTrace (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    [Fact (IsBasicIrreducible hk f)] (s : ℕ) (x : ExtResidueField hk f) : ExtResidueField hk f :=
  ∑ i ∈ Finset.range (f.natDegree / s), x ^ ((p ^ ω.natDegree) ^ (s * i))

private lemma galoisRingCoords_genTrace (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (s : ℕ) (α : GaloisRingExt f) (j : Fin k) :
    galoisRingCoords hk hf_monic hr (genTrace hk hf_monic hr s α) j =
      extResidueGenTrace hk (f := f) s (galoisRingCoords hk hf_monic hr α j) := by
  have hsum : ∀ (S : Finset ℕ) (g : ℕ → GaloisRingExt f),
      galoisRingCoords hk hf_monic hr (∑ i ∈ S, g i) j =
        ∑ i ∈ S, galoisRingCoords hk hf_monic hr (g i) j := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, galoisRingCoords_add, Pi.add_apply, ih]
  rw [genTrace, hsum, extResidueGenTrace]
  refine Finset.sum_congr rfl fun i _ => galoisRingCoords_galoisFrobenius hk hf_monic hr (s * i) α j

private lemma extResidueGenTrace_surjective (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (hs_pos : 0 < s) :
    ∀ y ∈ extResidueFixedSubfield hk (f := f) s,
      ∃ x : ExtResidueField hk f, extResidueGenTrace hk (f := f) s x = y := by
  let E := ExtResidueField hk f
  let q := p ^ ω.natDegree
  let m := f.natDegree / s
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hr hs) hs_pos
  let P : E[X] := ∑ i ∈ Finset.range m, (Polynomial.X : E[X]) ^ (q ^ (s * i))
  have hP_eval : ∀ x : E, P.eval x = extResidueGenTrace hk (f := f) s x := fun x => by
    dsimp only [P, extResidueGenTrace]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [q, m]
  have hq_ge : 2 ≤ q := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hm' : 1 ≤ ω.natDegree := (Fact.out : Irreducible ω).natDegree_pos
    calc
      2 ≤ p ^ 1 := by rw [pow_one]; exact hp
      _ ≤ p ^ ω.natDegree := Nat.pow_le_pow_right (by omega) hm'
  have hdeg_strict : ∀ i ∈ Finset.range (m - 1), q ^ (s * i) < q ^ (s * (m - 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact Nat.pow_lt_pow_right (by omega) (Nat.mul_lt_mul_of_pos_left hi hs_pos)
  have hP_split : P = (∑ i ∈ Finset.range (m - 1), (Polynomial.X : E[X]) ^ (q ^ (s * i))) +
      (Polynomial.X : E[X]) ^ (q ^ (s * (m - 1))) := by
    dsimp only [P]
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, Finset.sum_range_succ]
  have hlow_deg : (∑ i ∈ Finset.range (m - 1),
      (Polynomial.X : E[X]) ^ (q ^ (s * i))).natDegree < q ^ (s * (m - 1)) := by
    have haux : ∀ n : ℕ, n ≤ m - 1 →
        (∑ i ∈ Finset.range n, (Polynomial.X : E[X]) ^ (q ^ (s * i))).natDegree <
          q ^ (s * (m - 1)) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, natDegree_zero]
        exact Nat.pow_pos (by omega)
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (ih (by omega)) ?_)
        rw [Polynomial.natDegree_X_pow]
        exact hdeg_strict n (Finset.mem_range.mpr (by omega))
    exact haux (m - 1) le_rfl
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun g : E[X] => g.coeff (q ^ (s * (m - 1)))) h0
    rw [hP_split, Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlow_deg, zero_add] at hcoeff
    exact one_ne_zero hcoeff
  have hP_deg : P.natDegree ≤ q ^ (s * (m - 1)) := by
    rw [hP_split]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le hlow_deg.le ?_)
    rw [Polynomial.natDegree_X_pow]
  have hP_deg_lt : P.natDegree < Fintype.card E := by
    rw [card_extResidueField hk hf_monic,
      show p ^ (ω.natDegree * f.natDegree) = q ^ f.natDegree from pow_mul p _ _]
    refine lt_of_le_of_lt hP_deg (Nat.pow_lt_pow_right (by omega) ?_)
    have hsm : s * m = f.natDegree := Nat.mul_div_cancel' hs
    have : s * (m - 1) < s * m := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm_pos zero_lt_one) hs_pos
    omega
  have hex_ne : ∃ x₀ : E, extResidueGenTrace hk (f := f) s x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset E).val ≤ P.roots := by
      rw [Multiset.le_iff_subset (Finset.univ : Finset E).nodup]
      intro x _
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
      exact hall x
    have hcard := Multiset.card_le_card hsub
    have hcard_le : Fintype.card E ≤ P.natDegree :=
      hcard.trans (Polynomial.card_roots' P)
    omega
  obtain ⟨x₀, hx₀⟩ := hex_ne
  have htr_mem : extResidueGenTrace hk (f := f) s x₀ ∈ extResidueFixedSubfield hk (f := f) s := by
    let α₀ : GaloisRingExt f := extCoeffFieldEmbedding hk hf_monic hr x₀
    have hmem := (mem_galoisRingIntermediateSubring_iff hk hf_monic hr s _).mp
      (genTrace_mem_intermediateSubring hk hf_monic hr hs α₀) ⟨0, hk⟩
    rw [galoisRingCoords_genTrace, galoisRingCoords_zero_eq_extResidueHom,
      extResidueHom_extCoeffFieldEmbedding] at hmem
    exact hmem
  intro y hy
  let c : E := y * (extResidueGenTrace hk (f := f) s x₀)⁻¹
  have hc : c ∈ extResidueFixedSubfield hk (f := f) s :=
    (extResidueFixedSubfield hk (f := f) s).mul_mem hy
      ((extResidueFixedSubfield hk (f := f) s).inv_mem htr_mem)
  have hc_pow : ∀ i : ℕ, c ^ (q ^ (s * i)) = c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [mul_add, mul_one, pow_add, pow_mul, ih]
      exact hc
  refine ⟨c * x₀, ?_⟩
  rw [extResidueGenTrace]
  have hterm : ∀ i : ℕ, (c * x₀) ^ (q ^ (s * i)) = c * x₀ ^ (q ^ (s * i)) := fun i => by
    rw [mul_pow, hc_pow i]
  simp_rw [show (p ^ ω.natDegree) = q from rfl, hterm, ← Finset.mul_sum]
  change c * extResidueGenTrace hk (f := f) s x₀ = y
  dsimp only [c]
  rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one]

/-- **Trace Property 3 (Generalized Equidistribution / Solution Count)**
(Ma–Sun, Section 2, lines 217–218):
For any $s \mid r$ ($s > 0$) and any fixed $b \in GR(\Re, s)$, the equation
$\mathrm{Tr}^r_s(\alpha) = b$ has exactly $p^{mk(r - s)}$ solutions in $GR(\Re, r)$. -/
theorem card_genTrace_fiber (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (hs_pos : 0 < s)
    {b : GaloisRingExt f} (hb : b ∈ galoisRingIntermediateSubring hk hf_monic hr s) :
    let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
    ((Finset.univ : Finset (GaloisRingExt f)).filter
      (fun α => genTrace hk hf_monic hr s α = b)).card =
      p ^ (ω.natDegree * k * (f.natDegree - s)) := by
  classical
  dsimp only
  let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
  let φ : GaloisRingExt f →+ galoisRingIntermediateSubring hk hf_monic hr s :=
    { toFun := fun α => ⟨genTrace hk hf_monic hr s α,
        genTrace_mem_intermediateSubring hk hf_monic hr hs α⟩
      map_zero' := Subtype.ext (genTrace_zero hk hf_monic hr s)
      map_add' := fun α β => Subtype.ext (genTrace_add hk hf_monic hr s α β) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have hyc := (mem_galoisRingIntermediateSubring_iff hk hf_monic hr s y).mp hy
    have hpre : ∀ j : Fin k, ∃ x : ExtResidueField hk f,
        extResidueGenTrace hk (f := f) s x = galoisRingCoords hk hf_monic hr y j :=
      fun j => extResidueGenTrace_surjective hk hf_monic hr hs hs_pos _ (hyc j)
    refine ⟨galoisRingFromCoords hk hf_monic hr (fun j => (hpre j).choose), Subtype.ext ?_⟩
    apply galoisRingCoords_injective hk hf_monic hr
    ext j
    change galoisRingCoords hk hf_monic hr
      (genTrace hk hf_monic hr s (galoisRingFromCoords hk hf_monic hr (fun j => (hpre j).choose)))
      j = galoisRingCoords hk hf_monic hr y j
    rw [galoisRingCoords_genTrace, galoisRingCoords_galoisRingFromCoords]
    exact (hpre j).choose_spec
  obtain ⟨α₀, hα₀⟩ := hsurj ⟨b, hb⟩
  have hα₀_eq : genTrace hk hf_monic hr s α₀ = b := congr_arg Subtype.val hα₀
  have hfib_ker : {α : GaloisRingExt f // genTrace hk hf_monic hr s α = b} ≃ φ.ker :=
    { toFun := fun α => ⟨α.1 - α₀, by
        rw [AddMonoidHom.mem_ker]
        exact Subtype.ext (by
          change genTrace hk hf_monic hr s (α.1 - α₀) = 0
          rw [sub_eq_add_neg, genTrace_add, show genTrace hk hf_monic hr s (-α₀) =
            -genTrace hk hf_monic hr s α₀ from eq_neg_of_add_eq_zero_left
              (by rw [← genTrace_add, neg_add_cancel, genTrace_zero]), α.2, hα₀_eq,
            add_neg_cancel])⟩
      invFun := fun u => ⟨u.1 + α₀, by
        have hu : genTrace hk hf_monic hr s u.1 = 0 :=
          congr_arg Subtype.val (AddMonoidHom.mem_ker.mp u.2)
        rw [genTrace_add, hu, zero_add, hα₀_eq]⟩
      left_inv := fun α => Subtype.ext (sub_add_cancel α.1 α₀)
      right_inv := fun u => Subtype.ext (add_sub_cancel_right u.1 α₀) }
  have hprod_card :
      Nat.card φ.ker * Nat.card (galoisRingIntermediateSubring hk hf_monic hr s) =
        Nat.card (GaloisRingExt f) := by
    have hquot := AddSubgroup.card_mul_index φ.ker
    have hidx : φ.ker.index = Nat.card (galoisRingIntermediateSubring hk hf_monic hr s) := by
      have heq := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
      rw [AddSubgroup.index, Nat.card_congr heq.toEquiv]
    rwa [hidx] at hquot
  have hs_le : s ≤ f.natDegree := Nat.le_of_dvd hr hs
  have hcard_ker : Nat.card φ.ker = p ^ (ω.natDegree * k * (f.natDegree - s)) := by
    rw [card_galoisRingIntermediateSubring hk hf_monic hr hs hs_pos,
      Nat.card_eq_fintype_card (α := GaloisRingExt f), card_galoisRingExt hf_monic] at hprod_card
    have hexp : ω.natDegree * k * f.natDegree =
        ω.natDegree * k * (f.natDegree - s) + ω.natDegree * k * s := by
      rw [← mul_add, Nat.sub_add_cancel hs_le]
    rw [hexp, pow_add] at hprod_card
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Fact.out : p.Prime).pos) hprod_card
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr hfib_ker, hcard_ker]

/-- **Trace Property 3 (Base Equidistribution / Solution Count)**
(Ma–Sun, Section 2, lines 217–218):
For any fixed $b \in \Re$, the equation $\mathrm{Tr}^r_1(\alpha) = b$ has
$p^{mk(r-1)}$ solutions in $GR(\Re, r)$. -/
theorem card_traceToBase_fiber (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (b : PolyResidueRing p ω k) :
    let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
    ((Finset.univ : Finset (GaloisRingExt f)).filter
      (fun α => traceToBase hk hf_monic hr α = b)).card =
      p ^ (ω.natDegree * k * (f.natDegree - 1)) := by
  let _ : Fintype (GaloisRingExt f) := fintypeGaloisRingExt hf_monic
  have hiff : ∀ α : GaloisRingExt f,
      traceToBase hk hf_monic hr α = b ↔
        genTrace hk hf_monic hr 1 α = algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) b := by
    intro α
    rw [← algebraMap_traceToBase_eq_genTrace_one]
    exact (algebraMap_galoisRingExt_injective hk hf_monic hr).eq_iff.symm
  simp_rw [hiff]
  exact card_genTrace_fiber hk hf_monic hr (one_dvd f.natDegree) one_pos
    (galoisFrobenius_algebraMap hk hf_monic hr 1 b)

/-- **Trace Property 4 (Transitivity)** (Ma–Sun, Section 2, line 219):
When $s \mid r$ and $s > 0$,
$\mathrm{Tr}^r_1(\alpha) = \sum_{j=0}^{s-1} \sigma^j(\mathrm{Tr}^r_s(\alpha))$. -/
theorem genTrace_one_eq_sum_genTrace (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {s : ℕ} (hs : s ∣ f.natDegree) (hs_pos : 0 < s) (α : GaloisRingExt f) :
    genTrace hk hf_monic hr 1 α =
      ∑ j ∈ Finset.range s, galoisFrobenius hk hf_monic hr j (genTrace hk hf_monic hr s α) := by
  simp only [genTrace, Nat.div_one, one_mul, galoisFrobenius_sum, ← galoisFrobenius_add_exp]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let m := f.natDegree / s
  have hsm : m * s = f.natDegree := Nat.div_mul_cancel hs
  refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ => s * p.1 + p.2) ?_ ?_ ?_ ?_
    (g := fun t => galoisFrobenius hk hf_monic hr t α)).symm
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range, ← hsm]
    have h1 : s * p.1 + p.2 < s * p.1 + s := Nat.add_lt_add_left hp.2 _
    have h2 : s * p.1 + s = s * (p.1 + 1) := by ring
    have h3 : s * (p.1 + 1) ≤ s * m := Nat.mul_le_mul_left s hp.1
    linarith
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have hdiv₁ : (s * p₁.1 + p₁.2) / s = p₁.1 := by
      rw [Nat.mul_add_div hs_pos, Nat.div_eq_zero_iff.mpr (Or.inr hp₁.2), add_zero]
    have hdiv₂ : (s * p₂.1 + p₂.2) / s = p₂.1 := by
      rw [Nat.mul_add_div hs_pos, Nat.div_eq_zero_iff.mpr (Or.inr hp₂.2), add_zero]
    have hf1 : p₁.1 = p₂.1 := hdiv₁.symm.trans ((congr_arg (· / s) heq).trans hdiv₂)
    exact Prod.ext hf1 (Nat.add_left_cancel (hf1 ▸ heq))
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨(t / s, t % s), ?_, Nat.div_add_mod t s⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt t hs_pos⟩
    exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (hsm.symm ▸ ht)
  · intro p _
    rw [add_comm]

end Papers.arxiv_1010_5291
