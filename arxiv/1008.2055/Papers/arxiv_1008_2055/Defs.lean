module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, and Farshid Saeedi, "Elements with
r-th roots in finite groups", arXiv:1008.2055, https://arxiv.org/abs/1008.2055. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 at
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.GroupTheory.Order.CentralRootCount
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Divisible

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Exponent
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.ExponentPrime

/-!
# Root Probabilities, Abelian Subgroups, Divisibility, and $p$-Socles (`arXiv:1008.2055`)

This module introduces the core definitions and structural API for E. Khamseh, M. R. R. Moghaddam,
F. G. Russo, and F. Saeedi, *Elements with $r$--th roots in finite groups* (`arXiv:1008.2055`):

1. **Root probability (`rootProb`)**:
   - $\mathrm{Prob}_r(G) = \frac{|G^r|}{|G|}$ for a group $G$ and exponent $r : \mathbb{N}$, where
     $G^r = \mathrm{Monoid.powImage}\;r\;G = \{g^r \mid g \in G\}$.
   - Basic bounds ($0 < |G|^{-1} \le \mathrm{Prob}_r(G) \le 1$), edge values ($r = 0, 1$),
     `MulEquiv` invariance, and universe transport (`ULift` / `Type 0` equivalence).
   - Sets of realized probabilities `rootProbSet r` (arbitrary finite groups) and
     `abelianRootProbSet r` (nontrivial finite abelian groups).
2. **Abelian subgroups, divisibility, and $p$-socles**:
   - Power subgroup $A^r$ (`powSubgroup r A`), $r$-torsion kernel $A[r]$ (`powKer r A`), and First
     Isomorphism equivalence $A^r \simeq_* A / A[r]$ (`powSubgroupEquivQuotientPowKer r A`).
   - $r$-divisibility (`IsRDivisible r A`) and divisibility (`IsDivisible A`), equivalences with
     `RootableBy A ℕ` and `DivisibleBy (Additive A) ℕ`, and the prime-factorization criterion
     `isDivisible_iff_forall_prime`.
   - Vector-space structure over $\mathbb{F}_p = \mathrm{ZMod}\;p$ on the additive $p$-socle
     `Additive (powKer p A)` and elementary abelian $p$-group isomorphism
     $A[p] \simeq_* (\mathrm{ZMod}\;p)^k$ when $A$ is finite.

## Main declarations

All declarations live in `namespace Papers.arxiv_1008_2055`:

* `rootProb`, `rootProb_def`, `rootProb_eq_zero_of_infinite`, `rootProb_pos`, `rootProb_le_one`,
  `inv_natCard_le_rootProb`, `rootProb_zero`, `rootProb_one`, `rootProb_eq_of_mulEquiv`,
  `rootProb_ulift`.
* `rootProbSet`, `mem_rootProbSet_iff`, `rootProb_mem_rootProbSet`, `abelianRootProbSet`,
  `mem_abelianRootProbSet_iff`, `abelianRootProbSet_subset_rootProbSet`.
* `powSubgroup`, `powKer`, `powKer_eq_top_iff_exponent_dvd`, `powSubgroupEquivQuotientPowKer`,
  `IsRDivisible`, `isRDivisible_iff_of_mulEquiv`, `IsDivisible`,
  `isDivisible_iff_rootableByNat`, `isDivisible_iff_divisibleByNat_additive`,
  `isDivisible_iff_forall_prime`, `zmodModuleAdditivePowKer`, `exists_mulEquiv_powKer_zmod_pow`.

## Source correspondence

* `main.tex` (`arXiv:1008.2055v1`):
  * §1 Introduction (equation for $\mathrm{Prob}_r(G)$): `rootProb`.
  * §2 paragraph on abelian groups ($A^r$, $r$-divisible, divisible $\iff$ $p$-divisible for all
    primes $p$, $A[r]$, exponent $r$, $p$-socle vector space / $C_p^k$, $A^r \simeq A/A[r]$):
    `powSubgroup`, `IsRDivisible`, `IsDivisible`, `isDivisible_iff_forall_prime`, `powKer`,
    `powKer_eq_top_iff_exponent_dvd`, `zmodModuleAdditivePowKer`,
    `exists_mulEquiv_powKer_zmod_pow`, `powSubgroupEquivQuotientPowKer`.
  * Remark 2.1 (sets $X$ and $T$): `abelianRootProbSet`, `rootProbSet`.
  * Remark 2.5 (universal bounds $0 < |G|^{-1} \le \mathrm{Prob}_r(G) \le 1$):
    `rootProb_pos`, `inv_natCard_le_rootProb`, `rootProb_le_one`.

## Formalization notes

No adjustments are needed in the core definitions; see
`Papers/arxiv_1008_2055/README.md#formalization-notes` for notes on Remark 2.1(ii),
Proposition 2.2(ii), Proposition 2.7, Theorem 3.1 / Corollary 3.2, Corollary 3.4, and
Theorem 3.5.
-/

public section

namespace Papers.arxiv_1008_2055

open scoped IsMulCommutative

/-! ### 1. Root Probability in Groups -/

/-- The probability $\mathrm{Prob}_r(G) = |G^r| / |G|$ that a uniformly random element of a finite
group $G$ admits at least one $r$-th root in $G$. On infinite groups, `Nat.card` vanishes and
this defaults to `0`. -/
@[expose] noncomputable def rootProb (r : ℕ) (G : Type*) [Group G] : ℝ :=
  (Nat.card (Monoid.powImage r G) : ℝ) / (Nat.card G : ℝ)

/-- Definitional expansion of `Papers.arxiv_1008_2055.rootProb`. -/
theorem rootProb_def (r : ℕ) (G : Type*) [Group G] :
    rootProb r G = (Nat.card (Monoid.powImage r G) : ℝ) / (Nat.card G : ℝ) :=
  rfl

/-- For an infinite group $G$, `rootProb r G = 0` by `Nat.card` totalization. -/
@[simp]
theorem rootProb_eq_zero_of_infinite (r : ℕ) (G : Type*) [Group G] [Infinite G] :
    rootProb r G = 0 := by
  simp [rootProb, Nat.card_eq_zero_of_infinite]

/-- For a finite group $G$, $|G|^{-1} \le \mathrm{Prob}_r(G)$. -/
theorem inv_natCard_le_rootProb (r : ℕ) (G : Type*) [Group G] [Finite G] :
    (Nat.card G : ℝ)⁻¹ ≤ rootProb r G := by
  rw [rootProb, inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : 1 ≤ Nat.card (Monoid.powImage r G) :=
    Nat.card_pos_iff.mpr ⟨⟨1, Monoid.one_mem_powImage r G⟩, inferInstance⟩
  exact_mod_cast h1

/-- For any finite group $G$ and any $r : \mathbb{N}$, $0 < \mathrm{Prob}_r(G)$. -/
theorem rootProb_pos (r : ℕ) (G : Type*) [Group G] [Finite G] : 0 < rootProb r G :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) (inv_natCard_le_rootProb r G)

/-- For any group $G$ and any $r : \mathbb{N}$, $\mathrm{Prob}_r(G) \le 1$. -/
theorem rootProb_le_one (r : ℕ) (G : Type*) [Group G] : rootProb r G ≤ 1 := by
  by_cases hfin : Finite G
  · rw [rootProb]
    refine (div_le_one (Nat.cast_pos.mpr Nat.card_pos)).mpr ?_
    have hle : Nat.card (Monoid.powImage r G) ≤ Nat.card G := by
      simpa [Nat.card_coe_set_eq] using
        (Set.ncard_le_ncard (Set.subset_univ (Monoid.powImage r G)))
    exact_mod_cast hle
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    simp

/-- At exponent $r = 0$, $\mathrm{Prob}_0(G) = |G|^{-1}$. -/
@[simp]
theorem rootProb_zero (G : Type*) [Group G] : rootProb 0 G = (Nat.card G : ℝ)⁻¹ := by
  have hcard : Nat.card (Monoid.powImage 0 G) = 1 := by
    rw [Monoid.powImage_zero, Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [rootProb, hcard, Nat.cast_one, one_div]

/-- At exponent $r = 1$, every element of a finite group has a $1$-st root, so
$\mathrm{Prob}_1(G) = 1$. -/
@[simp]
theorem rootProb_one (G : Type*) [Group G] [Finite G] : rootProb 1 G = 1 := by
  have hcard : Nat.card (Monoid.powImage 1 G) = Nat.card G := by
    rw [Monoid.powImage_one, Nat.card_coe_set_eq, Set.ncard_univ]
  rw [rootProb, hcard, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

/-- Any group $G$ of order $1$ satisfies $\mathrm{Prob}_r(G) = 1$. -/
theorem rootProb_of_subsingleton (r : ℕ) (G : Type*) [Group G] [Subsingleton G] :
    rootProb r G = 1 := by
  have hG : Nat.card G = 1 := Nat.card_unique
  have _ : Nonempty (Monoid.powImage r G) := ⟨⟨1, Monoid.one_mem_powImage r G⟩⟩
  have h1 : Nat.card (Monoid.powImage r G) = 1 := Nat.card_unique
  rw [rootProb, h1, hG, Nat.cast_one, div_one]

/-- Multiplicative isomorphisms preserve root probability. -/
theorem rootProb_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (r : ℕ) :
    rootProb r G = rootProb r H := by
  rw [rootProb, rootProb, e.natCard_powImage_eq r, Nat.card_congr e.toEquiv]

universe u v

private structure FinModel (n : ℕ) : Type where
  val : Fin n

private instance (n : ℕ) : Finite (FinModel n) :=
  Finite.of_injective FinModel.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg FinModel.mk h

/-- Universe lifting preserves `rootProb`. -/
@[simp]
theorem rootProb_ulift (r : ℕ) (G : Type u) [Group G] :
    rootProb r (ULift.{v} G) = rootProb r G :=
  rootProb_eq_of_mulEquiv MulEquiv.ulift r

/-- Any finite group `G : Type u` is multiplicatively isomorphic to a group in `Type 0`. -/
theorem exists_mulEquiv_type_zero_of_finite (G : Type u) [Group G] [Finite G] :
    ∃ (G₀ : Type) (_ : Group G₀) (_ : Finite G₀), Nonempty (G ≃* G₀) := by
  classical
  let e₀ := Finite.equivFin G
  let e : G ≃ FinModel (Nat.card G) :=
    { toFun := fun g ↦ ⟨e₀ g⟩
      invFun := fun x ↦ e₀.symm x.val
      left_inv := fun g ↦ e₀.left_inv g
      right_inv := fun x ↦ by cases x; simp }
  let hGrp : Group (FinModel (Nat.card G)) := Equiv.group e.symm
  let mulE : G ≃* FinModel (Nat.card G) :=
    { toEquiv := e
      map_mul' := fun x y ↦ by
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact ⟨FinModel (Nat.card G), hGrp, inferInstance, ⟨mulE⟩⟩

/-- Every abelian finite group `G : Type u` is multiplicatively isomorphic to an abelian group in
`Type 0`. -/
theorem exists_commGroup_type_zero_of_finite (G : Type u) [CommGroup G] [Finite G] :
    ∃ (G₀ : Type) (_ : CommGroup G₀) (_ : Finite G₀), Nonempty (G ≃* G₀) := by
  classical
  let e₀ := Finite.equivFin G
  let e : G ≃ FinModel (Nat.card G) :=
    { toFun := fun g ↦ ⟨e₀ g⟩
      invFun := fun x ↦ e₀.symm x.val
      left_inv := fun g ↦ e₀.left_inv g
      right_inv := fun x ↦ by cases x; simp }
  let hGrp : CommGroup (FinModel (Nat.card G)) := Equiv.commGroup e.symm
  let mulE : G ≃* FinModel (Nat.card G) :=
    { toEquiv := e
      map_mul' := fun x y ↦ by
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact ⟨FinModel (Nat.card G), hGrp, inferInstance, ⟨mulE⟩⟩

/-- The set $T = \{\mathrm{Prob}_r(G) \mid G \text{ is a finite group}\}$ of realized $r$-th root
probabilities over all finite groups. -/
@[expose] def rootProbSet (r : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G), rootProb r G = x}

/-- Membership characterization for `rootProbSet`. -/
theorem mem_rootProbSet_iff {r : ℕ} {x : ℝ} :
    x ∈ rootProbSet r ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G), rootProb r G = x :=
  Iff.rfl

/-- Any finite group $G$ in any universe `Type u` realizes a value in `rootProbSet r`. -/
theorem rootProb_mem_rootProbSet (r : ℕ) (G : Type u) [Group G] [Finite G] :
    rootProb r G ∈ rootProbSet r := by
  obtain ⟨G₀, hGrp, hFin, ⟨e⟩⟩ := exists_mulEquiv_type_zero_of_finite G
  exact ⟨G₀, hGrp, hFin, (rootProb_eq_of_mulEquiv e r).symm⟩

/-- Every value in `rootProbSet r` lies in `(0, 1]`, and hence in `[0, 1]`. -/
theorem rootProbSet_subset_Ioc {r : ℕ} : rootProbSet r ⊆ Set.Ioc 0 1 := by
  rintro x ⟨G, _, _, rfl⟩
  exact ⟨rootProb_pos r G, rootProb_le_one r G⟩

/-- The set $X = \{\mathrm{Prob}_r(G) \mid G \text{ is a nontrivial finite abelian group}\}$ of
realized $r$-th root probabilities over nontrivial finite abelian groups. -/
@[expose] def abelianRootProbSet (r : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (_ : Nontrivial G), rootProb r G = x}

/-- Membership characterization for `abelianRootProbSet`. -/
theorem mem_abelianRootProbSet_iff {r : ℕ} {x : ℝ} :
    x ∈ abelianRootProbSet r ↔
      ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (_ : Nontrivial G), rootProb r G = x :=
  Iff.rfl

/-- Any nontrivial finite abelian group $G$ in any universe `Type u` realizes a value in
`abelianRootProbSet r`. -/
theorem rootProb_mem_abelianRootProbSet (r : ℕ) (G : Type u) [CommGroup G] [Finite G]
    [Nontrivial G] :
    rootProb r G ∈ abelianRootProbSet r := by
  obtain ⟨G₀, hGrp, hFin, ⟨e⟩⟩ := exists_commGroup_type_zero_of_finite G
  have hnt : Nontrivial G₀ := e.injective.nontrivial
  exact ⟨G₀, hGrp, hFin, hnt, (rootProb_eq_of_mulEquiv e r).symm⟩

/-- `abelianRootProbSet r` is contained in `rootProbSet r`. -/
theorem abelianRootProbSet_subset_rootProbSet (r : ℕ) : abelianRootProbSet r ⊆ rootProbSet r := by
  rintro x ⟨G, hComm, hFin, _, rfl⟩
  exact ⟨G, hComm.toGroup, hFin, rfl⟩

/-! ### 2. Abelian Power/Torsion Subgroups, Divisibility, and $p$-Socles -/

/-- The $r$-th power subgroup $A^r = \{a^r \mid a \in A\}$ of an abelian group $A$. -/
@[expose] def powSubgroup (r : ℕ) (A : Type*) [CommGroup A] : Subgroup A :=
  (powMonoidHom (α := A) r).range

/-- Definitional expansion of `powSubgroup`. -/
theorem powSubgroup_def (r : ℕ) (A : Type*) [CommGroup A] :
    powSubgroup r A = (powMonoidHom (α := A) r).range :=
  rfl

/-- The underlying set of `powSubgroup r A` equals `Monoid.powImage r A`. -/
@[simp, grind =]
theorem coe_powSubgroup (r : ℕ) (A : Type*) [CommGroup A] :
    (powSubgroup r A : Set A) = Monoid.powImage r A :=
  (CommGroup.powImage_eq_range_powMonoidHom r A).symm

/-- Membership in `powSubgroup r A` is existence of an $r$-th root in $A$. -/
@[simp, grind =]
theorem mem_powSubgroup_iff {r : ℕ} {A : Type*} [CommGroup A] {a : A} :
    a ∈ powSubgroup r A ↔ ∃ x : A, x ^ r = a := by
  simp [powSubgroup]

/-- The $r$-torsion kernel subgroup $A[r] = \{a \in A \mid a^r = 1\}$ of an abelian group $A$. -/
@[expose] def powKer (r : ℕ) (A : Type*) [CommGroup A] : Subgroup A :=
  (powMonoidHom (α := A) r).ker

/-- Definitional expansion of `powKer`. -/
theorem powKer_def (r : ℕ) (A : Type*) [CommGroup A] :
    powKer r A = (powMonoidHom (α := A) r).ker :=
  rfl

/-- The underlying set of `powKer r A` equals `Monoid.powSolSet r A`. -/
@[simp, grind =]
theorem coe_powKer (r : ℕ) (A : Type*) [CommGroup A] :
    (powKer r A : Set A) = Monoid.powSolSet r A := by
  ext a; simp [powKer]

/-- Membership in `powKer r A` is $a^r = 1$. -/
@[simp, grind =]
theorem mem_powKer_iff {r : ℕ} {A : Type*} [CommGroup A] {a : A} :
    a ∈ powKer r A ↔ a ^ r = 1 := by
  simp [powKer]

/-- An abelian group $A$ satisfies $A[r] = A$ if and only if `Monoid.exponent A ∣ r`. -/
theorem powKer_eq_top_iff_exponent_dvd (r : ℕ) (A : Type*) [CommGroup A] :
    powKer r A = ⊤ ↔ Monoid.exponent A ∣ r := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, Subgroup.eq_top_iff']
  simp [mem_powKer_iff]

/-- The First Isomorphism Theorem identification $A^r \simeq_* A / A[r]$ for an abelian group $A$
and any $r : \mathbb{N}$. -/
noncomputable def powSubgroupEquivQuotientPowKer (r : ℕ) (A : Type*) [CommGroup A] :
    powSubgroup r A ≃* (A ⧸ powKer r A) :=
  (QuotientGroup.quotientKerEquivRange (powMonoidHom (α := A) r)).symm

/-- For every abelian group $A$ and $r : \mathbb{N}$, $|A^r| \cdot |A[r]| = |A|$
(with `Nat.card`). -/
theorem natCard_powSubgroup_mul_powKer (r : ℕ) (A : Type*) [CommGroup A] :
    Nat.card (powSubgroup r A) * Nat.card (powKer r A) = Nat.card A := by
  rw [Nat.card_congr (powSubgroupEquivQuotientPowKer r A).toEquiv]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (powKer r A)).symm

/-- An abelian group $A$ is **$r$-divisible** if every element of $A$ has an $r$-th root in $A$,
i.e., $A^r = A$. -/
@[expose] def IsRDivisible (r : ℕ) (A : Type*) [CommGroup A] : Prop :=
  powSubgroup r A = ⊤

/-- Definitional expansion of `IsRDivisible`. -/
theorem isRDivisible_def (r : ℕ) (A : Type*) [CommGroup A] :
    IsRDivisible r A ↔ powSubgroup r A = ⊤ :=
  Iff.rfl

/-- $A$ is $r$-divisible iff `Monoid.powImage r A = Set.univ`, equivalently iff $a \mapsto a^r$ is
surjective. -/
@[simp, grind =]
theorem isRDivisible_iff {r : ℕ} {A : Type*} [CommGroup A] :
    IsRDivisible r A ↔ ∀ a : A, ∃ x : A, x ^ r = a := by
  simp [IsRDivisible, Subgroup.eq_top_iff']

/-- $A$ is $r$-divisible iff `Monoid.powImage r A = Set.univ`. -/
theorem isRDivisible_iff_powImage_eq_univ {r : ℕ} {A : Type*} [CommGroup A] :
    IsRDivisible r A ↔ Monoid.powImage r A = Set.univ := by
  simp [isRDivisible_iff, Set.eq_univ_iff_forall]

/-- Multiplicative isomorphisms preserve $r$-divisibility. -/
theorem isRDivisible_iff_of_mulEquiv {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (r : ℕ) : IsRDivisible r A ↔ IsRDivisible r B := by
  simp only [isRDivisible_iff]
  exact ⟨fun h b ↦ let ⟨a, ha⟩ := h (e.symm b); ⟨e a, by rw [← map_pow, ha, e.apply_symm_apply]⟩,
    fun h a ↦ let ⟨b, hb⟩ := h (e a); ⟨e.symm b, by rw [← map_pow, hb, e.symm_apply_apply]⟩⟩

/-- An abelian group $A$ is **divisible** if it is $r$-divisible for every integer $r \ge 2$. -/
@[expose] def IsDivisible (A : Type*) [CommGroup A] : Prop :=
  ∀ r : ℕ, 2 ≤ r → IsRDivisible r A

/-- Definitional expansion of `IsDivisible`. -/
theorem isDivisible_def (A : Type*) [CommGroup A] :
    IsDivisible A ↔ ∀ r : ℕ, 2 ≤ r → IsRDivisible r A :=
  Iff.rfl

/-- An abelian group $A$ is divisible if and only if every element has an $r$-th root for all
$r \ge 1$. -/
theorem isDivisible_iff {A : Type*} [CommGroup A] :
    IsDivisible A ↔ ∀ (r : ℕ), 1 ≤ r → ∀ a : A, ∃ x : A, x ^ r = a := by
  refine ⟨fun h r hr a ↦ ?_, fun h r hr ↦ isRDivisible_iff.mpr (h r (by omega))⟩
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact ⟨a, pow_one a⟩
  · exact isRDivisible_iff.mp (h r hr2) a

/-- An abelian group $A$ is divisible if and only if it admits a Mathlib `RootableBy A ℕ`
instance. -/
theorem isDivisible_iff_rootableByNat (A : Type*) [CommGroup A] :
    IsDivisible A ↔ Nonempty (RootableBy A ℕ) := by
  rw [isDivisible_iff]
  refine ⟨fun h ↦ ⟨rootableByOfPowLeftSurj A ℕ fun hn a ↦ h _ (Nat.pos_of_ne_zero hn) a⟩,
    fun ⟨_⟩ r hr a ↦ RootableBy.surjective_pow A ℕ (by omega) a⟩

/-- A multiplicative abelian group $A$ is divisible if and only if `Additive A` admits a Mathlib
`DivisibleBy (Additive A) ℕ` instance. -/
theorem isDivisible_iff_divisibleByNat_additive (A : Type*) [CommGroup A] :
    IsDivisible A ↔ Nonempty (DivisibleBy (Additive A) ℕ) := by
  rw [isDivisible_iff]
  refine ⟨fun h ↦ ⟨divisibleByOfSMulRightSurj (Additive A) ℕ fun hn x ↦
      h _ (Nat.pos_of_ne_zero hn) x⟩,
    fun ⟨_⟩ r hr a ↦ DivisibleBy.surjective_smul (Additive A) ℕ (by omega) a⟩

private theorem isRDivisible_mul {m n : ℕ} {A : Type*} [CommGroup A]
    (hm : IsRDivisible m A) (hn : IsRDivisible n A) : IsRDivisible (m * n) A := by
  rw [isRDivisible_iff] at hm hn ⊢
  intro a
  obtain ⟨y, hy⟩ := hn a
  obtain ⟨x, hx⟩ := hm y
  exact ⟨x, by rw [pow_mul, hx, hy]⟩

private theorem isRDivisible_one (A : Type*) [CommGroup A] : IsRDivisible 1 A :=
  isRDivisible_iff.mpr fun a ↦ ⟨a, pow_one a⟩

/-- **Prime characterization of divisibility**: an abelian group $A$ is divisible if and only if
it is $p$-divisible for all primes $p$. -/
theorem isDivisible_iff_forall_prime (A : Type*) [CommGroup A] :
    IsDivisible A ↔ ∀ p : ℕ, p.Prime → IsRDivisible p A := by
  refine ⟨fun h p hp ↦ h p hp.two_le, fun hp_all r hr ↦ ?_⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | hr2
    · exact isRDivisible_one A
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ r := Nat.minFac_dvd r
      obtain ⟨k, hk⟩ := hdvd
      rcases eq_or_lt_of_le (show 1 ≤ k from Nat.pos_of_ne_zero fun h ↦ by
        simp [h] at hk; omega) with hk1 | hk2
      · rw [hk, ← hk1, mul_one]
        exact hp_all p hp
      · have hlt : k < r := by
          rw [hk]
          exact lt_mul_of_one_lt_left (by omega) hp.one_lt
        rw [hk]
        exact isRDivisible_mul (hp_all p hp) (ih k hlt hk2)

/-- For any exponent $p$ and any abelian group $A$, `Additive (powKer p A)` carries a canonical
$\mathrm{ZMod}\;p$-module structure. -/
@[instance_reducible]
def zmodModuleAdditivePowKer (p : ℕ) (A : Type*) [CommGroup A] :
    Module (ZMod p) (Additive (powKer p A)) :=
  AddCommGroup.zmodModule fun x ↦ by
    have hx := mem_powKer_iff.mp (Additive.toMul x).2
    exact Additive.toMul.injective (by simpa using Subtype.ext hx)

/-- For a prime $p$ and a finite abelian group $A$, the $p$-socle $A[p]$ is isomorphic to
$(\mathrm{ZMod}\;p)^k$ where $k$ is its $\mathbb{F}_p$-dimension; moreover $1 \le k$ iff
`Nontrivial (powKer p A)`. -/
theorem exists_mulEquiv_powKer_zmod_pow {p : ℕ} (hp : p.Prime) (A : Type*) [CommGroup A]
    [Finite A] :
    ∃ k : ℕ, Nonempty (powKer p A ≃* Multiplicative (Fin k → ZMod p)) ∧
      (Nontrivial (powKer p A) ↔ 1 ≤ k) := by
  have : Fact p.Prime := ⟨hp⟩
  have _ : Module (ZMod p) (Additive (powKer p A)) := zmodModuleAdditivePowKer p A
  let k := Module.finrank (ZMod p) (Additive (powKer p A))
  have hpow : Nat.card (powKer p A) = p ^ k := by
    rw [← Nat.card_congr Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  have hexp : Monoid.exponent (powKer p A) ∣ p :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦
      Subtype.ext (mem_powKer_iff.mp x.2)
  have heq := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp hexp hpow
  refine ⟨k, heq, ?_⟩
  constructor
  · intro _
    have hgt : 1 < Nat.card (powKer p A) := Finite.one_lt_card
    rw [hpow] at hgt
    by_contra hk0
    have hk' : k = 0 := by omega
    simp [hk'] at hgt
  · intro hk
    rw [← Finite.one_lt_card_iff_nontrivial, hpow]
    exact one_lt_pow₀ hp.one_lt (by omega)

end Papers.arxiv_1008_2055
