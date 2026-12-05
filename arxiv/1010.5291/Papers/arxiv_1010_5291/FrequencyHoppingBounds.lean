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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-!
# Section 1: Frequency-Hopping Sequences and Hamming Correlation Bounds

This module formalizes Section 1 (Introduction, lines 39–121) of Wenping Ma and Shaohui Sun,
*"New Class of Optimal Frequency-Hopping Sequences by Polynomial Residue Class Rings"*
(`arXiv:1010.5291v1`).

## Main definitions and results

* `hammingHit`, `hammingCorrelation`: Hamming hit indicator $h[a, b]$ and periodic Hamming
  correlation $H_{X,Y}(t) = \sum_{i=0}^{\nu-1} h[x_i, y_{(i+t) \bmod \nu}]$.
* `maxAutocorrelation`, `maxCrosscorrelation`, `maxPairCorrelation`: Maximum out-of-phase
  Hamming autocorrelation $H(X)$, maximum Hamming cross-correlation $H(X, Y)$, and pair
  correlation $M(X, Y) = \max\{H(X), H(Y), H(X, Y)\}$.
* `familyMaxAutocorrelation`, `familyMaxCrosscorrelation`, `familyMaxCorrelation`,
  `IsFHSFamilyParams`: Family correlation parameters $H_a(\Gamma)$, $H_c(\Gamma)$, $M(\Gamma)$,
  and the $(\nu, N, l, \lambda)$ parameter predicate.
* `symbolCount`, `familySymbolCount`, `sum_hammingCorrelation_range`: Double-counting of
  periodic Hamming correlations over one period via symbol occurrence frequencies.
* `lempel_greenberger_bound_mul`, `lempel_greenberger_bound_floor`,
  `lempel_greenberger_bound_ceil`: **Lemma 1** (Lempel–Greenberger lower bound on $H(X)$).
* `lempel_greenberger_corollary`, `lempel_greenberger_ceil_eq`,
  `lempel_greenberger_floor_lt_ceil_witness`: **Corollary 1** ($H(X) \ge \lfloor \nu/l \rfloor$
  for $\nu \ne l$ and $0$ for $\nu = l$) and the ceiling identity reconciling Lemma 1 with
  Corollary 1.
* `peng_fan_bound`, `peng_fan_bound_nat`: **Lemma 2** (Peng–Fan lower bound on $H_a(\Gamma)$
  and $H_c(\Gamma)$).
* `lempel_greenberger_pair_bound_mul`, `lempel_greenberger_pair_bound_rat`,
  `lempel_greenberger_pair_bound_ceil`: **Lemma 3** (Lempel–Greenberger lower bound on $M(X, Y)$
  for a pair of distinct sequences).
* `IsLempelGreenbergerOptimal`, `IsPengFanOptimalSet`, `IsLempelGreenbergerOptimalPair`:
  **Definition 1** (optimality of a single sequence, a sequence family, and a pair of sequences).
-/

@[expose] public section

namespace Papers.arxiv_1010_5291

open scoped BigOperators

variable {F : Type*} [DecidableEq F]

/-! ### 1. Hamming Hit and Periodic Hamming Correlation -/

/-- The Hamming hit indicator $h[a, b]$, equal to $1$ if $a = b$ and $0$ otherwise
(Section 1, lines 48–49). -/
def hammingHit (a b : F) : ℕ :=
  if a = b then 1 else 0

@[simp]
theorem hammingHit_self (a : F) : hammingHit a a = 1 := by
  simp [hammingHit]

@[simp]
theorem hammingHit_eq_one_iff {a b : F} : hammingHit a b = 1 ↔ a = b := by
  unfold hammingHit; split_ifs with h <;> simp [h]

@[simp]
theorem hammingHit_eq_zero_iff {a b : F} : hammingHit a b = 0 ↔ a ≠ b := by
  unfold hammingHit; split_ifs with h <;> simp [h]

theorem hammingHit_comm (a b : F) : hammingHit a b = hammingHit b a := by
  unfold hammingHit; simp [eq_comm]

/-- The periodic Hamming correlation $H_{X,Y}(t) = \sum_{i=0}^{\nu-1} h[x_i, y_{(i+t) \bmod \nu}]$
of two frequency-hopping sequences $X, Y$ of period/length $\nu$ at shift $t$
(Section 1, lines 46–50). -/
def hammingCorrelation (ν : ℕ) (X Y : ℕ → F) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range ν, hammingHit (X i) (Y ((i + t) % ν))

/-- When $Y$ is periodic of period $\nu$, the modulo reduction in `hammingCorrelation`
can be omitted. -/
theorem hammingCorrelation_of_periodic {ν : ℕ} {X Y : ℕ → F}
    (hY : Function.Periodic Y ν) (t : ℕ) :
    hammingCorrelation ν X Y t = ∑ i ∈ Finset.range ν, hammingHit (X i) (Y (i + t)) := by
  unfold hammingCorrelation
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmod : Y ((i + t) % ν) = Y (i + t) := by
    conv_rhs => rw [← Nat.div_add_mod (i + t) ν, mul_comm, add_comm]
    exact (hY.nat_mul ((i + t) / ν) ((i + t) % ν)).symm
  rw [hmod]

/-- The in-phase Hamming autocorrelation $H_{X,X}(0)$ of any sequence of length $\nu$ is $\nu$. -/
@[simp]
theorem hammingCorrelation_self_zero (ν : ℕ) (X : ℕ → F) :
    hammingCorrelation ν X X 0 = ν := by
  unfold hammingCorrelation
  have hcongr : ∑ i ∈ Finset.range ν, hammingHit (X i) (X ((i + 0) % ν)) =
      ∑ _i ∈ Finset.range ν, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [add_zero, Nat.mod_eq_of_lt hi, hammingHit_self]
  rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The periodic Hamming correlation equals the number of indices $i \in \{0, \dots, \nu - 1\}$
where $X_i = Y_{(i+t) \bmod \nu}$. -/
theorem hammingCorrelation_eq_card_filter (ν : ℕ) (X Y : ℕ → F) (t : ℕ) :
    hammingCorrelation ν X Y t =
      ((Finset.range ν).filter (fun i => X i = Y ((i + t) % ν))).card := by
  unfold hammingCorrelation hammingHit; rw [Finset.card_filter]

/-! ### 2. Maximum Autocorrelation, Cross-Correlation, and Family Parameters -/

/-- Maximum out-of-phase Hamming autocorrelation $H(X) = \max_{1 \le t < \nu} H_{X,X}(t)$
(Section 1, line 53). -/
def maxAutocorrelation (ν : ℕ) (X : ℕ → F) : ℕ :=
  (Finset.Ico 1 ν).sup (fun t => hammingCorrelation ν X X t)

/-- Maximum Hamming cross-correlation $H(X, Y) = \max_{0 \le t < \nu} H_{X,Y}(t)$
(Section 1, line 54). -/
def maxCrosscorrelation (ν : ℕ) (X Y : ℕ → F) : ℕ :=
  (Finset.range ν).sup (fun t => hammingCorrelation ν X Y t)

/-- Maximum pair Hamming correlation $M(X, Y) = \max\{H(X), H(Y), H(X, Y)\}$
(Section 1, line 55). -/
def maxPairCorrelation (ν : ℕ) (X Y : ℕ → F) : ℕ :=
  max (maxAutocorrelation ν X) (max (maxAutocorrelation ν Y) (maxCrosscorrelation ν X Y))

/-- Maximum Hamming autocorrelation $H_a(\Gamma) = \max_{X \in \Gamma} H(X)$ of a sequence family
$\Gamma$ (Section 1, line 77). -/
def familyMaxAutocorrelation (ν : ℕ) (Γ : Finset (ℕ → F)) : ℕ :=
  Γ.sup (maxAutocorrelation ν)

/-- Maximum Hamming cross-correlation $H_c(\Gamma) = \max_{X, Y \in \Gamma, X \ne Y} H(X, Y)$
of a sequence family $\Gamma$ (Section 1, line 78). -/
def familyMaxCrosscorrelation (ν : ℕ) (Γ : Finset (ℕ → F)) : ℕ :=
  Γ.offDiag.sup (fun P => maxCrosscorrelation ν P.1 P.2)

/-- Maximum nontrivial Hamming correlation $M(\Gamma) = \max\{H_a(\Gamma), H_c(\Gamma)\}$ of a
sequence family $\Gamma$ (Section 1, line 76). -/
def familyMaxCorrelation (ν : ℕ) (Γ : Finset (ℕ → F)) : ℕ :=
  max (familyMaxAutocorrelation ν Γ) (familyMaxCrosscorrelation ν Γ)

/-- Parameter predicate for a $(\nu, N, l, \lambda)$ family $\Gamma$ of $N$ frequency-hopping
sequences of period/length $\nu$ over an alphabet $F$ of size $l$ with maximum nontrivial
Hamming correlation $\lambda = M(\Gamma)$ (Section 1, lines 79–81). -/
structure IsFHSFamilyParams [Fintype F] (ν N l lam : ℕ) (Γ : Finset (ℕ → F)) : Prop where
  card_eq : Γ.card = N
  alphabet_card_eq : Fintype.card F = l
  periodic : ∀ X ∈ Γ, Function.Periodic X ν
  maxCorrelation_eq : familyMaxCorrelation ν Γ = lam

theorem hammingCorrelation_self_le_maxAutocorrelation {ν : ℕ} (X : ℕ → F) {t : ℕ}
    (ht : t ∈ Finset.Ico 1 ν) :
    hammingCorrelation ν X X t ≤ maxAutocorrelation ν X :=
  Finset.le_sup (f := fun s => hammingCorrelation ν X X s) ht

theorem hammingCorrelation_le_maxCrosscorrelation {ν : ℕ} (X Y : ℕ → F) {t : ℕ}
    (ht : t ∈ Finset.range ν) :
    hammingCorrelation ν X Y t ≤ maxCrosscorrelation ν X Y :=
  Finset.le_sup (f := fun s => hammingCorrelation ν X Y s) ht

theorem maxAutocorrelation_le_familyMaxAutocorrelation {ν : ℕ} {Γ : Finset (ℕ → F)} {X : ℕ → F}
    (hX : X ∈ Γ) :
    maxAutocorrelation ν X ≤ familyMaxAutocorrelation ν Γ :=
  Finset.le_sup (f := maxAutocorrelation ν) hX

theorem maxCrosscorrelation_le_familyMaxCrosscorrelation {ν : ℕ} {Γ : Finset (ℕ → F)}
    {X Y : ℕ → F} (hX : X ∈ Γ) (hY : Y ∈ Γ) (hXY : X ≠ Y) :
    maxCrosscorrelation ν X Y ≤ familyMaxCrosscorrelation ν Γ := by
  have hmem : (X, Y) ∈ Γ.offDiag := Finset.mem_offDiag.mpr ⟨hX, hY, hXY⟩
  exact Finset.le_sup (f := fun P : (ℕ → F) × (ℕ → F) => maxCrosscorrelation ν P.1 P.2) hmem

/-! ### 3. Symbol Occurrence Counts and Double-Counting Identities -/

/-- Number of occurrences of symbol $a \in F$ in one period $\{0, \dots, \nu - 1\}$ of $X$. -/
def symbolCount (ν : ℕ) (X : ℕ → F) (a : F) : ℕ :=
  ((Finset.range ν).filter (fun i => X i = a)).card

/-- Total occurrences of symbol $a \in F$ across all sequences $X \in \Gamma$ in one period. -/
def familySymbolCount (ν : ℕ) (Γ : Finset (ℕ → F)) (a : F) : ℕ :=
  ∑ X ∈ Γ, symbolCount ν X a

theorem symbolCount_eq_sum_hammingHit (ν : ℕ) (X : ℕ → F) (a : F) :
    symbolCount ν X a = ∑ i ∈ Finset.range ν, hammingHit (X i) a := by
  unfold symbolCount hammingHit; rw [Finset.card_filter]

/-- The sum of symbol occurrence counts of $X$ over all alphabet symbols equals $\nu$. -/
theorem sum_symbolCount [Fintype F] (ν : ℕ) (X : ℕ → F) :
    ∑ a : F, symbolCount ν X a = ν := by
  simp_rw [symbolCount_eq_sum_hammingHit]
  rw [Finset.sum_comm]
  have hinner : ∀ i : ℕ, ∑ a : F, hammingHit (X i) a = 1 := fun i => by unfold hammingHit; simp
  simp [hinner]

/-- The sum of family symbol occurrence counts over all symbols equals $|\Gamma| \cdot \nu$. -/
theorem sum_familySymbolCount [Fintype F] (ν : ℕ) (Γ : Finset (ℕ → F)) :
    ∑ a : F, familySymbolCount ν Γ a = Γ.card * ν := by
  unfold familySymbolCount; rw [Finset.sum_comm]; simp [sum_symbolCount]

/-- Cyclic shift invariance of a sum over `Finset.range ν`. -/
private theorem sum_range_add_mod {M : Type*} [AddCommMonoid M] {ν : ℕ} (hν : 0 < ν)
    (f : ℕ → M) (k : ℕ) :
    ∑ t ∈ Finset.range ν, f ((k + t) % ν) = ∑ j ∈ Finset.range ν, f j := by
  refine Finset.sum_nbij' (fun t => (k + t) % ν) (fun j => (j + (ν - k % ν)) % ν) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hν)
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hν)
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [Nat.mod_add_mod]
    have h1 : k + t + (ν - k % ν) = t + ν * (k / ν + 1) := by
      have := Nat.div_add_mod k ν; have := Nat.mod_lt k hν
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.add_mod_mod]
    have h1 : k + (j + (ν - k % ν)) = j + ν * (k / ν + 1) := by
      have := Nat.div_add_mod k ν; have := Nat.mod_lt k hν
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · exact fun _ _ => rfl

/-- Double-counting identity: summing $H_{X,Y}(t)$ over all shifts $0 \le t < \nu$ equals the
inner product of the symbol occurrence counts of $X$ and $Y$. -/
theorem sum_hammingCorrelation_range [Fintype F] (ν : ℕ) (X Y : ℕ → F) :
    ∑ t ∈ Finset.range ν, hammingCorrelation ν X Y t =
      ∑ a : F, symbolCount ν X a * symbolCount ν Y a := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp [hammingCorrelation, symbolCount]
  · unfold hammingCorrelation
    rw [Finset.sum_comm]
    have hshift : ∀ i ∈ Finset.range ν,
        ∑ t ∈ Finset.range ν, hammingHit (X i) (Y ((i + t) % ν)) = symbolCount ν Y (X i) := by
      intro i _
      rw [sum_range_add_mod hν (fun j => hammingHit (X i) (Y j)) i, symbolCount_eq_sum_hammingHit]
      exact Finset.sum_congr rfl fun j _ => hammingHit_comm (X i) (Y j)
    rw [Finset.sum_congr rfl hshift]
    have hgroup : ∀ i : ℕ,
        symbolCount ν Y (X i) = ∑ a : F, hammingHit (X i) a * symbolCount ν Y a := fun i => by
      unfold hammingHit; simp
    simp_rw [hgroup]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← symbolCount_eq_sum_hammingHit]

/-- Double-counting identity across a family $\Gamma$: total periodic Hamming correlation over
all pairs $(X, Y) \in \Gamma \times \Gamma$ and shifts $0 \le t < \nu$ equals
$\sum_{a \in F} c_a^2$. -/
theorem sum_family_hammingCorrelation [Fintype F] (ν : ℕ) (Γ : Finset (ℕ → F)) :
    ∑ X ∈ Γ, ∑ Y ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X Y t =
      ∑ a : F, familySymbolCount ν Γ a ^ 2 := by
  simp_rw [sum_hammingCorrelation_range, familySymbolCount, sq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_comm

/-- Elementary integer convexity inequality: for any integers $c, I \in \mathbb{Z}$,
$(c - I)(c - I - 1) \ge 0$, equivalently $c^2 - c \ge 2 I c - (I + 1) I$. -/
theorem int_sq_sub_ge_linear (c I : ℤ) :
    2 * I * c - (I + 1) * I ≤ c ^ 2 - c := by
  have hprod : 0 ≤ (c - I) * (c - I - 1) := by
    rcases le_or_gt (c - I) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

/-- Lower bound on $\sum_{a \in F} (c_a^2 - c_a)$ for family symbol counts $c_a$: for every
integer $I \in \mathbb{Z}$, $\sum_{a \in F} (c_a^2 - c_a) \ge 2 I \nu |\Gamma| - (I + 1) I |F|$. -/
theorem sum_familySymbolCount_sq_sub_ge [Fintype F] (ν : ℕ) (Γ : Finset (ℕ → F)) (I : ℤ) :
    2 * I * ((ν : ℤ) * Γ.card) - (I + 1) * I * Fintype.card F ≤
      ∑ a : F, ((familySymbolCount ν Γ a : ℤ) ^ 2 - familySymbolCount ν Γ a) := by
  have hsum : ∑ a : F, (2 * I * (familySymbolCount ν Γ a : ℤ) - (I + 1) * I) ≤
      ∑ a : F, ((familySymbolCount ν Γ a : ℤ) ^ 2 - familySymbolCount ν Γ a) :=
    Finset.sum_le_sum fun a _ => int_sq_sub_ge_linear (familySymbolCount ν Γ a : ℤ) I
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have htot : ∑ a : F, (familySymbolCount ν Γ a : ℤ) = (Γ.card : ℤ) * ν := by
    exact_mod_cast sum_familySymbolCount ν Γ
  rw [htot] at hsum; linarith

/-! ### 4. Lemma 2: Peng–Fan Bound -/

/-- Upper bound on the total periodic Hamming correlation of a family $\Gamma$ in terms of
$H_a(\Gamma)$ and $H_c(\Gamma)$ when $\nu \ge 1$. -/
private theorem sum_family_hammingCorrelation_le {ν : ℕ} (hν : 1 ≤ ν) (Γ : Finset (ℕ → F)) :
    ∑ X ∈ Γ, ∑ Y ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X Y t ≤
      Γ.card * ν + (ν - 1) * Γ.card * familyMaxAutocorrelation ν Γ +
        (Γ.card - 1) * Γ.card * ν * familyMaxCrosscorrelation ν Γ := by
  classical
  have hdiag_split :
      ∑ X ∈ Γ, ∑ Y ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X Y t =
        (∑ X ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X X t) +
          ∑ P ∈ Γ.offDiag, ∑ t ∈ Finset.range ν, hammingCorrelation ν P.1 P.2 t := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag Γ), Finset.sum_diag]
  rw [hdiag_split]
  have hauto : ∑ X ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X X t ≤
      Γ.card * ν + (ν - 1) * Γ.card * familyMaxAutocorrelation ν Γ := by
    have hX_le : ∀ X ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X X t ≤
        ν + (ν - 1) * familyMaxAutocorrelation ν Γ := by
      intro X hX
      have hrange : Finset.range ν = insert 0 (Finset.Ico 1 ν) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), hammingCorrelation_self_zero]
      have hIco : ∑ t ∈ Finset.Ico 1 ν, hammingCorrelation ν X X t ≤
          ∑ _t ∈ Finset.Ico 1 ν, familyMaxAutocorrelation ν Γ :=
        Finset.sum_le_sum fun t ht => (hammingCorrelation_self_le_maxAutocorrelation X ht).trans
          (maxAutocorrelation_le_familyMaxAutocorrelation hX)
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hIco; omega
    calc
      ∑ X ∈ Γ, ∑ t ∈ Finset.range ν, hammingCorrelation ν X X t
        ≤ ∑ _X ∈ Γ, (ν + (ν - 1) * familyMaxAutocorrelation ν Γ) := Finset.sum_le_sum hX_le
      _ = Γ.card * ν + (ν - 1) * Γ.card * familyMaxAutocorrelation ν Γ := by
        rw [Finset.sum_const, smul_eq_mul]; ring
  have hcross : ∑ P ∈ Γ.offDiag, ∑ t ∈ Finset.range ν, hammingCorrelation ν P.1 P.2 t ≤
      (Γ.card - 1) * Γ.card * ν * familyMaxCrosscorrelation ν Γ := by
    have hP_le : ∀ P ∈ Γ.offDiag, ∑ t ∈ Finset.range ν, hammingCorrelation ν P.1 P.2 t ≤
        ν * familyMaxCrosscorrelation ν Γ := by
      intro P hP
      rcases Finset.mem_offDiag.mp hP with ⟨hP1, hP2, hne⟩
      calc
        ∑ t ∈ Finset.range ν, hammingCorrelation ν P.1 P.2 t
          ≤ ∑ _t ∈ Finset.range ν, familyMaxCrosscorrelation ν Γ :=
            Finset.sum_le_sum fun t ht =>
              (hammingCorrelation_le_maxCrosscorrelation P.1 P.2 ht).trans
                (maxCrosscorrelation_le_familyMaxCrosscorrelation hP1 hP2 hne)
        _ = ν * familyMaxCrosscorrelation ν Γ := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hoff : Γ.offDiag.card = (Γ.card - 1) * Γ.card := by
      rw [Finset.offDiag_card]
      rcases Γ.card with _ | n
      · rfl
      · rw [Nat.add_sub_cancel]
        have : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := by ring
        omega
    calc
      ∑ P ∈ Γ.offDiag, ∑ t ∈ Finset.range ν, hammingCorrelation ν P.1 P.2 t
        ≤ ∑ _P ∈ Γ.offDiag, ν * familyMaxCrosscorrelation ν Γ := Finset.sum_le_sum hP_le
      _ = (Γ.card - 1) * Γ.card * ν * familyMaxCrosscorrelation ν Γ := by
        rw [Finset.sum_const, smul_eq_mul, hoff]; ring
  omega

/-- **Lemma 2 (Peng–Fan Bound)** (Section 1, lines 86–90): For any family $\Gamma$ of $N = |\Gamma|$
frequency-hopping sequences of length $\nu$ over an alphabet $F$ of size $l = |F|$,
$$(\nu - 1) N H_a(\Gamma) + (N - 1) N \nu H_c(\Gamma) \ge 2 I \nu N - (I + 1) I l,$$
where $I = \lfloor \nu N / l \rfloor$. -/
theorem peng_fan_bound [Fintype F] (ν : ℕ) (Γ : Finset (ℕ → F)) :
    let l := Fintype.card F
    let N := Γ.card
    let I := (ν * N) / l
    ((ν - 1 : ℤ) * N * familyMaxAutocorrelation ν Γ) +
      (N - 1 : ℤ) * N * ν * familyMaxCrosscorrelation ν Γ ≥
      2 * (I : ℤ) * ν * N - ((I : ℤ) + 1) * I * l := by
  dsimp only
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have hauto0 : familyMaxAutocorrelation 0 Γ = 0 := by
      unfold familyMaxAutocorrelation maxAutocorrelation; simp
    simp [hauto0]
  · have hupper := sum_family_hammingCorrelation_le hν Γ
    rw [sum_family_hammingCorrelation] at hupper
    have hupperZ : (∑ a : F, (familySymbolCount ν Γ a : ℤ) ^ 2) ≤
        (Γ.card : ℤ) * ν + ((ν : ℤ) - 1) * Γ.card * familyMaxAutocorrelation ν Γ +
          ((Γ.card : ℤ) - 1) * Γ.card * ν * familyMaxCrosscorrelation ν Γ := by
      rcases Nat.eq_zero_or_pos Γ.card with hN | hN
      · simp [Finset.card_eq_zero.mp hN, familySymbolCount]
      · have hcast : (∑ a : F, familySymbolCount ν Γ a ^ 2 : ℤ) ≤
            ((Γ.card * ν + (ν - 1) * Γ.card * familyMaxAutocorrelation ν Γ +
              (Γ.card - 1) * Γ.card * ν * familyMaxCrosscorrelation ν Γ : ℕ) : ℤ) := by
          exact_mod_cast hupper
        push_cast [Nat.cast_sub hν, Nat.cast_sub hN] at hcast; exact hcast
    have htot : (∑ a : F, (familySymbolCount ν Γ a : ℤ)) = (Γ.card : ℤ) * ν := by
      exact_mod_cast sum_familySymbolCount ν Γ
    have hlow := sum_familySymbolCount_sq_sub_ge ν Γ (((ν * Γ.card) / Fintype.card F : ℕ) : ℤ)
    rw [Finset.sum_sub_distrib, htot] at hlow; linarith

/-- Natural-number formulation of **Lemma 2 (Peng–Fan Bound)** for $\nu \ge 1$. -/
theorem peng_fan_bound_nat [Fintype F] {ν : ℕ} (hν : 1 ≤ ν) (Γ : Finset (ℕ → F)) :
    let l := Fintype.card F
    let N := Γ.card
    let I := (ν * N) / l
    (ν - 1) * N * familyMaxAutocorrelation ν Γ +
      (N - 1) * N * ν * familyMaxCrosscorrelation ν Γ ≥
      2 * I * ν * N - (I + 1) * I * l := by
  dsimp only
  set l := Fintype.card F; set N := Γ.card; set I := (ν * N) / l
  rcases le_or_gt ((I + 1) * I * l) (2 * I * ν * N) with hle | hgt
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    · have hpf := peng_fan_bound ν Γ; dsimp only at hpf; zify [hν, hN, hle]; linarith
  · simp [Nat.sub_eq_zero_of_le (le_of_lt hgt)]

/-! ### 5. Lemma 1 and Corollary 1: Lempel–Greenberger Bound for a Single Sequence -/

/-- **Lemma 1 (Lempel–Greenberger Bound, cleared denominators)** (Section 1, lines 57–63):
For every frequency-hopping sequence $X$ of length $\nu$ over an alphabet $F$ of size
$l = |F|$ with least nonnegative residue $\varepsilon = \nu \bmod l$,
$$(\nu - 1) l H(X) \ge (\nu - \varepsilon)(\nu + \varepsilon - l).$$ -/
theorem lempel_greenberger_bound_mul [Fintype F] (ν : ℕ) (X : ℕ → F) :
    (ν - 1 : ℤ) * Fintype.card F * maxAutocorrelation ν X ≥
      (ν - ν % Fintype.card F : ℤ) * (ν + ν % Fintype.card F - Fintype.card F) := by
  have hpf := peng_fan_bound ν {X}
  dsimp only at hpf
  have hauto : familyMaxAutocorrelation ν {X} = maxAutocorrelation ν X := by
    simp [familyMaxAutocorrelation]
  simp only [Finset.card_singleton, mul_one, Nat.cast_one, sub_self, zero_mul, add_zero, hauto]
    at hpf
  have hF_nonneg : (0 : ℤ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hpf hF_nonneg
  have hdivZ :
      (Fintype.card F : ℤ) * ((ν / Fintype.card F : ℕ) : ℤ) + (ν % Fintype.card F : ℕ) = ν := by
    exact_mod_cast Nat.div_add_mod ν (Fintype.card F)
  have hlk : (Fintype.card F : ℤ) * ((ν / Fintype.card F : ℕ) : ℤ) =
      (ν : ℤ) - (ν % Fintype.card F : ℕ) := by linarith
  have hmodZ : ((ν % Fintype.card F : ℕ) : ℤ) = (ν : ℤ) % (Fintype.card F : ℤ) := by
    push_cast; rfl
  have hid :
      (2 * ((ν / Fintype.card F : ℕ) : ℤ) * ν -
          (((ν / Fintype.card F : ℕ) : ℤ) + 1) * ((ν / Fintype.card F : ℕ) : ℤ) *
            Fintype.card F) * Fintype.card F =
        (ν - ν % Fintype.card F : ℤ) * (ν + ν % Fintype.card F - Fintype.card F) := by
    rw [← hmodZ]
    calc
      (2 * ((ν / Fintype.card F : ℕ) : ℤ) * ν -
          (((ν / Fintype.card F : ℕ) : ℤ) + 1) * ((ν / Fintype.card F : ℕ) : ℤ) *
            Fintype.card F) * Fintype.card F
        = ((Fintype.card F : ℤ) * (ν / Fintype.card F : ℕ)) *
            (2 * (ν : ℤ) - (Fintype.card F : ℤ) * (ν / Fintype.card F : ℕ) -
              Fintype.card F) := by ring
      _ = ((ν : ℤ) - (ν % Fintype.card F : ℕ)) *
            ((ν : ℤ) + (ν % Fintype.card F : ℕ) - Fintype.card F) := by rw [hlk]; ring
  have hcomm : (ν - 1 : ℤ) * maxAutocorrelation ν X * Fintype.card F =
      (ν - 1 : ℤ) * Fintype.card F * maxAutocorrelation ν X := by ring
  linarith

/-- **Lemma 1 (Lempel–Greenberger Bound, sharp integer ceiling form)** (Section 1, lines 57–63):
Since $H(X)$ is an integer, the rational lower bound
$H(X) \ge \frac{(\nu - \varepsilon)(\nu + \varepsilon - l)}{l(\nu - 1)}$ holds with the ceiling
function $\lceil \cdot \rceil$. -/
theorem lempel_greenberger_bound_ceil [Fintype F] {ν : ℕ} (hν : 1 < ν)
    (hF : 0 < Fintype.card F) (X : ℕ → F) :
    (maxAutocorrelation ν X : ℤ) ≥
      ⌈((ν - ↑(ν % Fintype.card F) : ℚ) * (ν + ↑(ν % Fintype.card F) - Fintype.card F)) /
        (Fintype.card F * (ν - 1))⌉ := by
  refine Int.ceil_le.mpr ?_
  have hmul := lempel_greenberger_bound_mul ν X
  have hmodZ : ((ν % Fintype.card F : ℕ) : ℤ) = (ν : ℤ) % (Fintype.card F : ℤ) := by
    push_cast; rfl
  rw [ge_iff_le, ← hmodZ] at hmul
  have hcast := Int.cast_le (R := ℚ).mpr hmul
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] at hcast
  have hden : (0 : ℚ) < Fintype.card F * (ν - 1) := by
    have h1 : (0 : ℚ) < Fintype.card F := by exact_mod_cast hF
    have h2 : (1 : ℚ) < ν := by exact_mod_cast hν
    exact mul_pos h1 (by linarith)
  rw [div_le_iff₀ hden]
  have hcomm : ((ν : ℚ) - 1) * Fintype.card F * maxAutocorrelation ν X =
      ((maxAutocorrelation ν X : ℤ) : ℚ) * (Fintype.card F * (ν - 1)) := by push_cast; ring
  linarith

/-- **Lemma 1 (Lempel–Greenberger Bound, literal floor form as printed)**
(Section 1, lines 57–63):
$$H(X) \ge
  \left\lfloor \frac{(\nu - \varepsilon)(\nu + \varepsilon - l)}{l(\nu - 1)} \right\rfloor.$$ -/
theorem lempel_greenberger_bound_floor [Fintype F] {ν : ℕ} (hν : 1 < ν)
    (hF : 0 < Fintype.card F) (X : ℕ → F) :
    (maxAutocorrelation ν X : ℤ) ≥
      ⌊((ν - ↑(ν % Fintype.card F) : ℚ) * (ν + ↑(ν % Fintype.card F) - Fintype.card F)) /
        (Fintype.card F * (ν - 1))⌋ :=
  (Int.floor_le_ceil _).trans (lempel_greenberger_bound_ceil hν hF X)

/-- Natural-number division formulation of **Lemma 1 (Lempel–Greenberger Bound)**. -/
theorem lempel_greenberger_bound_nat_div [Fintype F] (ν : ℕ) (X : ℕ → F) :
    maxAutocorrelation ν X ≥
      ((ν - ν % Fintype.card F) * (ν + ν % Fintype.card F - Fintype.card F)) /
        (Fintype.card F * (ν - 1)) := by
  rcases le_or_gt (Fintype.card F * (ν - 1)) 0 with hden | hden
  · simp [Nat.le_zero.mp hden]
  · rw [ge_iff_le, Nat.div_le_iff_le_mul_add_pred hden]
    rcases le_or_gt (Fintype.card F) (ν + ν % Fintype.card F) with hle | hlt
    · have hmul := lempel_greenberger_bound_mul ν X
      have hν1 : 1 ≤ ν := by
        by_contra h; have : ν - 1 = 0 := by omega
        simp [this] at hden
      have hmod_le : ν % Fintype.card F ≤ ν := Nat.mod_le ν (Fintype.card F)
      zify [hν1, hle, hmod_le]
      have hcomm : ((ν : ℤ) - 1) * Fintype.card F * maxAutocorrelation ν X =
          (maxAutocorrelation ν X : ℤ) * (Fintype.card F * ((ν : ℤ) - 1)) := by ring
      linarith
    · have hsub : ν + ν % Fintype.card F - Fintype.card F = 0 := by omega
      simp [hsub]

/-- Explicit closed form of the ceiling of the Lempel–Greenberger rational expression: for
$\nu > 1$ and $l > 0$ with $\varepsilon = \nu \bmod l$, the ceiling equals $\lfloor \nu / l \rfloor$
if $\nu \ne l$ and $0$ if $\nu = l$. -/
theorem lempel_greenberger_ceil_eq {ν l : ℕ} (hν : 1 < ν) (hl : 0 < l) :
    ⌈((ν - ↑(ν % l) : ℚ) * (ν + ↑(ν % l) - l)) / (l * (ν - 1))⌉ =
      if ν ≠ l then (ν / l : ℤ) else 0 := by
  have hden : (0 : ℚ) < (l : ℚ) * (ν - 1) := by
    have h1 : (0 : ℚ) < l := by exact_mod_cast hl
    have h2 : (1 : ℚ) < ν := by exact_mod_cast hν
    exact mul_pos h1 (by linarith)
  have hdivZ : ((ν / l : ℕ) : ℤ) = (ν : ℤ) / (l : ℤ) := by push_cast; rfl
  rw [← hdivZ]
  rcases lt_trichotomy ν l with hlt | rfl | hgt
  · rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt), Nat.mod_eq_of_lt hlt]; simp
  · simp
  · have hne : ν ≠ l := ne_of_gt hgt
    split_ifs
    rw [Int.ceil_eq_iff]
    set k : ℕ := ν / l; set ε : ℕ := ν % l
    have hdiv : l * k + ε = ν := Nat.div_add_mod ν l
    have hε : ε < l := Nat.mod_lt ν hl
    have hk1 : 1 ≤ k := Nat.div_pos (le_of_lt hgt) hl
    have hνQ : (ν : ℚ) = (l : ℚ) * k + ε := by exact_mod_cast hdiv.symm
    constructor
    · rw [lt_div_iff₀ hden]
      have hpos : (0 : ℚ) < (l : ℚ) * ((k + 1 : ℚ) * (ε + 1) - 2) := by
        have hlQ : (0 : ℚ) < l := by exact_mod_cast hl
        have hke : 3 ≤ (k + 1) * (ε + 1) := by
          rcases eq_or_lt_of_le hk1 with hk_eq | hk2
          · have hlk1 : l * k = l := by rw [← hk_eq, mul_one]
            have hε1 : 1 ≤ ε := by omega
            nlinarith
          · nlinarith
        have hkeQ : (3 : ℚ) ≤ (k + 1 : ℚ) * (ε + 1) := by exact_mod_cast hke
        exact mul_pos hlQ (by linarith)
      have hid : ((ν : ℚ) - ε) * (ν + ε - l) - ((k : ℤ) - 1 : ℚ) * ((l : ℚ) * (ν - 1)) =
          (l : ℚ) * ((k + 1 : ℚ) * (ε + 1) - 2) := by push_cast; rw [hνQ]; ring
      linarith
    · rw [div_le_iff₀ hden]
      have hnonneg : (0 : ℚ) ≤ (l : ℚ) * k * ((l : ℚ) - 1 - ε) := by
        have hlQ : (0 : ℚ) ≤ l := by exact_mod_cast Nat.zero_le l
        have hkQ : (0 : ℚ) ≤ k := by exact_mod_cast Nat.zero_le k
        have hεQ : (ε : ℚ) + 1 ≤ l := by exact_mod_cast hε
        exact mul_nonneg (mul_nonneg hlQ hkQ) (by linarith)
      have hid : ((k : ℤ) : ℚ) * ((l : ℚ) * (ν - 1)) - ((ν : ℚ) - ε) * (ν + ε - l) =
          (l : ℚ) * k * ((l : ℚ) - 1 - ε) := by push_cast; rw [hνQ]; ring
      linarith

/-- **Corollary 1** (Section 1, lines 64–70): For any single frequency-hopping sequence $X$ of
length $\nu$ over an alphabet $F$ of size $l = |F|$,
$$H(X) \ge \begin{cases} \lfloor \nu / l \rfloor & \text{if } \nu \ne l, \\ 0 & \text{if } \nu = l.
\end{cases}$$ -/
theorem lempel_greenberger_corollary [Fintype F] (ν : ℕ) (X : ℕ → F) :
    maxAutocorrelation ν X ≥ if ν ≠ Fintype.card F then ν / Fintype.card F else 0 := by
  have hF : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨X 0⟩
  rcases le_or_gt ν 1 with hν | hν
  · split_ifs with hne
    · have hdiv0 : ν / Fintype.card F = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hν with rfl | rfl
        · simp
        · exact Nat.div_eq_of_lt (by omega)
      rw [hdiv0]; exact Nat.zero_le _
    · exact Nat.zero_le _
  · have hceil := lempel_greenberger_bound_ceil hν hF X
    rw [lempel_greenberger_ceil_eq hν hF] at hceil
    have hdivZ : ((ν / Fintype.card F : ℕ) : ℤ) = (ν : ℤ) / (Fintype.card F : ℤ) := by
      push_cast; rfl
    rw [← hdivZ] at hceil
    split_ifs at hceil ⊢ <;> exact_mod_cast hceil

/-- Concrete witness for $\nu = 4, l = 3$ ($k = 1, \varepsilon = 1$) showing that the literal
floor in Lemma 1 evaluates to $\lfloor 2/3 \rfloor = 0$, whereas the ceiling (and the
Corollary 1 lower bound $k = 1$) evaluates to $\lceil 2/3 \rceil = 1$, and every sequence
$X : \mathbb{N} \to \mathrm{Fin}\ 3$ of length $4$ satisfies $H(X) \ge 1$. -/
theorem lempel_greenberger_floor_lt_ceil_witness :
    let ν : ℕ := 4
    let l : ℕ := 3
    ⌊((ν - ↑(ν % l) : ℚ) * (ν + ↑(ν % l) - l)) / (l * (ν - 1))⌋ = 0 ∧
      ⌈((ν - ↑(ν % l) : ℚ) * (ν + ↑(ν % l) - l)) / (l * (ν - 1))⌉ = 1 ∧
      (if ν ≠ l then ν / l else 0) = 1 ∧
      ∀ X : ℕ → Fin 3, 1 ≤ maxAutocorrelation 4 X := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun X => ?_⟩
  simpa using lempel_greenberger_corollary 4 X

/-! ### 6. Lemma 3: Lempel–Greenberger Pair Bound -/

/-- Shift-reversal symmetry of periodic Hamming correlation: for $\nu > 0$,
$H_{X,Y}(t) = H_{Y,X}((\nu - t \bmod \nu) \bmod \nu)$. -/
theorem hammingCorrelation_symm {ν : ℕ} (hν : 0 < ν) (X Y : ℕ → F) (t : ℕ) :
    hammingCorrelation ν X Y t = hammingCorrelation ν Y X ((ν - t % ν) % ν) := by
  unfold hammingCorrelation
  set t' : ℕ := (ν - t % ν) % ν
  have hrewrite : ∀ i ∈ Finset.range ν,
      hammingHit (X i) (Y ((i + t) % ν)) =
        hammingHit (Y ((t + i) % ν)) (X (((t + i) % ν + t') % ν)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hammingHit_comm, add_comm i t]
    congr 2; dsimp [t']
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have h1 : t + i + (ν - t % ν) = i + ν * (t / ν + 1) := by
      have := Nat.div_add_mod t ν; have := Nat.mod_lt t hν
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [Finset.sum_congr rfl hrewrite]
  exact sum_range_add_mod hν (fun j => hammingHit (Y j) (X ((j + t') % ν))) t

/-- Symmetry of maximum Hamming cross-correlation: $H(X, Y) = H(Y, X)$ for $\nu > 0$. -/
theorem maxCrosscorrelation_comm {ν : ℕ} (hν : 0 < ν) (X Y : ℕ → F) :
    maxCrosscorrelation ν X Y = maxCrosscorrelation ν Y X := by
  have hle : ∀ A B : ℕ → F, maxCrosscorrelation ν A B ≤ maxCrosscorrelation ν B A := fun A B => by
    unfold maxCrosscorrelation
    refine Finset.sup_le fun t _ => ?_
    rw [hammingCorrelation_symm hν A B t]
    exact Finset.le_sup (f := fun s => hammingCorrelation ν B A s)
      (Finset.mem_range.mpr (Nat.mod_lt _ hν))
  exact le_antisymm (hle X Y) (hle Y X)

/-- For a pair of distinct sequences $\Gamma = \{X, Y\}$ with $\nu > 0$, both
$H_a(\{X, Y\}) \le M(X, Y)$ and $H_c(\{X, Y\}) \le M(X, Y)$. -/
private theorem pair_family_correlations_le [DecidableEq (ℕ → F)] {ν : ℕ} (hν : 0 < ν)
    {X Y : ℕ → F} :
    familyMaxAutocorrelation ν ({X, Y} : Finset (ℕ → F)) ≤ maxPairCorrelation ν X Y ∧
      familyMaxCrosscorrelation ν ({X, Y} : Finset (ℕ → F)) ≤ maxPairCorrelation ν X Y := by
  constructor
  · unfold familyMaxAutocorrelation maxPairCorrelation
    refine Finset.sup_le fun Z hZ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · unfold familyMaxCrosscorrelation maxPairCorrelation
    refine Finset.sup_le fun P hP => ?_
    rcases P with ⟨P1, P2⟩
    rcases Finset.mem_offDiag.mp hP with ⟨hP1, hP2, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP1 hP2
    rcases hP1 with rfl | rfl <;> rcases hP2 with rfl | rfl
    · exact (hne rfl).elim
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [maxCrosscorrelation_comm hν P1 P2]; exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hne rfl).elim

/-- **Lemma 3 (Lempel–Greenberger Pair Bound, cleared denominators)** (Section 1, lines 91–94):
For any pair of distinct frequency-hopping sequences $X, Y$ of length $\nu > 0$ over an alphabet
$F$ of size $l = |F|$ with $I = \lfloor 2\nu / l \rfloor$,
$$(4\nu - 2) M(X, Y) \ge 4 I \nu - (I + 1) I l.$$ -/
theorem lempel_greenberger_pair_bound_mul [Fintype F] {ν : ℕ} (hν : 0 < ν) {X Y : ℕ → F}
    (hXY : X ≠ Y) :
    let l := Fintype.card F
    let I := (2 * ν) / l
    (4 * (ν : ℤ) - 2) * maxPairCorrelation ν X Y ≥
      4 * (I : ℤ) * ν - ((I : ℤ) + 1) * I * l := by
  classical
  dsimp only
  have hpf := peng_fan_bound ν ({X, Y} : Finset (ℕ → F))
  dsimp only at hpf
  have hcard : ({X, Y} : Finset (ℕ → F)).card = 2 := Finset.card_pair hXY
  rw [hcard, Nat.mul_comm ν 2, Nat.cast_two] at hpf
  set l := Fintype.card F; set I := (2 * ν) / l
  rcases pair_family_correlations_le hν (X := X) (Y := Y) with ⟨ha, hc⟩
  have haZ : (familyMaxAutocorrelation ν {X, Y} : ℤ) ≤ maxPairCorrelation ν X Y := by
    exact_mod_cast ha
  have hcZ : (familyMaxCrosscorrelation ν {X, Y} : ℤ) ≤ maxPairCorrelation ν X Y := by
    exact_mod_cast hc
  have hν1 : (0 : ℤ) ≤ (ν : ℤ) - 1 := by omega
  have hν0 : (0 : ℤ) ≤ ν := by omega
  have h1 : ((ν : ℤ) - 1) * 2 * familyMaxAutocorrelation ν {X, Y} ≤
      ((ν : ℤ) - 1) * 2 * maxPairCorrelation ν X Y := by nlinarith
  have h2 : ((2 : ℤ) - 1) * 2 * ν * familyMaxCrosscorrelation ν {X, Y} ≤
      2 * ν * maxPairCorrelation ν X Y := by nlinarith
  linarith

/-- **Lemma 3 (Lempel–Greenberger Pair Bound, rational division form as printed)**
(Section 1, lines 91–94):
$$M(X, Y) \ge \frac{4 I \nu - (I + 1) I l}{4\nu - 2},$$
where $2\nu = I l + r$ with $0 \le r < l$. -/
theorem lempel_greenberger_pair_bound_rat [Fintype F] {ν : ℕ} (hν : 0 < ν) {X Y : ℕ → F}
    (hXY : X ≠ Y) :
    let l := Fintype.card F
    let I := (2 * ν) / l
    (maxPairCorrelation ν X Y : ℚ) ≥
      (4 * (I : ℚ) * ν - (I + 1) * I * l) / (4 * ν - 2) := by
  dsimp only
  set l := Fintype.card F; set I := (2 * ν) / l
  have hmul := lempel_greenberger_pair_bound_mul hν hXY
  dsimp only at hmul
  have hden : (0 : ℚ) < 4 * (ν : ℚ) - 2 := by
    have : (1 : ℚ) ≤ ν := by exact_mod_cast hν
    linarith
  rw [ge_iff_le, div_le_iff₀ hden]
  have hcast : ((4 * (I : ℤ) * ν - ((I : ℤ) + 1) * I * l : ℤ) : ℚ) ≤
      (((4 * (ν : ℤ) - 2) * maxPairCorrelation ν X Y : ℤ) : ℚ) := by exact_mod_cast hmul
  push_cast at hcast; linarith

/-- **Lemma 3 (Lempel–Greenberger Pair Bound, sharp integer ceiling form)**
(Section 1, lines 91–94):
Since $M(X, Y)$ is an integer,
$$M(X, Y) \ge \left\lceil \frac{4 I \nu - (I + 1) I l}{4\nu - 2} \right\rceil.$$ -/
theorem lempel_greenberger_pair_bound_ceil [Fintype F] {ν : ℕ} (hν : 0 < ν) {X Y : ℕ → F}
    (hXY : X ≠ Y) :
    let l := Fintype.card F
    let I := (2 * ν) / l
    (maxPairCorrelation ν X Y : ℤ) ≥
      ⌈(4 * (I : ℚ) * ν - (I + 1) * I * l) / (4 * ν - 2)⌉ := by
  dsimp only
  exact Int.ceil_le.mpr (lempel_greenberger_pair_bound_rat hν hXY)

/-! ### 7. Definition 1: Optimality Predicates -/

/-- **Definition 1(1)** (Section 1, lines 97–98): A frequency-hopping sequence $X$ of length $\nu$
over an alphabet $F$ is *Lempel–Greenberger optimal* if its maximum out-of-phase Hamming
autocorrelation $H(X)$ meets the Lempel–Greenberger integer lower bound from Lemma 1 /
Corollary 1. -/
def IsLempelGreenbergerOptimal [Fintype F] (ν : ℕ) (X : ℕ → F) : Prop :=
  maxAutocorrelation ν X = if ν ≠ Fintype.card F then ν / Fintype.card F else 0

/-- Equivalence between `IsLempelGreenbergerOptimal` and attaining the ceiling of the
Lempel–Greenberger rational bound in Lemma 1 for $\nu > 1$ and $|F| > 0$. -/
theorem isLempelGreenbergerOptimal_iff_eq_ceil [Fintype F] {ν : ℕ} (hν : 1 < ν)
    (hF : 0 < Fintype.card F) (X : ℕ → F) :
    IsLempelGreenbergerOptimal ν X ↔
      (maxAutocorrelation ν X : ℤ) =
        ⌈((ν - ↑(ν % Fintype.card F) : ℚ) * (ν + ↑(ν % Fintype.card F) - Fintype.card F)) /
          (Fintype.card F * (ν - 1))⌉ := by
  unfold IsLempelGreenbergerOptimal
  rw [lempel_greenberger_ceil_eq hν hF]
  have hdivZ : ((ν / Fintype.card F : ℕ) : ℤ) = (ν : ℤ) / (Fintype.card F : ℤ) := by
    push_cast; rfl
  rw [← hdivZ]
  split_ifs <;> exact_mod_cast Iff.rfl

/-- **Definition 1(2)** (Section 1, lines 99–101): A family $\Gamma$ of frequency-hopping sequences
of length $\nu$ over an alphabet $F$ is a *Peng–Fan optimal set* if the Peng–Fan bound in Lemma 2
is met with equality. -/
def IsPengFanOptimalSet [Fintype F] (ν : ℕ) (Γ : Finset (ℕ → F)) : Prop :=
  let l := Fintype.card F
  let N := Γ.card
  let I := (ν * N) / l
  ((ν - 1 : ℤ) * N * familyMaxAutocorrelation ν Γ) +
    (N - 1 : ℤ) * N * ν * familyMaxCrosscorrelation ν Γ =
    2 * (I : ℤ) * ν * N - ((I : ℤ) + 1) * I * l

/-- **Definition 1(3)** (Section 1, lines 102–104): A pair of distinct frequency-hopping sequences
$X, Y$ of length $\nu$ over an alphabet $F$ is a *Lempel–Greenberger optimal pair* if the integer
pair bound in Lemma 3 is met with equality. -/
def IsLempelGreenbergerOptimalPair [Fintype F] (ν : ℕ) (X Y : ℕ → F) : Prop :=
  let l := Fintype.card F
  let I := (2 * ν) / l
  X ≠ Y ∧
    (maxPairCorrelation ν X Y : ℤ) =
      ⌈(4 * (I : ℚ) * ν - (I + 1) * I * l) / (4 * ν - 2)⌉

end Papers.arxiv_1010_5291
