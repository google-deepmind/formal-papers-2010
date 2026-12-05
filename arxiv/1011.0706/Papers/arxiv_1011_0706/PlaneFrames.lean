module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.PiLex
public import Papers.arxiv_1011_0706.Space
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases

/-!
# Plane Frames, Plücker Minors, and Plane Products in Cayley–Klein Spaces

Formalization of $m$-dimensional planes in $n$-dimensional Cayley–Klein spaces (`arXiv:1011.0706v1`,
Section 1 lines 126–155), including:
- coordinate subspace embeddings $\mathbb{B}^m \hookrightarrow \mathbb{B}^n$, generalized Stiefel
  plane frames (`IsPlaneFrame`), and column-completion equivalence with the first $m + 1$ columns
  of generalized orthogonal $(n + 1) \times (n + 1)$ matrices;
- $(m + 1) \times (m + 1)$ Plücker minors, symbolically cancelled plane dot and cross products
  (repaired Equations (8)–(9)), the unconditional plane Lagrange identity, and specializations to
  points ($m = 0$) and planar lines ($n = 2, m = 1$).

## Main declarations

- `Papers.arxiv_1011_0706.initChar`, `Papers.arxiv_1011_0706.embedVec`,
  `Papers.arxiv_1011_0706.embedVecLin`,
  `Papers.arxiv_1011_0706.firstCols`, `Papers.arxiv_1011_0706.IsPlaneFrame`,
  `Papers.arxiv_1011_0706.planeLocus`.
- `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.isPlaneFrame_firstCols`,
  `Papers.arxiv_1011_0706.IsPlaneFrame.exists_isGeneralizedOrthogonal_firstCols`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.image_unitBall_eq_planeLocus`,
  `Papers.arxiv_1011_0706.exists_isGeneralizedOrthogonal_image_unitBall_iff_exists_isPlaneFrame`.
- `Papers.arxiv_1011_0706.planeMinor`, `Papers.arxiv_1011_0706.planeWeight`,
  `Papers.arxiv_1011_0706.planeDot`,
  `Papers.arxiv_1011_0706.planeCrossWeight`, `Papers.arxiv_1011_0706.planeCrossSq`,
  `Papers.arxiv_1011_0706.planeCross`,
  `Papers.arxiv_1011_0706.planeDot_sq_add_mul_planeCrossSq`,
  `Papers.arxiv_1011_0706.planeDot_sq_add_mul_planeCross_sq`.
- `Papers.arxiv_1011_0706.colMatrix`, `Papers.arxiv_1011_0706.planeDot_colMatrix`,
  `Papers.arxiv_1011_0706.planeCrossSq_colMatrix`,
  `Papers.arxiv_1011_0706.planeCross_colMatrix`, `Papers.arxiv_1011_0706.pluckerVec2`,
  `Papers.arxiv_1011_0706.planeDot_fin2_eq_vecDot_swap`,
  `Papers.arxiv_1011_0706.planeCrossSq_fin2_eq_vecCrossSq_swap`,
  `Papers.arxiv_1011_0706.planeCross_fin2_eq_vecCross_swap`.

## Source correspondence

- Section 1, plane characterization and Equations (8)–(9) (`main.tex` lines 126–155).

## Formalization notes

In `arXiv:1011.0706v1`, printed Equations (8) (`main.tex` line 133) and (9) (`main.tex` line 151)
index the weight product from $p = 1$ to $m$, omitting the $p = 0$ factor $K_{i_0} / K_0 = K_{i_0}$
(respectively $K_{i_0} K_{j_0} / K_0^2$). The definitions `planeWeight`, `planeDot`,
`planeCrossWeight`, and `planeCrossSq` include the $p = 0$ factor (`p : Fin (m + 1)`) so that
the plane Lagrange identity and $m = 0$ / $(n = 2, m = 1)$ duality hold unconditionally (see
`Papers/arxiv_1011_0706/PlaneCalculus.lean` for explicit counterexamples to the printed indexing).-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open scoped Matrix

variable {m n : ℕ}

/-! ### 1. Subspace embeddings, `firstCols`, and `IsPlaneFrame` -/

/-- Initial $m$-tuple of characteristics $(k_1, \dots, k_m)$ for $m \le n$. -/
def initChar (hm : m ≤ n) (k : Fin n → ℝ) : Fin m → ℝ :=
  fun p ↦ k ⟨p, Nat.lt_of_lt_of_le p.isLt hm⟩

theorem initChar_def (hm : m ≤ n) (k : Fin n → ℝ) :
    initChar hm k = fun p : Fin m ↦ k ⟨p, Nat.lt_of_lt_of_le p.isLt hm⟩ := by rfl

@[simp, grind =] theorem initChar_apply (hm : m ≤ n) (k : Fin n → ℝ) (p : Fin m) :
    initChar hm k p = k ⟨p, Nat.lt_of_lt_of_le p.isLt hm⟩ := by rfl

/-- Restricting a characteristic tuple to its first $m$ entries preserves `IsCharTuple`. -/
theorem IsCharTuple.initChar {k : Fin n → ℝ} (hk : IsCharTuple k) (hm : m ≤ n) :
    IsCharTuple (initChar hm k) := by
  rw [isCharTuple_def] at hk ⊢; exact fun p ↦ hk ⟨p, Nat.lt_of_lt_of_le p.isLt hm⟩

@[simp, grind =] theorem cumChar_initChar (hm : m ≤ n) (k : Fin n → ℝ) (i : Fin (m + 1)) :
    cumChar (initChar hm k) i = cumChar k (Fin.castLE (Nat.succ_le_succ hm) i) := by
  rw [cumChar_def, cumChar_def]; symm
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm)))]
  · rw [Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective hm h]; rfl
  · intro j _ hj
    have hge : m ≤ (j : ℕ) := by
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    have hnot : ¬ (j : ℕ) < (Fin.castLE (Nat.succ_le_succ hm) i : ℕ) := by
      simp only [Fin.val_castLE]; have := i.isLt; omega
    have hnot' : ¬ (j : ℕ) < (i : ℕ) := hnot
    simp [hnot']

@[simp, grind =] theorem relChar_initChar (hm : m ≤ n) (k : Fin n → ℝ) (a b : Fin (m + 1)) :
    relChar (initChar hm k) a b =
      relChar k (Fin.castLE (Nat.succ_le_succ hm) a) (Fin.castLE (Nat.succ_le_succ hm) b) := by
  rw [relChar_def, relChar_def]; symm
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm)))]
  · rw [Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective hm h]; rfl
  · intro j _ hj
    have hge : m ≤ (j : ℕ) := by
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    have hnot : ¬ ((Fin.castLE (Nat.succ_le_succ hm) a : ℕ) ≤ (j : ℕ) ∧
        (j : ℕ) < (Fin.castLE (Nat.succ_le_succ hm) b : ℕ)) := by
      simp only [Fin.val_castLE]; have := b.isLt; omega
    have hnot' : ¬ ((a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ)) := hnot
    simp [hnot']

/-- Zero-extension of $u \in \mathbb{R}^{m+1}$ into $\mathbb{R}^{n+1}$ for $m \le n$. -/
def embedVec (_hm : m ≤ n) (u : Fin (m + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if h : (i : ℕ) < m + 1 then u ⟨i, h⟩ else 0

theorem embedVec_def (hm : m ≤ n) (u : Fin (m + 1) → ℝ) :
    embedVec hm u = fun i : Fin (n + 1) ↦ if h : (i : ℕ) < m + 1 then u ⟨i, h⟩ else 0 := by rfl

@[simp, grind =] theorem embedVec_castLE (hm : m ≤ n) (u : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    embedVec hm u (Fin.castLE (Nat.succ_le_succ hm) p) = u p := by simp [embedVec, p.isLt]

theorem embedVec_of_ge (hm : m ≤ n) (u : Fin (m + 1) → ℝ) {i : Fin (n + 1)}
    (hi : m + 1 ≤ (i : ℕ)) : embedVec hm u i = 0 := by simp [embedVec, Nat.not_lt.mpr hi]

@[simp, grind =] theorem embedVec_zero (hm : m ≤ n) : embedVec hm 0 = 0 := by
  ext i; simp [embedVec]

@[simp, grind =] theorem embedVec_add (hm : m ≤ n) (u v : Fin (m + 1) → ℝ) :
    embedVec hm (u + v) = embedVec hm u + embedVec hm v := by
  ext i; simp only [embedVec, Pi.add_apply]; split_ifs <;> ring

@[simp, grind =] theorem embedVec_smul (hm : m ≤ n) (c : ℝ) (u : Fin (m + 1) → ℝ) :
    embedVec hm (c • u) = c • embedVec hm u := by
  ext i; simp only [embedVec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp, grind =] theorem embedVec_neg (hm : m ≤ n) (u : Fin (m + 1) → ℝ) :
    embedVec hm (-u) = -embedVec hm u := by simpa using embedVec_smul hm (-1) u

/-- `embedVec hm` bundled as an $\mathbb{R}$-linear map $\mathbb{R}^{m+1} \to \mathbb{R}^{n+1}$. -/
def embedVecLin (hm : m ≤ n) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := embedVec hm
  map_add' := embedVec_add hm
  map_smul' := embedVec_smul hm

@[simp, grind =] theorem embedVecLin_apply (hm : m ≤ n) (u : Fin (m + 1) → ℝ) :
    embedVecLin hm u = embedVec hm u := by rfl

/-- `embedVec hm` is injective for all $m \le n$. -/
theorem injective_embedVec (hm : m ≤ n) : Function.Injective (embedVec hm) := fun _ _ huv ↦
  funext fun p ↦ by simpa using congrFun huv (Fin.castLE (Nat.succ_le_succ hm) p)

/-- `embedVecLin hm` is injective for all $m \le n$. -/
theorem injective_embedVecLin (hm : m ≤ n) : Function.Injective (embedVecLin hm) :=
  injective_embedVec hm

/-- Zero-extension preserves the Cayley–Klein dot product relative to `initChar hm k`. -/
@[simp, grind =] theorem vecDot_embedVec (hm : m ≤ n) (k : Fin n → ℝ) (u v : Fin (m + 1) → ℝ) :
    vecDot k (embedVec hm u) (embedVec hm v) = vecDot (initChar hm k) u v := by
  rw [vecDot_def, vecDot_def]
  let emb := Fin.castLE (Nat.succ_le_succ hm)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
    exact Finset.sum_congr rfl fun p _ ↦ by simp
  · intro i _ hi
    have hge : m + 1 ≤ (i : ℕ) := by
      by_contra hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [embedVec_of_ge hm u hge]

/-- Projective zero-extension maps `unitBall (initChar hm k)` into `unitBall k`. -/
theorem map_embedVec_mem_unitBall (hm : m ≤ n) (k : Fin n → ℝ)
    {p : Projectivization ℝ (Fin (m + 1) → ℝ)} (hp : p ∈ unitBall (initChar hm k)) :
    Projectivization.map (embedVecLin hm) (injective_embedVecLin hm) p ∈ unitBall k := by
  induction p using Projectivization.ind with
  | h u hu =>
    rw [Projectivization.map_mk, mem_unitBall_mk_iff]
    rw [mem_unitBall_mk_iff] at hp
    simpa [embedVecLin_apply, vecDot_embedVec] using hp

@[simp, grind =] theorem map_embedVec_mem_unitBall_iff (hm : m ≤ n) (k : Fin n → ℝ)
    (p : Projectivization ℝ (Fin (m + 1) → ℝ)) :
    Projectivization.map (embedVecLin hm) (injective_embedVecLin hm) p ∈ unitBall k ↔
      p ∈ unitBall (initChar hm k) := by
  induction p using Projectivization.ind with
  | h u hu => simp [Projectivization.map_mk, embedVecLin_apply, vecDot_embedVec]

/-- The $(n + 1) \times (m + 1)$ matrix formed by the first $m + 1$ columns of $G$. -/
def firstCols (hm : m ≤ n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  G.submatrix id (Fin.castLE (Nat.succ_le_succ hm))

theorem firstCols_def (hm : m ≤ n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    firstCols hm G = G.submatrix id (Fin.castLE (Nat.succ_le_succ hm)) := by rfl

@[simp, grind =] theorem firstCols_apply (hm : m ≤ n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) (j : Fin (m + 1)) :
    firstCols hm G r j = G r (Fin.castLE (Nat.succ_le_succ hm) j) := by rfl

@[simp, grind =] theorem firstCols_mul (hm : m ≤ n)
    (M G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    firstCols hm (M * G) = M * firstCols hm G := by ext r j; simp [Matrix.mul_apply]

/-- Acting by $G$ on `embedVec hm u` equals acting by `firstCols hm G` on $u$. -/
theorem mulVec_embedVec_eq_firstCols_mulVec (hm : m ≤ n)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (u : Fin (m + 1) → ℝ) :
    G *ᵥ embedVec hm u = firstCols hm G *ᵥ u := by
  ext r; simp only [Matrix.mulVec, dotProduct, firstCols_apply]
  let emb := Fin.castLE (Nat.succ_le_succ hm)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
    exact Finset.sum_congr rfl fun p _ ↦ by simp
  · intro i _ hi
    have hge : m + 1 ≤ (i : ℕ) := by
      by_contra hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [embedVec_of_ge hm u hge]

/-- Generalized Stiefel condition on an $(n + 1) \times (m + 1)$ plane matrix $X$ ($m \le n$),
matching `IsGeneralizedOrthogonal` on the first $m + 1$ columns. -/
def IsPlaneFrame (hm : m ≤ n) (k : Fin n → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : Prop :=
  (∀ (r : Fin (n + 1)) (j : Fin (m + 1)),
    r < Fin.castLE (Nat.succ_le_succ hm) j →
      relChar k r (Fin.castLE (Nat.succ_le_succ hm) j) = 0 → X r j = 0) ∧
    ∀ i j : Fin (m + 1), ∑ r : Fin (n + 1),
      (if r ≤ min (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j)
        then relChar k r
          (min (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j))
        else relChar k
          (min (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j)) r) *
        X r i * X r j =
      if i = j then 1 else 0

theorem isPlaneFrame_def (hm : m ≤ n) (k : Fin n → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    IsPlaneFrame hm k X ↔
      (∀ (r : Fin (n + 1)) (j : Fin (m + 1)),
        r < Fin.castLE (Nat.succ_le_succ hm) j →
          relChar k r (Fin.castLE (Nat.succ_le_succ hm) j) = 0 → X r j = 0) ∧
        ∀ i j : Fin (m + 1), ∑ r : Fin (n + 1),
          (if r ≤ min (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j)
            then relChar k r
              (min (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j))
            else relChar k
              (min (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j)) r) *
            X r i * X r j =
          if i = j then 1 else 0 := by rfl

/-- The first $m + 1$ columns of any generalized orthogonal matrix form a plane frame. -/
theorem IsGeneralizedOrthogonal.isPlaneFrame_firstCols {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G) (hm : m ≤ n) :
    IsPlaneFrame hm k (firstCols hm G) := by
  rw [isGeneralizedOrthogonal_def] at hG
  refine ⟨fun r j hrj hrel ↦ hG.1 r _ hrj hrel, fun i j ↦ ?_⟩
  simpa [firstCols_apply, Fin.castLE_inj] using
    hG.2 (Fin.castLE (Nat.succ_le_succ hm) i) (Fin.castLE (Nat.succ_le_succ hm) j)

/-- The standard coordinate frame `firstCols hm 1` is a plane frame for every $k$. -/
@[simp] theorem isPlaneFrame_firstCols_one (hm : m ≤ n) (k : Fin n → ℝ) :
    IsPlaneFrame hm k (firstCols hm (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
  (isGeneralizedOrthogonal_one k).isPlaneFrame_firstCols hm

/-- Any generalized orthogonal matrix is a full-dimensional plane frame (`hm : n ≤ n`). -/
theorem IsGeneralizedOrthogonal.isPlaneFrame_id {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G) :
    IsPlaneFrame le_rfl k G := by
  have heq : firstCols (le_rfl : n ≤ n) G = G := by
    ext r j; simp [firstCols_apply]
  rw [← heq]
  exact hG.isPlaneFrame_firstCols le_rfl

section BlockHelpers


/-- Number of vanishing characteristics $k_u = 0$ with $u < a$. -/
def zeroCount (k : Fin n → ℝ) (a : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (a : ℕ) ∧ k u = 0).card

theorem zeroCount_def (k : Fin n → ℝ) (a : Fin (n + 1)) :
    zeroCount k a = (Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (a : ℕ) ∧ k u = 0).card := by
  rfl

theorem zeroCount_mono (k : Fin n → ℝ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    zeroCount k a ≤ zeroCount k b :=
  Finset.card_le_card fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨lt_of_lt_of_le hu.1 hab, hu.2⟩

theorem relChar_ne_zero_iff_zeroCount_eq {k : Fin n → ℝ} {a b : Fin (n + 1)} (hab : a ≤ b) :
    relChar k a b ≠ 0 ↔ zeroCount k a = zeroCount k b := by
  let Sa := Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (a : ℕ) ∧ k u = 0
  let Sb := Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (b : ℕ) ∧ k u = 0
  have hsub : Sa ⊆ Sb := fun u hu ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ u, lt_of_lt_of_le (Finset.mem_filter.mp hu).2.1 hab,
      (Finset.mem_filter.mp hu).2.2⟩
  rw [relChar_ne_zero_iff]
  change (∀ j : Fin n, (a : ℕ) ≤ (j : ℕ) → (j : ℕ) < (b : ℕ) → k j ≠ 0) ↔ Sa.card = Sb.card
  refine ⟨fun h ↦ congrArg Finset.card (Finset.Subset.antisymm hsub fun u hu ↦ ?_),
    fun hcard j haj hjb hkj ↦ ?_⟩
  · have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu'.1,
      by by_contra hnot; exact h u (Nat.le_of_not_lt hnot) hu'.2.1 hu'.2.2, hu'.2.2⟩
  · have hjSb : j ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb, hkj⟩
    rw [← Finset.eq_of_subset_of_card_le hsub (ge_of_eq hcard)] at hjSb
    have := (Finset.mem_filter.mp hjSb).2.1; omega

theorem zeroCount_lt_iff {k : Fin n → ℝ} {r j : Fin (n + 1)} :
    zeroCount k r < zeroCount k j ↔ r < j ∧ relChar k r j = 0 := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hrj, h0⟩ ↦ ?_⟩
  · have hrj : r < j := by
      by_contra hnot; exact absurd (zeroCount_mono k (le_of_not_gt hnot)) (not_le_of_gt hlt)
    exact ⟨hrj, by_contra fun hne ↦
      ne_of_lt hlt ((relChar_ne_zero_iff_zeroCount_eq (le_of_lt hrj)).mp hne)⟩
  · have hle := zeroCount_mono k (le_of_lt hrj)
    have hne : zeroCount k r ≠ zeroCount k j :=
      fun heq ↦ absurd h0 ((relChar_ne_zero_iff_zeroCount_eq (le_of_lt hrj)).mpr heq)
    omega

/-- Symmetric relative characteristic $\kappa(\min(a,b), \max(a,b))$. -/
def symRelChar (k : Fin n → ℝ) (a b : Fin (n + 1)) : ℝ :=
  if b ≤ a then relChar k b a else relChar k a b

theorem symRelChar_def (k : Fin n → ℝ) (a b : Fin (n + 1)) :
    symRelChar k a b = if b ≤ a then relChar k b a else relChar k a b := by rfl

theorem symRelChar_eq_zero_of_ne {k : Fin n → ℝ} {a b : Fin (n + 1)}
    (h : zeroCount k a ≠ zeroCount k b) : symRelChar k a b = 0 := by
  have hmm : symRelChar k a b = relChar k (min a b) (max a b) := by
    rw [symRelChar]; split_ifs with hba <;>
      [rw [min_eq_right hba, max_eq_left hba];
       rw [min_eq_left (le_of_not_ge hba), max_eq_right (le_of_not_ge hba)]]
  by_contra hne
  have hzc := (relChar_ne_zero_iff_zeroCount_eq (min_le_max (a := a) (b := b))).mp (hmm ▸ hne)
  rcases le_total a b with hab | hba <;>
    [(rw [min_eq_left hab, max_eq_right hab] at hzc; exact h hzc);
     (rw [min_eq_right hba, max_eq_left hba] at hzc; exact h hzc.symm)]

/-- Minimum index in the parabolic block (`zeroCount k`) containing `i`. -/
def blockMin (k : Fin n → ℝ) (i : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun q : Fin (n + 1) ↦ zeroCount k q = zeroCount k i).min' ⟨i, by simp⟩

theorem blockMin_def (k : Fin n → ℝ) (i : Fin (n + 1)) :
    blockMin k i =
      (Finset.univ.filter fun q : Fin (n + 1) ↦ zeroCount k q = zeroCount k i).min' ⟨i, by simp⟩ :=
  by rfl

theorem blockMin_le (k : Fin n → ℝ) (i : Fin (n + 1)) : blockMin k i ≤ i :=
  Finset.min'_le _ i (by simp)

theorem zeroCount_blockMin (k : Fin n → ℝ) (i : Fin (n + 1)) :
    zeroCount k (blockMin k i) = zeroCount k i := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun q : Fin (n + 1) ↦ zeroCount k q = zeroCount k i) ⟨i, by simp⟩
  rw [blockMin]; simpa using hmem

theorem zeroCount_lt_iff_lt_blockMin (k : Fin n → ℝ) (r i : Fin (n + 1)) :
    zeroCount k r < zeroCount k i ↔ r < blockMin k i := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot
    have hle := zeroCount_mono k (le_of_not_gt hnot)
    rw [zeroCount_blockMin] at hle; exact not_le_of_gt hlt hle
  · have hle := (zeroCount_mono k (le_of_lt hlt)).trans_eq (zeroCount_blockMin k i)
    exact lt_of_le_of_ne hle fun heq ↦ not_le_of_gt hlt (Finset.min'_le _ r (by simp [heq]))

/-- Sign $\pm 1$ of index `i` relative to the start `blockMin k i` of its parabolic block. -/
def blockSign (k : Fin n → ℝ) (i : Fin (n + 1)) : ℝ := relChar k (blockMin k i) i

theorem blockSign_def (k : Fin n → ℝ) (i : Fin (n + 1)) :
    blockSign k i = relChar k (blockMin k i) i := by rfl

theorem blockSign_sq_eq_one {k : Fin n → ℝ} (hk : IsCharTuple k) (i : Fin (n + 1)) :
    blockSign k i ^ 2 = 1 :=
  relChar_sq_eq_one_of_ne_zero hk
    ((relChar_ne_zero_iff_zeroCount_eq (blockMin_le k i)).mpr (zeroCount_blockMin k i))

theorem blockSign_ne_zero {k : Fin n → ℝ} (hk : IsCharTuple k) (i : Fin (n + 1)) :
    blockSign k i ≠ 0 := fun h0 ↦ by have := blockSign_sq_eq_one hk i; simp [h0] at this

theorem symRelChar_eq_blockSign_mul {k : Fin n → ℝ} (hk : IsCharTuple k)
    {i j : Fin (n + 1)} (h : zeroCount k i = zeroCount k j) :
    symRelChar k i j = blockSign k i * blockSign k j := by
  have hbm : blockMin k j = blockMin k i := by simp only [blockMin, h]
  rw [symRelChar]; split_ifs with hji
  · have hprod : blockSign k i = blockSign k j * relChar k j i := by
      simpa [blockSign, hbm] using (relChar_mul_relChar k (blockMin_le k j) hji).symm
    rw [← mul_one (relChar k j i), ← blockSign_sq_eq_one hk j, hprod]; ring
  · have hprod : blockSign k j = blockSign k i * relChar k i j := by
      simpa [blockSign, hbm] using (relChar_mul_relChar k (blockMin_le k i) (le_of_not_ge hji)).symm
    rw [← one_mul (relChar k i j), ← blockSign_sq_eq_one hk i, hprod]; ring

theorem isPlaneFrame_iff_blockSign {hm : m ≤ n} {k : Fin n → ℝ} (hk : IsCharTuple k)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    IsPlaneFrame hm k X ↔
      (∀ (r : Fin (n + 1)) (j : Fin (m + 1)),
        zeroCount k r < zeroCount k (Fin.castLE (Nat.succ_le_succ hm) j) → X r j = 0) ∧
      (∀ i j : Fin (m + 1),
        zeroCount k (Fin.castLE (Nat.succ_le_succ hm) i) =
          zeroCount k (Fin.castLE (Nat.succ_le_succ hm) j) →
        ∑ r : Fin (n + 1),
          (if zeroCount k r = zeroCount k (Fin.castLE (Nat.succ_le_succ hm) i)
            then blockSign k r * X r i * X r j else 0) =
          if i = j then blockSign k (Fin.castLE (Nat.succ_le_succ hm) i) else 0) := by
  let emb := Fin.castLE (Nat.succ_le_succ hm)
  have hlow_iff :
      (∀ r j, r < emb j → relChar k r (emb j) = 0 → X r j = 0) ↔
        ∀ r j, zeroCount k r < zeroCount k (emb j) → X r j = 0 :=
    ⟨fun h r j hlt ↦ let ⟨hrj, h0⟩ := zeroCount_lt_iff.mp hlt; h r j hrj h0,
     fun h r j hrj h0 ↦ h r j (zeroCount_lt_iff.mpr ⟨hrj, h0⟩)⟩
  rw [isPlaneFrame_def, hlow_iff]
  refine and_congr_right fun hlow ↦ ⟨fun h i j hij_zc ↦ ?_, fun h i j ↦ ?_⟩
  · have hm_zc : zeroCount k (min (emb i) (emb j)) = zeroCount k (emb i) := by
      rcases min_choice (emb i) (emb j) with hm' | hm'
      · rw [hm']
      · rw [hm', hij_zc]
    have hsum : (∑ r, symRelChar k (min (emb i) (emb j)) r * X r i * X r j) =
        blockSign k (min (emb i) (emb j)) *
          ∑ r, (if zeroCount k r = zeroCount k (emb i)
            then blockSign k r * X r i * X r j else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hri : zeroCount k r = zeroCount k (emb i)
      · simp only [hri, ↓reduceIte, symRelChar_eq_blockSign_mul hk (hm_zc.trans hri.symm)]; ring
      · simp only [hri, ↓reduceIte, mul_zero,
          symRelChar_eq_zero_of_ne fun e ↦ hri (e.symm.trans hm_zc), zero_mul]
    have hcol : ∑ r, symRelChar k (min (emb i) (emb j)) r * X r i * X r j =
        if i = j then 1 else 0 := h i j
    rw [hsum] at hcol
    by_cases hij : i = j
    · subst hij; simp only [min_self, ↓reduceIte] at hcol ⊢
      exact mul_left_cancel₀ (blockSign_ne_zero hk (emb i))
        (by rw [hcol, ← sq, blockSign_sq_eq_one hk])
    · simp only [hij, ↓reduceIte] at hcol ⊢
      exact (mul_eq_zero.mp hcol).resolve_left (blockSign_ne_zero hk _)
  · by_cases hij_zc : zeroCount k (emb i) = zeroCount k (emb j)
    · have hm_zc : zeroCount k (min (emb i) (emb j)) = zeroCount k (emb i) := by
        rcases min_choice (emb i) (emb j) with hm' | hm'
        · rw [hm']
        · rw [hm', hij_zc]
      have hsum : (∑ r, (if r ≤ min (emb i) (emb j) then relChar k r (min (emb i) (emb j))
          else relChar k (min (emb i) (emb j)) r) * X r i * X r j) =
          blockSign k (min (emb i) (emb j)) *
            ∑ r, (if zeroCount k r = zeroCount k (emb i)
              then blockSign k r * X r i * X r j else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        change symRelChar k (min (emb i) (emb j)) r * X r i * X r j = _
        by_cases hri : zeroCount k r = zeroCount k (emb i)
        · simp only [hri, ↓reduceIte, symRelChar_eq_blockSign_mul hk (hm_zc.trans hri.symm)]; ring
        · simp only [hri, ↓reduceIte, mul_zero,
            symRelChar_eq_zero_of_ne fun e ↦ hri (e.symm.trans hm_zc), zero_mul]
      rw [hsum, h i j hij_zc]
      by_cases hij : i = j
      · subst hij; simpa [sq] using blockSign_sq_eq_one hk (emb i)
      · simp [hij]
    · have hij : i ≠ j := fun e ↦ hij_zc (congrArg (fun p ↦ zeroCount k (emb p)) e)
      simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      change symRelChar k (min (emb i) (emb j)) r * X r i * X r j = 0
      by_cases hmr : zeroCount k (min (emb i) (emb j)) = zeroCount k r
      · rcases lt_or_gt_of_ne hij_zc with hlt | hgt
        · rw [min_eq_left (le_of_lt (zeroCount_lt_iff.mp hlt).1)] at hmr
          rw [hlow r j (hmr ▸ hlt), mul_zero]
        · rw [min_eq_right (le_of_lt (zeroCount_lt_iff.mp hgt).1)] at hmr
          rw [hlow r i (hmr ▸ hgt), mul_zero, zero_mul]
      · rw [symRelChar_eq_zero_of_ne hmr, zero_mul, zero_mul]

private lemma extend_isPlaneFrame_step (hm : m < n) {k : Fin n → ℝ} (hk : IsCharTuple k)
    {X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} (hX : IsPlaneFrame hm.le k X) :
    ∃ Y : Matrix (Fin (n + 1)) (Fin (m + 2)) ℝ,
      IsPlaneFrame (Nat.succ_le_of_lt hm) k Y ∧ Y.submatrix id Fin.castSucc = X := by
  classical
  obtain ⟨hX_low, hX_orth⟩ := (isPlaneFrame_iff_blockSign hk X).mp hX
  let emb := Fin.castLE (Nat.succ_le_succ hm.le)
  let jNew : Fin (n + 1) := ⟨m + 1, Nat.succ_lt_succ hm⟩
  let c : ℕ := zeroCount k jNew
  let εNew : ℝ := blockSign k jNew
  have hε2 : εNew ^ 2 = 1 := blockSign_sq_eq_one hk jNew
  let σ : Fin (n + 1) → ℝ := fun r ↦ εNew * blockSign k r
  have hσ_sq : ∀ r, σ r ^ 2 = 1 := fun r ↦ by
    dsimp only [σ]; rw [mul_pow, hε2, blockSign_sq_eq_one hk r, one_mul]
  let Bpos : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ zeroCount k r = c ∧ σ r = 1
  let Jpos : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i ↦ zeroCount k (emb i) = c ∧ σ (emb i) = 1
  let Jneg : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i ↦ zeroCount k (emb i) = c ∧ σ (emb i) = -1
  have hjNew_mem : jNew ∈ Bpos := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rfl, by simpa [σ, εNew, sq] using hε2⟩
  have hcard_lt : Jpos.card < Bpos.card := by
    have hmap : Jpos.image emb ⊆ Bpos.erase jNew := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun heq ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val heq),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
    calc Jpos.card = (Jpos.image emb).card :=
            (Finset.card_image_of_injective _ (Fin.castLE_injective _)).symm
      _ ≤ (Bpos.erase jNew).card := Finset.card_le_card hmap
      _ < Bpos.card := Finset.card_erase_lt_of_mem hjNew_mem
  let L : (Bpos → ℝ) →ₗ[ℝ] (Jpos → ℝ) :=
    { toFun := fun y i ↦ ∑ r : Bpos, X r.1 i.1 * y r
      map_add' := fun y₁ y₂ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hle := Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrk hle; omega
  obtain ⟨⟨y₀, hy₀⟩, hy₀_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos
  let y : Fin (n + 1) → ℝ := fun r ↦ if hr : r ∈ Bpos then y₀ ⟨r, hr⟩ else 0
  let form : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z w ↦
    ∑ r : Fin (n + 1), if zeroCount k r = c then σ r * z r * w r else 0
  let colX : Fin (m + 1) → Fin (n + 1) → ℝ := fun j r ↦ X r j
  let cTrunc : Fin (m + 1) → Fin (n + 1) → ℝ := fun j r ↦ if zeroCount k r = c then X r j else 0
  have hform_symm : ∀ z w, form z w = form w z := fun z w ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hform_trunc : ∀ j w, form (cTrunc j) w = form (colX j) w := fun j w ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp only [cTrunc, colX]; split_ifs <;> ring
  have hform_col : ∀ i j : Fin (m + 1),
      zeroCount k (emb i) = c → zeroCount k (emb j) = c →
      form (colX i) (colX j) = if i = j then σ (emb i) else 0 := by
    intro i j hi hj
    have heq : (∑ r, if zeroCount k r = zeroCount k (emb i)
        then blockSign k r * X r i * X r j else 0) =
        if i = j then blockSign k (emb i) else 0 := hX_orth i j (hi.trans hj.symm)
    have hmul : form (colX i) (colX j) = εNew * ∑ r, (if zeroCount k r = zeroCount k (emb i)
        then blockSign k r * X r i * X r j else 0) := by
      simp only [form, colX, hi, σ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hmul, heq]; split_ifs <;> simp [σ]
  have hy_orth_pos : ∀ i ∈ Jpos, form (colX i) y = 0 := by
    intro i hi
    have hLy : ∑ r : Bpos, X r.1 i * y₀ r = 0 := congrFun (LinearMap.mem_ker.mp hy₀) ⟨i, hi⟩
    rw [← hLy]
    have hsub : form (colX i) y = ∑ r ∈ Bpos,
        (if zeroCount k r = c then σ r * colX i r * y r else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ Bpos) fun r _ hr ↦ ?_
      simp [y, hr]
    rw [hsub, ← Finset.sum_attach Bpos, Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr' := Finset.mem_filter.mp r.2
    simp [y, colX, r.2, hr'.2.1, hr'.2.2]
  have hform_add_r : ∀ z w₁ w₂, form z (w₁ + w₂) = form z w₁ + form z w₂ := fun z w₁ w₂ ↦ by
    simp only [form, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hform_smul_r : ∀ z (a : ℝ) w, form z (a • w) = a * form z w := fun z a w ↦ by
    simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hform_sum_r : ∀ z (S : Finset (Fin (m + 1))) (g : Fin (m + 1) → Fin (n + 1) → ℝ),
      form z (∑ j ∈ S, g j) = ∑ j ∈ S, form z (g j) := fun z S g ↦ by
    induction S using Finset.induction_on with
    | empty => simp [form]
    | insert a S ha ih => rw [Finset.sum_insert ha, hform_add_r, ih, Finset.sum_insert ha]
  let zNeg : Fin (n + 1) → ℝ := ∑ j ∈ Jneg, form (colX j) y • cTrunc j
  let u : Fin (n + 1) → ℝ := y + zNeg
  have hu_supp : ∀ r, zeroCount k r ≠ c → u r = 0 := fun r hrc ↦ by
    have hyr : y r = 0 := by
      simp only [y, dite_eq_right_iff]; intro hr; exact absurd (Finset.mem_filter.mp hr).2.1 hrc
    simp [u, zNeg, hyr, cTrunc, hrc]
  have hu_orth : ∀ i : Fin (m + 1), zeroCount k (emb i) = c → form (colX i) u = 0 := by
    intro i hic
    rw [show u = y + zNeg from rfl, hform_add_r, hform_sum_r]
    have hsum : (∑ j ∈ Jneg, form (colX i) (form (colX j) y • cTrunc j)) =
        ∑ j ∈ Jneg, form (colX j) y * (if i = j then σ (emb i) else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hform_smul_r, hform_symm (colX i) (cTrunc j), hform_trunc, hform_symm (colX j) (colX i),
          hform_col i j hic (Finset.mem_filter.mp hj).2.1]
    rw [hsum]
    rcases sq_eq_one_iff.mp (hσ_sq (emb i)) with hσ1 | hσn1
    · rw [hy_orth_pos i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic, hσ1⟩), zero_add]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≠ j := fun e ↦ by
        have := (Finset.mem_filter.mp (e ▸ hj)).2.2; linarith
      simp [hij]
    · rw [Finset.sum_eq_single i]
      · simp [hσn1]
      · intro j _ hji; simp [hji.symm]
      · intro hi_abs; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic, hσn1⟩) hi_abs
  have hy_pos : 0 < form y y := by
    have hy₀_ne' : y₀ ≠ 0 := fun h0 ↦ hy₀_ne (Subtype.ext h0)
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hy₀_ne'
    have hsum_eq : form y y = ∑ r : Bpos, y₀ r ^ 2 := by
      have hsub : form y y = ∑ r ∈ Bpos, (if zeroCount k r = c then σ r * y r * y r else 0) := by
        symm; exact Finset.sum_subset (Finset.subset_univ Bpos) fun r _ hr ↦ by simp [y, hr]
      rw [hsub, ← Finset.sum_attach Bpos, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr' := Finset.mem_filter.mp r.2
      simp [y, r.2, hr'.2.1, hr'.2.2, sq]
    rw [hsum_eq]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ _, sq_pos_of_ne_zero hr₀⟩
  have hu_pos : 0 < form u u := by
    have hz_orth : form zNeg u = 0 := by
      rw [hform_symm, hform_sum_r]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hform_smul_r, hform_symm u, hform_trunc, hu_orth j (Finset.mem_filter.mp hj).2.1,
        mul_zero]
    have hu_eq : form u u = form y y + ∑ j ∈ Jneg, form (colX j) y ^ 2 := by
      have h1 : form u u = form y u + form zNeg u := by
        rw [hform_symm y u, hform_symm zNeg u, ← hform_add_r, hform_symm]
      rw [h1, hz_orth, add_zero, show u = y + zNeg from rfl, hform_add_r, hform_sum_r]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hform_smul_r, hform_symm y, hform_trunc, sq]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Jneg) ↦ sq_nonneg (form (colX j) y)]
  let v : Fin (n + 1) → ℝ := (Real.sqrt (form u u))⁻¹ • u
  let Y : Matrix (Fin (n + 1)) (Fin (m + 2)) ℝ :=
    Matrix.of fun r p ↦ @Fin.snoc (m + 1) (fun _ ↦ ℝ) (fun j : Fin (m + 1) ↦ X r j) (v r) p
  have hY_last : ∀ r, Y r (Fin.last (m + 1)) = v r := fun r ↦ by simp [Y]
  have hY_cast : ∀ r (j : Fin (m + 1)), Y r j.castSucc = X r j := fun r j ↦ by simp [Y]
  refine ⟨Y, (isPlaneFrame_iff_blockSign hk Y).mpr ⟨fun r p hlt ↦ ?_, fun p q hpq ↦ ?_⟩, ?_⟩
  · let emb' := Fin.castLE (Nat.succ_le_succ (Nat.succ_le_of_lt hm))
    induction p using Fin.lastCases with
    | last =>
      have hj_eq : emb' (Fin.last (m + 1)) = jNew := by ext; simp [emb', jNew]
      have hlt' : zeroCount k r < zeroCount k jNew := by simpa only [emb', hj_eq] using hlt
      rw [hY_last r]; simp [v, hu_supp r (ne_of_lt hlt')]
    | cast j =>
      have hj_eq : emb' j.castSucc = emb j := by ext; simp [emb', emb]
      have hlt' : zeroCount k r < zeroCount k (emb j) := by simpa only [emb', hj_eq] using hlt
      rw [hY_cast]; exact hX_low r j hlt'
  · let emb' := Fin.castLE (Nat.succ_le_succ (Nat.succ_le_of_lt hm))
    have hlast_eq : emb' (Fin.last (m + 1)) = jNew := by ext; simp [emb', jNew]
    have hcast_eq : ∀ j : Fin (m + 1), emb' j.castSucc = emb j := fun j ↦ by ext; simp [emb', emb]
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last =>
        simp only [↓reduceIte, hY_last]
        have hv_form : form v v = 1 := by
          have hvu : form v v = ((Real.sqrt (form u u))⁻¹) ^ 2 * form u u := by
            dsimp only [v]
            have h1 : form ((Real.sqrt (form u u))⁻¹ • u) ((Real.sqrt (form u u))⁻¹ • u) =
                (Real.sqrt (form u u))⁻¹ * form ((Real.sqrt (form u u))⁻¹ • u) u :=
              hform_smul_r ((Real.sqrt (form u u))⁻¹ • u) ((Real.sqrt (form u u))⁻¹) u
            rw [h1, hform_symm ((Real.sqrt (form u u))⁻¹ • u) u,
              hform_smul_r u ((Real.sqrt (form u u))⁻¹) u]
            ring
          rw [hvu, inv_pow, Real.sq_sqrt (le_of_lt hu_pos), inv_mul_cancel₀ (ne_of_gt hu_pos)]
        apply mul_left_cancel₀ (blockSign_ne_zero hk jNew)
        have hmul : εNew * ∑ r, (if zeroCount k r = c then blockSign k r * v r * v r else 0) =
            form v v := by
          simp only [form, σ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have hlast_eq' : Fin.castLE (Nat.succ_le_succ (Nat.succ_le_of_lt hm)) (Fin.last (m + 1)) =
            jNew := hlast_eq
        change εNew * ∑ r, (if zeroCount k r = zeroCount k (emb' (Fin.last (m + 1)))
            then blockSign k r * v r * v r else 0) = εNew * blockSign k (emb' (Fin.last (m + 1)))
        rw [hlast_eq]; exact hmul.trans (hv_form.trans (by rw [← sq, hε2]))
      | cast j =>
        have hpq' : c = zeroCount k (emb j) := by simpa only [emb', hlast_eq, hcast_eq] using hpq
        simp only [(Fin.castSucc_lt_last j).ne', ↓reduceIte, hY_last, hY_cast]
        apply mul_left_cancel₀ (blockSign_ne_zero hk jNew); rw [mul_zero]
        have hmul : εNew * ∑ r, (if zeroCount k r = c then blockSign k r * v r * X r j else 0) =
            form (colX j) v := by
          simp only [form, colX, σ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        change εNew * ∑ r, (if zeroCount k r = zeroCount k (emb' (Fin.last (m + 1)))
            then blockSign k r * v r * X r j else 0) = 0
        rw [hlast_eq, hmul, hform_smul_r, hu_orth j hpq'.symm, mul_zero]
    | cast i =>
      induction q using Fin.lastCases with
      | last =>
        have hpq' : zeroCount k (emb i) = c := by simpa only [emb', hlast_eq, hcast_eq] using hpq
        simp only [(Fin.castSucc_lt_last i).ne, ↓reduceIte, hY_cast, hY_last]
        apply mul_left_cancel₀ (blockSign_ne_zero hk jNew); rw [mul_zero]
        have hmul : εNew * ∑ r, (if zeroCount k r = c then blockSign k r * X r i * v r else 0) =
            form (colX i) v := by
          simp only [form, colX, σ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        change εNew * ∑ r, (if zeroCount k r = zeroCount k (emb' i.castSucc)
            then blockSign k r * X r i * v r else 0) = 0
        rw [hcast_eq, hpq', hmul, hform_smul_r, hu_orth i hpq', mul_zero]
      | cast j =>
        have hpq' : zeroCount k (emb i) = zeroCount k (emb j) := by
          simpa only [emb', hcast_eq] using hpq
        simp only [hY_cast, Fin.castSucc_inj]
        change (∑ r, if zeroCount k r = zeroCount k (emb' i.castSucc)
            then blockSign k r * X r i * X r j else 0) =
          if i = j then blockSign k (emb' i.castSucc) else 0
        rw [hcast_eq]; exact hX_orth i j hpq'
  · ext r j; exact hY_cast r j

end BlockHelpers

/-- Every $(n + 1) \times (m + 1)$ plane frame over a characteristic tuple extends to an
$(n + 1) \times (n + 1)$ generalized orthogonal matrix whose first $m + 1$ columns equal $X$. -/
theorem IsPlaneFrame.exists_isGeneralizedOrthogonal_firstCols {hm : m ≤ n} {k : Fin n → ℝ}
    {X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} (hX : IsPlaneFrame hm k X) (hk : IsCharTuple k) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsGeneralizedOrthogonal k G ∧ firstCols hm G = X := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing m with
  | zero =>
    obtain rfl : m = n := by omega
    refine ⟨X, ?_, by ext; simp [firstCols]⟩
    rw [isGeneralizedOrthogonal_def]; obtain ⟨h1, h2⟩ := hX
    have hid : Fin.castLE (Nat.succ_le_succ (le_rfl : m ≤ m)) = id := by ext; simp
    simpa [hid] using And.intro h1 h2
  | succ d ih =>
    have hlt : m < n := by omega
    obtain ⟨Y, hY, hYX⟩ := extend_isPlaneFrame_step hlt hk hX
    obtain ⟨G, hG, hGY⟩ := ih hY (by omega)
    exact ⟨G, hG, by rw [← hYX, ← hGY]; ext; simp [firstCols]⟩

/-- The projective $m$-plane locus in $\mathbb{B}^n$ spanned by the columns of $X$. -/
def planeLocus (k : Fin n → ℝ) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    Set (Projectivization ℝ (Fin (n + 1) → ℝ)) :=
  {p ∈ unitBall k |
    ∃ (u : Fin (m + 1) → ℝ) (hu : X *ᵥ u ≠ 0), p = Projectivization.mk ℝ (X *ᵥ u) hu}

theorem planeLocus_def (k : Fin n → ℝ) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeLocus k X =
      {p ∈ unitBall k |
        ∃ (u : Fin (m + 1) → ℝ) (hu : X *ᵥ u ≠ 0), p = Projectivization.mk ℝ (X *ᵥ u) hu} := by
  rfl

@[simp, grind =] theorem mem_planeLocus_iff {k : Fin n → ℝ}
    {X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} {p : Projectivization ℝ (Fin (n + 1) → ℝ)} :
    p ∈ planeLocus k X ↔ p ∈ unitBall k ∧
      ∃ (u : Fin (m + 1) → ℝ) (hu : X *ᵥ u ≠ 0), p = Projectivization.mk ℝ (X *ᵥ u) hu := by rfl

/-- For any generalized orthogonal transformation $G$, the image of the embedded $m$-dimensional
unit ball `unitBall (initChar hm k)` under $G$ equals `planeLocus k (firstCols hm G)`. -/
theorem IsGeneralizedOrthogonal.image_unitBall_eq_planeLocus {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G)
    (hk : IsCharTuple k) (hm : m ≤ n) :
    (Projectivization.map G.mulVecLin (hG.mulVecLin_injective hk) ∘
        Projectivization.map (embedVecLin hm) (injective_embedVecLin hm)) ''
      unitBall (initChar hm k) = planeLocus k (firstCols hm G) := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [Function.comp_apply, mem_planeLocus_iff]
    refine ⟨hG.map_mem_unitBall hk (map_embedVec_mem_unitBall hm k hq), ?_⟩
    induction q using Projectivization.ind with
    | h u hu =>
      have hu' : firstCols hm G *ᵥ u ≠ 0 := by
        rw [← mulVec_embedVec_eq_firstCols_mulVec]; intro h0
        exact hu (injective_embedVec hm (by simpa using hG.mulVecLin_injective hk (by simpa)))
      exact ⟨u, hu', by
        rw [Projectivization.map_mk, Projectivization.map_mk]
        exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
          ⟨1, by simp [embedVecLin_apply, mulVec_embedVec_eq_firstCols_mulVec]⟩⟩
  · rintro ⟨hp_ball, u, hu', rfl⟩
    have hu : u ≠ 0 := fun h0 ↦ hu' (by simp [h0])
    refine ⟨Projectivization.mk ℝ u hu, ?_, ?_⟩
    · rw [mem_unitBall_mk_iff] at hp_ball ⊢
      rwa [← vecDot_embedVec hm k, ← hG.vecDot_mulVec hk, mulVec_embedVec_eq_firstCols_mulVec]
    · simp only [Function.comp_apply, Projectivization.map_mk]
      exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        ⟨1, by simp [embedVecLin_apply, mulVec_embedVec_eq_firstCols_mulVec]⟩

/-- A subset of $\mathbb{PR}^n$ is the image of `unitBall (initChar hm k)` under a generalized
orthogonal transformation if and only if it is `planeLocus k X` for some plane frame $X$. -/
theorem exists_isGeneralizedOrthogonal_image_unitBall_iff_exists_isPlaneFrame
    {k : Fin n → ℝ} (hk : IsCharTuple k) (hm : m ≤ n)
    (S : Set (Projectivization ℝ (Fin (n + 1) → ℝ))) :
    (∃ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hG : IsGeneralizedOrthogonal k G),
      (Projectivization.map G.mulVecLin (hG.mulVecLin_injective hk) ∘
          Projectivization.map (embedVecLin hm) (injective_embedVecLin hm)) ''
        unitBall (initChar hm k) = S) ↔
      ∃ X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ, IsPlaneFrame hm k X ∧ planeLocus k X = S := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨firstCols hm G, hG.isPlaneFrame_firstCols hm,
      (hG.image_unitBall_eq_planeLocus hk hm).symm⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨G, hG, rfl⟩ := hX.exists_isGeneralizedOrthogonal_firstCols hk
    exact ⟨G, hG, hG.image_unitBall_eq_planeLocus hk hm⟩

/-! ### 2. Plücker minors, plane dot/cross products, Lagrange identity, and specializations -/

/-- Every order embedding `I : Fin a ↪o Fin b` satisfies `(I p : ℕ) + (q - p) ≤ I q` for `p ≤ q`. -/
theorem orderEmb_add_le {a b : ℕ} (I : Fin a ↪o Fin b) {p q : Fin a} (hpq : p ≤ q) :
    (I p : ℕ) + ((q : ℕ) - (p : ℕ)) ≤ (I q : ℕ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (p : ℕ) ≤ (q : ℕ) from hpq)
  induction d generalizing p with
  | zero =>
    have hpq_eq : (p : ℕ) = (q : ℕ) := by omega
    have hpq' : p = q := Fin.ext hpq_eq
    subst hpq'; simp
  | succ d ih =>
    have hp1 : (p : ℕ) + 1 < a := by have := q.isLt; omega
    let p' : Fin a := ⟨(p : ℕ) + 1, hp1⟩
    have hlt : (I p : ℕ) < (I p' : ℕ) := I.strictMono (show p < p' by simp [Fin.lt_def, p'])
    have hle : p' ≤ q := by simp [Fin.le_def, p']; omega
    have hd' : (q : ℕ) = (p' : ℕ) + d := by simp [p']; omega
    have hih := ih hle hd'
    have hp'_val : (p' : ℕ) = (p : ℕ) + 1 := rfl
    omega

/-- Every order embedding `I : Fin a ↪o Fin b` satisfies `(p : ℕ) ≤ (I p : ℕ)`. -/
theorem orderEmb_id_le {a b : ℕ} (I : Fin a ↪o Fin b) (p : Fin a) : (p : ℕ) ≤ (I p : ℕ) := by
  let z : Fin a := ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  have hz : z ≤ p := Nat.zero_le (p : ℕ)
  have h := orderEmb_add_le I hz
  change (I z : ℕ) + ((p : ℕ) - 0) ≤ (I p : ℕ) at h
  omega

/-- $(m + 1) \times (m + 1)$ minor $X_{i_0 \dots i_m} = \det(X_{I, \mathrm{id}})$. -/
def planeMinor (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) (I : Fin (m + 1) ↪o Fin (n + 1)) : ℝ :=
  (X.submatrix I id).det

theorem planeMinor_def (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    (I : Fin (m + 1) ↪o Fin (n + 1)) : planeMinor X I = (X.submatrix I id).det := by rfl

@[simp, grind =] theorem planeMinor_mul_right (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (I : Fin (m + 1) ↪o Fin (n + 1)) :
    planeMinor (X * R) I = planeMinor X I * R.det := by
  rw [planeMinor_def, planeMinor_def, ← Matrix.det_mul]
  congr 1

/-- Symbolically cancelled Plücker weight $\prod_{p=0}^m \kappa(p, i_p)$ for repaired Eq. (8). -/
def planeWeight (k : Fin n → ℝ) (I : Fin (m + 1) ↪o Fin (n + 1)) : ℝ :=
  ∏ p : Fin (m + 1), relChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩ (I p)

theorem planeWeight_def (k : Fin n → ℝ) (I : Fin (m + 1) ↪o Fin (n + 1)) :
    planeWeight k I = ∏ p : Fin (m + 1),
      relChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩ (I p) := by rfl

/-- When $K_p \ne 0$ for all $0 \le p \le m$, `planeWeight k I` equals
$\prod_{p=0}^m K_{i_p}/K_p$. -/
theorem planeWeight_eq_prod_div_of_ne_zero {k : Fin n → ℝ}
    (hcum : ∀ (p : Fin (m + 1)) (hp : (p : ℕ) < n + 1), cumChar k ⟨p, hp⟩ ≠ 0)
    (I : Fin (m + 1) ↪o Fin (n + 1)) :
    planeWeight k I = ∏ p : Fin (m + 1),
      cumChar k (I p) / cumChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩ := by
  rw [planeWeight_def]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  let p' : Fin (n + 1) := ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩
  rw [eq_div_iff (hcum p p'.isLt), mul_comm]
  exact (cumChar_eq_cumChar_mul_relChar k (orderEmb_id_le I p)).symm

/-- Repaired Cayley–Klein plane dot product $X \odot Y$ (repaired Eq. (8), including $p = 0$). -/
def planeDot (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  ∑ I : Fin (m + 1) ↪o Fin (n + 1), planeMinor X I * planeMinor Y I * planeWeight k I

theorem planeDot_def (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeDot k X Y =
      ∑ I : Fin (m + 1) ↪o Fin (n + 1), planeMinor X I * planeMinor Y I * planeWeight k I := by rfl

/-- Symmetry of `planeDot`. -/
theorem planeDot_symm (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeDot k X Y = planeDot k Y X :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right-multiplication of plane matrices scales `planeDot` by $\det R \cdot \det S$. -/
theorem planeDot_mul_right (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    (R S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    planeDot k (X * R) (Y * S) = R.det * S.det * planeDot k X Y := by
  simp only [planeDot_def, planeMinor_mul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symbolically cancelled pair weight for `planeCrossSq` ($m < n$), cancelling one factor of
$k_{m+1}$ from $\max(i_m, j_m) \ge m + 1$ whenever $I \ne J$. -/
def planeCrossWeight (hm : m < n) (k : Fin n → ℝ) (I J : Fin (m + 1) ↪o Fin (n + 1)) : ℝ :=
  (∏ p : Fin m,
    relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩ (I p.castSucc) *
      relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
        (J p.castSucc)) *
    relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
    relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ (max (I (Fin.last m)) (J (Fin.last m)))

theorem planeCrossWeight_def (hm : m < n) (k : Fin n → ℝ) (I J : Fin (m + 1) ↪o Fin (n + 1)) :
    planeCrossWeight hm k I J =
      (∏ p : Fin m,
        relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
            (I p.castSucc) *
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
            (J p.castSucc)) *
        relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
        relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ (max (I (Fin.last m)) (J (Fin.last m))) := by rfl

theorem eq_castLEOrderEmb_of_last_le {hm : m ≤ n} {I : Fin (m + 1) ↪o Fin (n + 1)}
    (hlast : (I (Fin.last m) : ℕ) ≤ m) :
    I = Fin.castLEOrderEmb (Nat.succ_le_succ hm) := by
  ext p; simp only [Fin.castLEOrderEmb_apply, Fin.val_castLE]
  have h1 := orderEmb_id_le I p
  have h2 := orderEmb_add_le I (Fin.le_last p)
  simp only [Fin.val_last] at h2; omega

private lemma relChar_succ_left_eq_mul (hm : m < n) (k : Fin n → ℝ) {b : Fin (n + 1)}
    (hb : (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (n + 1)) ≤ b) :
    relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ b =
      k ⟨m, hm⟩ * relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ b := by
  have hle : (⟨m, Nat.lt_succ_of_le hm.le⟩ : Fin (n + 1)) ≤ ⟨m + 1, Nat.succ_lt_succ hm⟩ :=
    Nat.le_succ m
  rw [← relChar_mul_relChar k hle hb]; congr 1
  rw [relChar_def, Finset.prod_eq_single ⟨m, hm⟩]
  · simp
  · intro j _ hjm
    have hjne : (j : ℕ) ≠ m := fun e ↦ hjm (Fin.ext e)
    have hfalse : ¬ (m ≤ (j : ℕ) ∧ (j : ℕ) < m + 1) := by omega
    simp only [hfalse, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplying `planeCrossWeight` by $k_{m+1}$ recovers `planeWeight k I * planeWeight k J`
whenever $I \ne J$. -/
theorem mul_planeCrossWeight_eq_of_ne (hm : m < n) (k : Fin n → ℝ)
    {I J : Fin (m + 1) ↪o Fin (n + 1)} (hne : I ≠ J) :
    k ⟨m, hm⟩ * planeCrossWeight hm k I J = planeWeight k I * planeWeight k J := by
  have hmax : (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (n + 1)) ≤
      max (I (Fin.last m)) (J (Fin.last m)) := by
    by_contra hlt
    have hle : (max (I (Fin.last m)) (J (Fin.last m)) : ℕ) ≤ m := by
      simp only [Fin.not_le] at hlt; exact Nat.le_of_lt_succ hlt
    have hI : I = Fin.castLEOrderEmb (Nat.succ_le_succ hm.le) :=
      eq_castLEOrderEmb_of_last_le (hm := hm.le) ((le_max_left _ _).trans hle)
    have hJ : J = Fin.castLEOrderEmb (Nat.succ_le_succ hm.le) :=
      eq_castLEOrderEmb_of_last_le (hm := hm.le) ((le_max_right _ _).trans hle)
    exact hne (hI.trans hJ.symm)
  have hprod_mm : relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
      relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (max (I (Fin.last m)) (J (Fin.last m))) =
      relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (I (Fin.last m)) *
      relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (J (Fin.last m)) := by
    rcases le_total (I (Fin.last m)) (J (Fin.last m)) with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji, mul_comm]
  rw [planeCrossWeight_def, planeWeight_def, planeWeight_def, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
  have hr : k ⟨m, hm⟩ *
      relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ (max (I (Fin.last m)) (J (Fin.last m))) =
      relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (max (I (Fin.last m)) (J (Fin.last m))) :=
    (relChar_succ_left_eq_mul hm k hmax).symm
  have hLHS_simp :
      ((∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
              (I p.castSucc)) *
        (∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
              (J p.castSucc))) =
      (∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p.castSucc) (I p.castSucc).isLt⟩
            (I p.castSucc)) *
        (∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le J p.castSucc) (J p.castSucc).isLt⟩
            (J p.castSucc)) := rfl
  calc k ⟨m, hm⟩ * (((∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
              (I p.castSucc)) *
        (∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
              (J p.castSucc))) *
          relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
          relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ (max (I (Fin.last m)) (J (Fin.last m))))
      = ((∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
              (I p.castSucc)) *
        (∏ p : Fin m,
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
              (J p.castSucc))) *
          (relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
            (k ⟨m, hm⟩ * relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩
              (max (I (Fin.last m)) (J (Fin.last m))))) := by ring
    _ = ((∏ p : Fin m,
            relChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p.castSucc) (I p.castSucc).isLt⟩
              (I p.castSucc)) *
          relChar k ⟨m, Nat.lt_of_le_of_lt (orderEmb_id_le I (Fin.last m)) (I (Fin.last m)).isLt⟩
            (I (Fin.last m))) *
        ((∏ p : Fin m,
            relChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le J p.castSucc) (J p.castSucc).isLt⟩
              (J p.castSucc)) *
          relChar k ⟨m, Nat.lt_of_le_of_lt (orderEmb_id_le J (Fin.last m)) (J (Fin.last m)).isLt⟩
            (J (Fin.last m))) := by
        rw [hr, hprod_mm, hLHS_simp]; ring

/-- Repaired squared Cayley–Klein plane cross product (repaired Eq. (9), symbolically cancelled). -/
def planeCrossSq (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : ℝ := by
  classical
  exact if hm : m < n then
    ∑ I : Fin (m + 1) ↪o Fin (n + 1), ∑ J : Fin (m + 1) ↪o Fin (n + 1),
      if toLex (I : Fin (m + 1) → Fin (n + 1)) < toLex (J : Fin (m + 1) → Fin (n + 1)) then
        (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
          planeCrossWeight hm k I J
      else 0
  else 0

theorem planeCrossSq_def (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCrossSq k X Y = by
      classical
      exact if hm : m < n then
        ∑ I : Fin (m + 1) ↪o Fin (n + 1), ∑ J : Fin (m + 1) ↪o Fin (n + 1),
          if toLex (I : Fin (m + 1) → Fin (n + 1)) < toLex (J : Fin (m + 1) → Fin (n + 1)) then
            (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
              planeCrossWeight hm k I J
          else 0
      else 0 := by rfl

/-- Repaired Cayley–Klein plane cross product
$X \otimes Y = \sqrt{\mathrm{planeCrossSq}\,k\,X\,Y}$. -/
def planeCross (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  Real.sqrt (planeCrossSq k X Y)

theorem planeCross_def (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCross k X Y = Real.sqrt (planeCrossSq k X Y) := by rfl

/-- Symmetry of `planeCrossSq`. -/
theorem planeCrossSq_symm (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCrossSq k X Y = planeCrossSq k Y X := by
  classical
  rw [planeCrossSq_def, planeCrossSq_def]; split_ifs
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> [ring; rfl]
  · rfl

/-- Symmetry of `planeCross`. -/
theorem planeCross_symm (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCross k X Y = planeCross k Y X := by rw [planeCross_def, planeCross_def, planeCrossSq_symm]

@[simp, grind =] theorem planeCrossSq_self (k : Fin n → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : planeCrossSq k X X = 0 := by
  classical
  rw [planeCrossSq_def]; split_ifs
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring
  · rfl

@[simp, grind =] theorem planeCross_self (k : Fin n → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : planeCross k X X = 0 := by
  simp [planeCross_def]

/-- Right-multiplication of plane matrices scales `planeCrossSq` by $(\det R)^2 (\det S)^2$. -/
theorem planeCrossSq_mul_right (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    (R S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    planeCrossSq k (X * R) (Y * S) = R.det ^ 2 * S.det ^ 2 * planeCrossSq k X Y := by
  classical
  rw [planeCrossSq_def, planeCrossSq_def]; split_ifs
  · simp_rw [Finset.mul_sum, planeMinor_mul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  · ring

/-- When $k_{m+1} \ne 0$ and $K_p \ne 0$ ($0 \le p \le m$), `planeCrossSq` equals the uncancelled
quotient formula of repaired Equation (9). -/
theorem planeCrossSq_eq_div_of_ne_zero {k : Fin n → ℝ} (hm : m < n) (hkm : k ⟨m, hm⟩ ≠ 0)
    (hcum : ∀ (p : Fin (m + 1)) (hp : (p : ℕ) < n + 1), cumChar k ⟨p, hp⟩ ≠ 0)
    (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCrossSq k X Y = by
      classical
      exact (∑ I : Fin (m + 1) ↪o Fin (n + 1), ∑ J : Fin (m + 1) ↪o Fin (n + 1),
        if toLex (I : Fin (m + 1) → Fin (n + 1)) < toLex (J : Fin (m + 1) → Fin (n + 1)) then
          (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
            ∏ p : Fin (m + 1),
              (cumChar k (I p) * cumChar k (J p)) /
                cumChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩ ^ 2
        else 0) / k ⟨m, hm⟩ := by
  classical
  rw [planeCrossSq_def, dite_eq_left_of_eq_true (eq_true hm), eq_div_iff hkm, mul_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  split_ifs with hlt
  · have hne : I ≠ J := fun e ↦ lt_irrefl _ (e ▸ hlt)
    have hw : k ⟨m, hm⟩ * planeCrossWeight hm k I J =
        ∏ p : Fin (m + 1), (cumChar k (I p) * cumChar k (J p)) /
          cumChar k ⟨p, Nat.lt_of_le_of_lt (orderEmb_id_le I p) (I p).isLt⟩ ^ 2 := by
      rw [mul_planeCrossWeight_eq_of_ne hm k hne, planeWeight_eq_prod_div_of_ne_zero hcum I,
        planeWeight_eq_prod_div_of_ne_zero hcum J, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by ring
    calc k ⟨m, hm⟩ * ((planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
            planeCrossWeight hm k I J)
        = (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
            (k ⟨m, hm⟩ * planeCrossWeight hm k I J) := by ring
      _ = _ := by rw [hw]
  · ring

private lemma lagrange_sum_lex {α : Type*} [Fintype α] {lt : α → α → Prop}
    (hirr : ∀ a, ¬ lt a a) (hasym : ∀ a b, lt a b → ¬ lt b a)
    (htrich : ∀ a b, a ≠ b → lt a b ∨ lt b a) (w x y : α → ℝ) :
    (∑ a : α, x a * y a * w a) ^ 2 +
      (∑ a : α, ∑ b : α,
        by classical exact if lt a b then (x a * y b - x b * y a) ^ 2 * (w a * w b) else 0) =
      (∑ a : α, x a * x a * w a) * (∑ b : α, y b * y b * w b) := by
  classical
  let f : α → α → ℝ := fun a b ↦ (x a * y b - x b * y a) ^ 2 * (w a * w b)
  have hsplit : ∀ a b, f a b = (if lt a b then f a b else 0) + (if lt b a then f a b else 0) :=
    fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp [f, hirr]
      · rcases htrich a b hab with h1 | h2
        · simp [h1, hasym a b h1]
        · simp [h2, hasym b a h2]
  have hswap : (∑ a, ∑ b, if lt b a then f a b else 0) = ∑ a, ∑ b, if lt a b then f a b else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> [(simp only [f]; ring); rfl]
  have hdouble : 2 * (∑ a, ∑ b, if lt a b then f a b else 0) = ∑ a, ∑ b, f a b := by
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsplit a b]
    simp_rw [Finset.sum_add_distrib]; linarith [hswap]
  let g : α → α → ℝ := fun a b ↦ (x a ^ 2 * y b ^ 2 - x a * y a * x b * y b) * (w a * w b)
  have hdiff1 : (∑ a, x a * x a * w a) * (∑ b, y b * y b * w b) -
      (∑ a, x a * y a * w a) ^ 2 = ∑ a, ∑ b, g a b := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [g]; ring
  have hdiff2 : 2 * (∑ a, ∑ b, g a b) = ∑ a, ∑ b, f a b := by
    have hfg : ∀ a b, f a b = g a b + g b a := fun a b ↦ by simp only [f, g]; ring
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hfg a b]
    simp_rw [Finset.sum_add_distrib]; rw [← Finset.sum_comm (f := fun b a ↦ g b a)]; ring
  have hdouble' : (2 * ∑ a : α, ∑ b : α, if lt a b then f a b else 0) = 2 * ∑ a, ∑ b, g a b :=
    hdouble.trans hdiff2.symm
  have hcross : (∑ a : α, ∑ b : α, if lt a b then f a b else 0) = ∑ a, ∑ b, g a b := by linarith
  change (∑ a : α, x a * y a * w a) ^ 2 + (∑ a : α, ∑ b : α, if lt a b then f a b else 0) = _
  linarith [hcross, hdiff1]

/-- Unconditional Cayley–Klein plane Lagrange identity
$(X \odot Y)^2 + k_{m+1}\,\mathrm{planeCrossSq}(k, X, Y) = (X \odot X)(Y \odot Y)$. -/
theorem planeDot_sq_add_mul_planeCrossSq (k : Fin n → ℝ)
    (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeDot k X Y ^ 2 + (if hm : m < n then k ⟨m, hm⟩ else 0) * planeCrossSq k X Y =
      planeDot k X X * planeDot k Y Y := by
  classical
  let ltEmb : (Fin (m + 1) ↪o Fin (n + 1)) → (Fin (m + 1) ↪o Fin (n + 1)) → Prop :=
    fun I J ↦ toLex (I : Fin (m + 1) → Fin (n + 1)) < toLex (J : Fin (m + 1) → Fin (n + 1))
  have hmul : (if hm : m < n then k ⟨m, hm⟩ else 0) * planeCrossSq k X Y =
      ∑ I : Fin (m + 1) ↪o Fin (n + 1), ∑ J : Fin (m + 1) ↪o Fin (n + 1),
        if ltEmb I J then
          (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
            (planeWeight k I * planeWeight k J)
        else 0 := by
    by_cases hm : m < n
    · simp only [hm, ↓reduceDIte, planeCrossSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      change k ⟨m, hm⟩ * (if ltEmb I J then _ else 0) = if ltEmb I J then _ else 0
      split_ifs with hlt
      · have hne : I ≠ J := fun e ↦ lt_irrefl _ (e ▸ hlt)
        rw [← mul_planeCrossWeight_eq_of_ne hm k hne]; ring
      · ring
    · simp only [hm, ↓reduceDIte, zero_mul]; symm
      refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
      have hcard : m + 1 ≤ n + 1 := by
        simpa using Fintype.card_le_of_embedding I.toEmbedding
      obtain rfl : m = n := by omega
      have hIJ : I = J := by
        rw [eq_castLEOrderEmb_of_last_le (hm := le_rfl) (Nat.le_of_lt_succ (I _).isLt),
          eq_castLEOrderEmb_of_last_le (hm := le_rfl) (Nat.le_of_lt_succ (J _).isLt)]
      subst hIJ
      have hnot : ¬ ltEmb I I := lt_irrefl _
      simp [hnot]
  rw [hmul, planeDot_def, planeDot_def, planeDot_def]
  exact lagrange_sum_lex
    (fun I ↦ (lt_irrefl _ : ¬ ltEmb I I))
    (fun I J (h : ltEmb I J) ↦ (lt_asymm h : ¬ ltEmb J I))
    (fun I J hne ↦ by
      rcases lt_trichotomy (toLex (I : Fin (m + 1) → Fin (n + 1)))
          (toLex (J : Fin (m + 1) → Fin (n + 1))) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact absurd (DFunLike.coe_injective (toLex.injective heq)) hne
      · exact Or.inr hgt)
    (planeWeight k) (planeMinor X) (planeMinor Y)

/-- Plane Lagrange identity in terms of $(X \otimes Y)^2$ when `0 ≤ planeCrossSq k X Y`. -/
theorem planeDot_sq_add_mul_planeCross_sq (k : Fin n → ℝ)
    {X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} (h : 0 ≤ planeCrossSq k X Y) :
    planeDot k X Y ^ 2 + (if hm : m < n then k ⟨m, hm⟩ else 0) * planeCross k X Y ^ 2 =
      planeDot k X X * planeDot k Y Y := by
  rw [planeCross_def, Real.sq_sqrt h, planeDot_sq_add_mul_planeCrossSq]

/-- Column-matrix representation of a vector $x \in \mathbb{R}^{n+1}$ as a $0$-plane ($m = 0$). -/
def colMatrix (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ x i

theorem colMatrix_def (x : Fin (n + 1) → ℝ) : colMatrix x = Matrix.of fun i _ ↦ x i := by rfl

@[simp, grind =] theorem colMatrix_apply (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (j : Fin 1) :
    colMatrix x i j = x i := by rfl

private def fin1OrderEmbEquiv (n : ℕ) : Fin (n + 1) ≃ (Fin 1 ↪o Fin (n + 1)) where
  toFun i := OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b hab ↦
    absurd (Subsingleton.elim a b) hab.ne
  invFun I := I 0
  left_inv _ := rfl
  right_inv I := by ext p; fin_cases p; rfl

/-- At $m = 0$, `planeDot` on `colMatrix` coincides identically with `vecDot`. -/
@[simp, grind =] theorem planeDot_colMatrix (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    planeDot k (colMatrix x) (colMatrix y) = vecDot k x y := by
  rw [planeDot_def, vecDot_def, ← Equiv.sum_comp (fin1OrderEmbEquiv n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmX : planeMinor (colMatrix x) (fin1OrderEmbEquiv n i) = x i := by
    rw [planeMinor_def, Matrix.det_fin_one]
    exact rfl
  have hmY : planeMinor (colMatrix y) (fin1OrderEmbEquiv n i) = y i := by
    rw [planeMinor_def, Matrix.det_fin_one]
    exact rfl
  have hw : planeWeight k (fin1OrderEmbEquiv n i) = cumChar k i := by
    rw [planeWeight_def, Fin.prod_univ_one]
    change relChar k 0 i = cumChar k i
    exact relChar_zero_left k i
  rw [hmX, hmY, hw]; ring

/-- At $m = 0$, `planeCrossSq` on `colMatrix` coincides identically with `vecCrossSq`. -/
@[simp, grind =] theorem planeCrossSq_colMatrix (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    planeCrossSq k (colMatrix x) (colMatrix y) = vecCrossSq k x y := by
  classical
  rw [planeCrossSq_def, vecCrossSq_def]; split_ifs with hn
  · rw [← Equiv.sum_comp (fin1OrderEmbEquiv n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp (fin1OrderEmbEquiv n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlex : (toLex ((fin1OrderEmbEquiv n i : Fin 1 → Fin (n + 1))) <
        toLex ((fin1OrderEmbEquiv n j : Fin 1 → Fin (n + 1)))) ↔ i < j := by
      have hf : (fin1OrderEmbEquiv n i : Fin 1 → Fin (n + 1)) = fun _ ↦ i := rfl
      have hg : (fin1OrderEmbEquiv n j : Fin 1 → Fin (n + 1)) = fun _ ↦ j := rfl
      rw [hf, hg]
      exact Pi.Lex.lt_iff_of_unique
    rw [if_congr hlex rfl rfl]; split_ifs with hij
    · have hmX_i : planeMinor (colMatrix x) (fin1OrderEmbEquiv n i) = x i := by
        rw [planeMinor_def, Matrix.det_fin_one]; exact rfl
      have hmX_j : planeMinor (colMatrix x) (fin1OrderEmbEquiv n j) = x j := by
        rw [planeMinor_def, Matrix.det_fin_one]; exact rfl
      have hmY_i : planeMinor (colMatrix y) (fin1OrderEmbEquiv n i) = y i := by
        rw [planeMinor_def, Matrix.det_fin_one]; exact rfl
      have hmY_j : planeMinor (colMatrix y) (fin1OrderEmbEquiv n j) = y j := by
        rw [planeMinor_def, Matrix.det_fin_one]; exact rfl
      have hw : planeCrossWeight hn k (fin1OrderEmbEquiv n i) (fin1OrderEmbEquiv n j) =
          cumChar k i * relChar k ⟨1, Nat.succ_lt_succ hn⟩ j := by
        rw [planeCrossWeight_def, Fin.prod_univ_zero, one_mul]
        have hi0 : fin1OrderEmbEquiv n i (Fin.last 0) = i := rfl
        have hj0 : fin1OrderEmbEquiv n j (Fin.last 0) = j := rfl
        rw [hi0, hj0, min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]
        change relChar k 0 i * relChar k ⟨1, Nat.succ_lt_succ hn⟩ j = _
        rw [relChar_zero_left]
      rw [hmX_i, hmX_j, hmY_i, hmY_j, hw]; ring
    · rfl
  · rfl

/-- At $m = 0$, `planeCross` on `colMatrix` coincides identically with `vecCross`. -/
@[simp, grind =] theorem planeCross_colMatrix (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    planeCross k (colMatrix x) (colMatrix y) = vecCross k x y := by
  rw [planeCross_def, vecCross_def, planeCrossSq_colMatrix]

/-- Plücker 3-vector $(X_{01}, X_{02}, X_{12})$ of a line frame
$X \in M_{3 \times 2}(\mathbb{R})$. -/
def pluckerVec2 (X : Matrix (Fin 3) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![X 0 0 * X 1 1 - X 0 1 * X 1 0, X 0 0 * X 2 1 - X 0 1 * X 2 0, X 1 0 * X 2 1 - X 1 1 * X 2 0]

theorem pluckerVec2_def (X : Matrix (Fin 3) (Fin 2) ℝ) :
    pluckerVec2 X = ![X 0 0 * X 1 1 - X 0 1 * X 1 0,
      X 0 0 * X 2 1 - X 0 1 * X 2 0, X 1 0 * X 2 1 - X 1 1 * X 2 0] := by rfl

@[simp, grind =] theorem pluckerVec2_zero (X : Matrix (Fin 3) (Fin 2) ℝ) :
    pluckerVec2 X 0 = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by rfl

@[simp, grind =] theorem pluckerVec2_one (X : Matrix (Fin 3) (Fin 2) ℝ) :
    pluckerVec2 X 1 = X 0 0 * X 2 1 - X 0 1 * X 2 0 := by rfl

@[simp, grind =] theorem pluckerVec2_two (X : Matrix (Fin 3) (Fin 2) ℝ) :
    pluckerVec2 X 2 = X 1 0 * X 2 1 - X 1 1 * X 2 0 := by rfl

private def embFin2Fin3 : Fin 3 ≃ (Fin 2 ↪o Fin 3) where
  toFun
    | 0 => OrderEmbedding.ofStrictMono ![0, 1] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; decide)
    | 1 => OrderEmbedding.ofStrictMono ![0, 2] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; decide)
    | 2 => OrderEmbedding.ofStrictMono ![1, 2] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; decide)
  invFun I := if (I 0 : ℕ) = 0 then (if (I 1 : ℕ) = 1 then 0 else 1) else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv I := by
    have hlt : (I 0 : ℕ) < (I 1 : ℕ) := I.strictMono (by decide)
    have h0 := (I 0).isLt; have h1 := (I 1).isLt
    rcases (by omega : ((I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = 1) ∨
        ((I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = 2) ∨ ((I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 2)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [ha, hb, ↓reduceIte]; ext p; fin_cases p <;> [exact ha.symm; exact hb.symm]
    · simp only [ha, hb, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      ext p; fin_cases p <;> [exact ha.symm; exact hb.symm]
    · simp only [ha, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      ext p; fin_cases p <;> [exact ha.symm; exact hb.symm]

private lemma planeMinor_embFin2Fin3 (X : Matrix (Fin 3) (Fin 2) ℝ) (i : Fin 3) :
    planeMinor X (embFin2Fin3 i) = pluckerVec2 X i := by
  fin_cases i <;>
    (rw [planeMinor_def, Matrix.det_fin_two]; simp [embFin2Fin3, pluckerVec2])

private lemma toLex_embFin2Fin3_lt_iff (i j : Fin 3) :
    toLex (embFin2Fin3 i : Fin 2 → Fin 3) < toLex (embFin2Fin3 j : Fin 2 → Fin 3) ↔ i < j := by
  fin_cases i <;> fin_cases j
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, fun q hq ↦ by
      have hq0 : q = 0 := Fin.ext (by omega); subst hq0; rfl, by decide⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, fun q hq ↦ absurd hq (Nat.not_lt_zero _), by decide⟩⟩
  · exact ⟨fun ⟨p, hp, hlt⟩ ↦ by
      exfalso; fin_cases p
      · exact absurd hlt (lt_irrefl _)
      · have := hp 0 (by decide); exact absurd hlt (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, fun q hq ↦ absurd hq (Nat.not_lt_zero _), by decide⟩⟩
  · exact ⟨fun ⟨p, hp, hlt⟩ ↦ by
      exfalso; fin_cases p
      · exact absurd hlt (by decide)
      · have := hp 0 (by decide); exact absurd this (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun ⟨p, hp, hlt⟩ ↦ by
      exfalso; fin_cases p
      · exact absurd hlt (by decide)
      · have := hp 0 (by decide); exact absurd this (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

/-- Plücker duality for `planeDot` on lines in $\mathbb{B}^2$ ($n = 2, m = 1$):
`planeDot k X Y` equals `vecDot ![k 1, k 0] (pluckerVec2 X) (pluckerVec2 Y)`. -/
theorem planeDot_fin2_eq_vecDot_swap (k : Fin 2 → ℝ) (X Y : Matrix (Fin 3) (Fin 2) ℝ) :
    planeDot k X Y = vecDot ![k 1, k 0] (pluckerVec2 X) (pluckerVec2 Y) := by
  rw [planeDot_def, vecDot_def, ← Equiv.sum_comp embFin2Fin3]
  simp only [Fin.sum_univ_three, planeMinor_embFin2Fin3]
  have hw0 : planeWeight k (embFin2Fin3 0) = 1 := by
    simp [planeWeight_def, Fin.prod_univ_two, relChar_def, embFin2Fin3]
  have hw1 : planeWeight k (embFin2Fin3 1) = k 1 := by
    simp [planeWeight_def, Fin.prod_univ_two, relChar_def, embFin2Fin3]
  have hw2 : planeWeight k (embFin2Fin3 2) = k 0 * k 1 := by
    simp [planeWeight_def, Fin.prod_univ_two, relChar_def, embFin2Fin3]
  have hc0 : cumChar ![k 1, k 0] 0 = 1 := by simp [cumChar_def]
  have hc1 : cumChar ![k 1, k 0] 1 = k 1 := by simp [cumChar_def]
  have hc2 : cumChar ![k 1, k 0] 2 = k 1 * k 0 := by simp [cumChar_def, Fin.prod_univ_two]
  rw [hw0, hw1, hw2]
  have hrhs : ∑ i : Fin 3, cumChar ![k 1, k 0] i * (pluckerVec2 X i * pluckerVec2 Y i) =
      1 * (pluckerVec2 X 0 * pluckerVec2 Y 0) + k 1 * (pluckerVec2 X 1 * pluckerVec2 Y 1) +
        (k 1 * k 0) * (pluckerVec2 X 2 * pluckerVec2 Y 2) := by
    rw [Fin.sum_univ_three, hc0, hc1, hc2]
  rw [hrhs]; ring

/-- Plücker duality for `planeCrossSq` on lines in $\mathbb{B}^2$ ($n = 2, m = 1$):
`planeCrossSq k X Y` equals `vecCrossSq ![k 1, k 0] (pluckerVec2 X) (pluckerVec2 Y)`. -/
theorem planeCrossSq_fin2_eq_vecCrossSq_swap (k : Fin 2 → ℝ) (X Y : Matrix (Fin 3) (Fin 2) ℝ) :
    planeCrossSq k X Y = vecCrossSq ![k 1, k 0] (pluckerVec2 X) (pluckerVec2 Y) := by
  classical
  rw [planeCrossSq_def, vecCrossSq_def, dite_eq_left_of_eq_true (eq_true (by decide : 1 < 2)),
    dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2))]
  rw [← Equiv.sum_comp embFin2Fin3]
  simp_rw [← Equiv.sum_comp embFin2Fin3, if_congr (toLex_embFin2Fin3_lt_iff _ _) rfl rfl,
    planeMinor_embFin2Fin3]
  simp only [Fin.sum_univ_three]
  have hcw01 : planeCrossWeight (by decide : 1 < 2) k (embFin2Fin3 0) (embFin2Fin3 1) = 1 := by
    simp [planeCrossWeight_def, relChar_def, Fin.prod_univ_two, embFin2Fin3]
  have hcw02 : planeCrossWeight (by decide : 1 < 2) k (embFin2Fin3 0) (embFin2Fin3 2) = k 0 := by
    simp [planeCrossWeight_def, relChar_def, Fin.prod_univ_two, embFin2Fin3]
  have hcw12 : planeCrossWeight (by decide : 1 < 2) k (embFin2Fin3 1) (embFin2Fin3 2) =
      k 0 * k 1 := by
    simp [planeCrossWeight_def, relChar_def, Fin.prod_univ_two, embFin2Fin3]
  have hr01 : cumChar ![k 1, k 0] 0 * relChar ![k 1, k 0] ⟨1, by decide⟩ 1 = 1 := by
    simp [cumChar_def]
  have hr02 : cumChar ![k 1, k 0] 0 * relChar ![k 1, k 0] ⟨1, by decide⟩ 2 = k 0 := by
    simp [cumChar_def, relChar_def, Fin.prod_univ_two]
  have hr12 : cumChar ![k 1, k 0] 1 * relChar ![k 1, k 0] ⟨1, by decide⟩ 2 = k 1 * k 0 := by
    simp [cumChar_def, relChar_def, Fin.prod_univ_two]
  have hlt01 : (0 : Fin 3) < 1 := by decide
  have hlt02 : (0 : Fin 3) < 2 := by decide
  have hlt12 : (1 : Fin 3) < 2 := by decide
  simp only [Fin.isValue, lt_irrefl, ↓reduceIte, hlt01, hlt02, hlt12, not_lt_of_gt hlt01,
    not_lt_of_gt hlt02, not_lt_of_gt hlt12]
  rw [hcw01, hcw02, hcw12]
  have hrhs : (∑ i : Fin 3, ∑ j : Fin 3, if i < j then
        cumChar ![k 1, k 0] i * relChar ![k 1, k 0] ⟨1, by decide⟩ j *
          (pluckerVec2 X i * pluckerVec2 Y j - pluckerVec2 X j * pluckerVec2 Y i) ^ 2
        else 0) =
      1 * (pluckerVec2 X 0 * pluckerVec2 Y 1 - pluckerVec2 X 1 * pluckerVec2 Y 0) ^ 2 +
        k 0 * (pluckerVec2 X 0 * pluckerVec2 Y 2 - pluckerVec2 X 2 * pluckerVec2 Y 0) ^ 2 +
        (k 1 * k 0) *
          (pluckerVec2 X 1 * pluckerVec2 Y 2 - pluckerVec2 X 2 * pluckerVec2 Y 1) ^ 2 := by
    simp only [Fin.sum_univ_three, Fin.isValue, lt_irrefl, ↓reduceIte, hlt01, hlt02, hlt12,
      not_lt_of_gt hlt01, not_lt_of_gt hlt02, not_lt_of_gt hlt12]
    rw [hr01, hr02, hr12]; ring
  rw [hrhs]; ring

/-- Plücker duality for `planeCross` on lines in $\mathbb{B}^2$ ($n = 2, m = 1$). -/
theorem planeCross_fin2_eq_vecCross_swap (k : Fin 2 → ℝ) (X Y : Matrix (Fin 3) (Fin 2) ℝ) :
    planeCross k X Y = vecCross ![k 1, k 0] (pluckerVec2 X) (pluckerVec2 Y) := by
  rw [planeCross_def, vecCross_def, planeCrossSq_fin2_eq_vecCrossSq_swap]


end Papers.arxiv_1011_0706

end

end
