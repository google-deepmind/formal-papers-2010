module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.UpperBounds
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight $\kappa$-Vertex-Connected Examples for Radius Bound on Rainbow Connection

This module formalizes the $\kappa$-vertex-connected tightness construction from Basavaraju,
Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius* (`arXiv:1011.0620`,
Example 6 and Figure 2), establishing its vertex connectivity and
bridgelessness (with metric radius and rainbow connection tightness proved in
`Papers.arxiv_1011_0620.KappaTightness`).

1. **Layer sums (`kappaLayerSum`)**:
   - `kappaLayerSum r i = i * (2 * r - i + 1)` satisfies `s(0) = 0`,
     `s(i) = 2 * ∑ j ∈ Finset.Icc (r - i + 1) r, j` for `1 ≤ i ≤ r`, `s(r) = r * (r + 1)`, and
     step differences `s(i + 1) - s(i) = 2 * (r - i)` for `i < r`.
2. **Multi-copy glued graph (`KappaTightVert`, `kappaTightGraph`)**:
   - Takes `m ^ r + 1` copies of $X_{r, \kappa}$ sharing the base layer $V_0$ of size $\kappa$,
     with copy-local layers $V_1, \ldots, V_{t-1}$ of size $\kappa$, tip $V_t$ of size $1$,
     adjacent-layer cliques (`|layer x - layer y| ≤ 1`), and shortcut edges
     `{x_{s(i),0}, x_{s(i+1),0}}` for `0 ≤ i < r`.
3. **Connectivity and bridgelessness**:
   - `isVertexConnected_kappaTightGraph`: `(kappaTightGraph r κ m).IsVertexConnected κ`.
   - `isBridgeless_kappaTightGraph`: `IsBridgeless (kappaTightGraph r κ m)`.

## Main declarations

- `kappaLayerSum`, `kappaLayerSum_succ_sub`, `kappaLayerSum_eq_two_mul_sum`,
  `sum_fin_two_mul_sub_add_one`, `kappaLayerSum_block_of_lt_top`
- `KappaTightVert`, `sharedVert`, `midVert`, `tipVert`, `kappaLayer`, `kappaCoord`, `InCopy`,
  `layerZeroVert`, `isShortcutLayers`, `kappaTightAdj`, `kappaTightGraph`, `layerZeroWalkUp`
- `isVertexConnected_kappaTightGraph`, `isBridgeless_kappaTightGraph`

## Source correspondence

Corresponds to `main.tex` (Example 6, Figure 2, L231–303).
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Layer Sums `kappaLayerSum` -/

section LayerSum

/-- Cumulative layer index `s(i) = i * (2 * r - i + 1)` for the `κ`-connected tight example. -/
def kappaLayerSum (r i : ℕ) : ℕ :=
  i * (2 * r - i + 1)

/-- Definitional expansion of `kappaLayerSum`. -/
lemma kappaLayerSum_def (r i : ℕ) : kappaLayerSum r i = i * (2 * r - i + 1) := rfl

/-- Base layer index `s(0) = 0`. -/
@[simp]
lemma kappaLayerSum_zero (r : ℕ) : kappaLayerSum r 0 = 0 := by
  simp [kappaLayerSum]

/-- Top layer index `s(r) = r * (r + 1)`. -/
@[simp]
lemma kappaLayerSum_self (r : ℕ) : kappaLayerSum r r = r * (r + 1) := by
  simp [kappaLayerSum]; ring_nf; omega

/-- Step growth `s(i + 1) - s(i) = 2 * (r - i)` for `i < r`. -/
lemma kappaLayerSum_succ_sub {r i : ℕ} (hi : i < r) :
    kappaLayerSum r (i + 1) - kappaLayerSum r i = 2 * (r - i) := by
  dsimp only [kappaLayerSum]
  have h1 : 2 * r - i + 1 = (2 * r - (i + 1) + 1) + 1 := by omega
  have h2 : (i + 1) * (2 * r - (i + 1) + 1) =
      i * (2 * r - (i + 1) + 1) + (2 * r - (i + 1) + 1) := by ring
  have h3 : i * ((2 * r - (i + 1) + 1) + 1) = i * (2 * r - (i + 1) + 1) + i := by ring
  rw [h1, h2, h3]
  omega

/-- Recurrence `s(i + 1) = s(i) + 2 * (r - i)` for `i < r`. -/
lemma kappaLayerSum_succ {r i : ℕ} (hi : i < r) :
    kappaLayerSum r (i + 1) = kappaLayerSum r i + 2 * (r - i) := by
  have hsub := kappaLayerSum_succ_sub hi
  have hle : kappaLayerSum r i ≤ kappaLayerSum r (i + 1) := by
    dsimp only [kappaLayerSum]
    have h1 : 2 * r - i + 1 = (2 * r - (i + 1) + 1) + 1 := by omega
    have h2 : (i + 1) * (2 * r - (i + 1) + 1) =
        i * (2 * r - (i + 1) + 1) + (2 * r - (i + 1) + 1) := by ring
    have h3 : i * ((2 * r - (i + 1) + 1) + 1) = i * (2 * r - (i + 1) + 1) + i := by ring
    rw [h1, h2, h3]
    omega
  omega

/-- Strict step increase `s(i) < s(i + 1)` for `i < r`. -/
lemma kappaLayerSum_lt_succ {r i : ℕ} (hi : i < r) :
    kappaLayerSum r i < kappaLayerSum r (i + 1) := by
  rw [kappaLayerSum_succ hi]
  omega

/-- Monotonicity of `kappaLayerSum r` on `[0, r]`. -/
lemma kappaLayerSum_mono {r i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) :
    kappaLayerSum r i ≤ kappaLayerSum r j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (kappaLayerSum_lt_succ (by omega)).le

/-- Strict monotonicity of `kappaLayerSum r` on `[0, r]`. -/
lemma kappaLayerSum_lt_of_lt {r i j : ℕ} (hij : i < j) (hj : j ≤ r) :
    kappaLayerSum r i < kappaLayerSum r j :=
  lt_of_lt_of_le (kappaLayerSum_lt_succ (by omega)) (kappaLayerSum_mono (by omega) hj)

/-- Every `s(i)` for `i ≤ r` is at most `r * (r + 1)`. -/
lemma kappaLayerSum_le_top {r i : ℕ} (hi : i ≤ r) :
    kappaLayerSum r i ≤ r * (r + 1) := by
  simpa using kappaLayerSum_mono hi le_rfl

/-- Closed-form equivalence `s(i) = 2 * ∑ j ∈ Finset.Icc (r - i + 1) r, j` for `1 ≤ i ≤ r`. -/
lemma kappaLayerSum_eq_two_mul_sum {r i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    kappaLayerSum r i = 2 * ∑ j ∈ Finset.Icc (r - i + 1) r, j := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hr0 : r - (0 + 1) + 1 = r := by omega
      rw [hr0, Finset.Icc_self, Finset.sum_singleton]
      have h1 : kappaLayerSum r (0 + 1) = kappaLayerSum r 0 + 2 * (r - 0) :=
        kappaLayerSum_succ (by omega)
      rw [h1, kappaLayerSum_zero]
      omega
    · have hsplit : Finset.Icc (r - (k + 1) + 1) r =
          insert (r - k) (Finset.Icc (r - k + 1) r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : r - k ∉ Finset.Icc (r - k + 1) r := by simp
      rw [kappaLayerSum_succ (by omega), ih hk (by omega), hsplit, Finset.sum_insert hnot]
      ring

/-- Sum of fundamental cycle lengths `∑ i : Fin r, (2 * (r - i.1) + 1) = r * (r + 2)`. -/
lemma sum_fin_two_mul_sub_add_one (r : ℕ) :
    ∑ i : Fin r, (2 * (r - i.1) + 1) = r * (r + 2) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    ring

/-- Every layer `l < r * (r + 1)` falls inside some block `[s(i), s(i + 1))`. -/
lemma kappaLayerSum_block_of_lt_top {r l : ℕ} (hl : l < r * (r + 1)) :
    ∃ i : Fin r, kappaLayerSum r i.1 ≤ l ∧ l + 1 ≤ kappaLayerSum r (i.1 + 1) := by
  suffices aux : ∀ k ≤ r, l < kappaLayerSum r k →
      ∃ i : Fin r, kappaLayerSum r i.1 ≤ l ∧ l + 1 ≤ kappaLayerSum r (i.1 + 1) from
    aux r le_rfl (by simpa using hl)
  intro k hk hlk
  induction k with
  | zero => simp at hlk
  | succ j ih =>
    rcases lt_or_ge l (kappaLayerSum r j) with hlt | hge
    · exact ih (by omega) hlt
    · refine ⟨⟨j, by omega⟩, hge, ?_⟩
      dsimp only
      omega

end LayerSum

/-! ### 2. Multi-Copy Glued Graph `kappaTightGraph` -/

section GraphDef

/-- Vertex type for the `(m ^ r + 1)`-copy glue of `X_{r, κ}` identifying `V_0` (size `κ`).
`Sum.inl j` is the shared vertex `x_{0, j}`; `Sum.inr (p, Sum.inl (l, j))` is `x_{l + 1, j}` in
copy `p`; `Sum.inr (p, Sum.inr ())` is the tip `x_{t, 0}` in copy `p`. -/
abbrev KappaTightVert (r κ m : ℕ) : Type :=
  Fin κ ⊕ (Fin (m ^ r + 1) × ((Fin (r * (r + 1) - 1) × Fin κ) ⊕ Unit))

/-- Shared vertex `x_{0, j}` in `V_0`. -/
def sharedVert {r κ m : ℕ} (j : Fin κ) : KappaTightVert r κ m :=
  Sum.inl j

/-- Internal layer vertex `x_{l.1 + 1, j}` in copy `p` (`1 ≤ l.1 + 1 ≤ r * (r + 1) - 1`). -/
def midVert {r κ m : ℕ} (p : Fin (m ^ r + 1)) (l : Fin (r * (r + 1) - 1)) (j : Fin κ) :
    KappaTightVert r κ m :=
  Sum.inr (p, Sum.inl (l, j))

/-- Tip vertex `x_{t, 0}` in copy `p` (`t = r * (r + 1)`). -/
def tipVert {r κ m : ℕ} (p : Fin (m ^ r + 1)) : KappaTightVert r κ m :=
  Sum.inr (p, Sum.inr ())

@[simp]
lemma sharedVert_inj {r κ m : ℕ} {j₁ j₂ : Fin κ} :
    (sharedVert j₁ : KappaTightVert r κ m) = sharedVert j₂ ↔ j₁ = j₂ := by
  simp [sharedVert]

@[simp]
lemma tipVert_inj {r κ m : ℕ} {p₁ p₂ : Fin (m ^ r + 1)} :
    (tipVert p₁ : KappaTightVert r κ m) = tipVert p₂ ↔ p₁ = p₂ := by
  simp [tipVert]

@[simp]
lemma sharedVert_ne_tipVert {r κ m : ℕ} (j : Fin κ) (p : Fin (m ^ r + 1)) :
    (sharedVert j : KappaTightVert r κ m) ≠ tipVert p := by
  simp [sharedVert, tipVert]

/-- Layer index `0..r * (r + 1)` of a vertex in `KappaTightVert r κ m`. -/
def kappaLayer {r κ m : ℕ} : KappaTightVert r κ m → ℕ
  | .inl _ => 0
  | .inr (_, .inl (l, _)) => l.1 + 1
  | .inr (_, .inr ()) => r * (r + 1)

/-- Coordinate index `0..κ - 1` of a vertex in `KappaTightVert r κ m` (`tipVert` has coord `0`). -/
def kappaCoord {r κ m : ℕ} : KappaTightVert r κ m → ℕ
  | .inl j => j.1
  | .inr (_, .inl (_, j)) => j.1
  | .inr (_, .inr ()) => 0

/-- Copy membership: shared `V_0` belongs to every copy `p`, while non-`V_0` vertices belong only
to their own copy. -/
def InCopy {r κ m : ℕ} (p : Fin (m ^ r + 1)) : KappaTightVert r κ m → Prop
  | .inl _ => True
  | .inr (q, _) => q = p

@[simp]
lemma kappaLayer_sharedVert {r κ m : ℕ} (j : Fin κ) :
    kappaLayer (sharedVert j : KappaTightVert r κ m) = 0 := rfl

@[simp]
lemma kappaLayer_midVert {r κ m : ℕ} (p : Fin (m ^ r + 1))
    (l : Fin (r * (r + 1) - 1)) (j : Fin κ) :
    kappaLayer (midVert p l j : KappaTightVert r κ m) = l.1 + 1 := rfl

@[simp]
lemma kappaLayer_tipVert {r κ m : ℕ} (p : Fin (m ^ r + 1)) :
    kappaLayer (tipVert p : KappaTightVert r κ m) = r * (r + 1) := rfl

@[simp]
lemma kappaCoord_sharedVert {r κ m : ℕ} (j : Fin κ) :
    kappaCoord (sharedVert j : KappaTightVert r κ m) = j.1 := rfl

@[simp]
lemma kappaCoord_midVert {r κ m : ℕ} (p : Fin (m ^ r + 1))
    (l : Fin (r * (r + 1) - 1)) (j : Fin κ) :
    kappaCoord (midVert p l j : KappaTightVert r κ m) = j.1 := rfl

@[simp]
lemma kappaCoord_tipVert {r κ m : ℕ} (p : Fin (m ^ r + 1)) :
    kappaCoord (tipVert p : KappaTightVert r κ m) = 0 := rfl

@[simp]
lemma inCopy_sharedVert {r κ m : ℕ} (p : Fin (m ^ r + 1)) (j : Fin κ) :
    InCopy p (sharedVert j : KappaTightVert r κ m) := trivial

@[simp]
lemma inCopy_midVert {r κ m : ℕ} (p q : Fin (m ^ r + 1))
    (l : Fin (r * (r + 1) - 1)) (j : Fin κ) :
    InCopy p (midVert q l j : KappaTightVert r κ m) ↔ q = p := Iff.rfl

@[simp]
lemma inCopy_tipVert {r κ m : ℕ} (p q : Fin (m ^ r + 1)) :
    InCopy p (tipVert q : KappaTightVert r κ m) ↔ q = p := Iff.rfl

lemma kappaLayer_le_top {r κ m : ℕ} (x : KappaTightVert r κ m) :
    kappaLayer x ≤ r * (r + 1) := by
  rcases x with j | ⟨p, ⟨⟨l, hl⟩, j⟩ | ⟨⟩⟩
  · simp [kappaLayer]
  · simp [kappaLayer]; omega
  · simp [kappaLayer]

/-- Canonical coordinate-`0` vertex at layer `l ≤ r * (r + 1)` in copy `p`. -/
def layerZeroVert {r κ m : ℕ} (hκ : 1 ≤ κ) (_hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) (l : ℕ) : KappaTightVert r κ m :=
  if h0 : l = 0 then sharedVert ⟨0, hκ⟩
  else if hl : l < r * (r + 1) then midVert p ⟨l - 1, by omega⟩ ⟨0, hκ⟩
  else tipVert p

@[simp]
lemma layerZeroVert_zero {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1)) :
    layerZeroVert hκ hr p 0 = sharedVert (r := r) (κ := κ) (m := m) ⟨0, hκ⟩ := by
  simp [layerZeroVert]

@[simp]
lemma layerZeroVert_top {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1)) :
    layerZeroVert hκ hr p (r * (r + 1)) = tipVert (r := r) (κ := κ) (m := m) p := by
  have hpos : r * (r + 1) ≠ 0 := by nlinarith
  simp [layerZeroVert, hpos]

lemma kappaLayer_layerZeroVert {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) {l : ℕ} (hl : l ≤ r * (r + 1)) :
    kappaLayer (layerZeroVert hκ hr p l : KappaTightVert r κ m) = l := by
  dsimp only [layerZeroVert]
  split_ifs with h0 hlt
  · simp [h0]
  · simp [kappaLayer_midVert]; omega
  · have heq : l = r * (r + 1) := by omega
    simp [heq]

lemma kappaCoord_layerZeroVert {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) (l : ℕ) :
    kappaCoord (layerZeroVert hκ hr p l : KappaTightVert r κ m) = 0 := by
  dsimp only [layerZeroVert]
  split_ifs <;> simp

lemma inCopy_layerZeroVert {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) (l : ℕ) :
    InCopy p (layerZeroVert hκ hr p l : KappaTightVert r κ m) := by
  dsimp only [layerZeroVert]
  split_ifs <;> simp

lemma eq_layerZeroVert_of_inCopy {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    {p : Fin (m ^ r + 1)} {x : KappaTightVert r κ m} {l : ℕ}
    (hx : InCopy p x) (hl : kappaLayer x = l) (hc : kappaCoord x = 0) :
    x = layerZeroVert hκ hr p l := by
  rcases x with j | ⟨q, ⟨⟨k, hk⟩, j⟩ | ⟨⟩⟩
  · simp only [kappaLayer, kappaCoord] at hl hc
    subst hl
    rw [layerZeroVert_zero]
    exact congrArg Sum.inl (Fin.ext hc)
  · simp only [InCopy] at hx
    subst hx
    simp only [kappaLayer, kappaCoord] at hl hc
    have hl0 : l ≠ 0 := by omega
    have hlt : l < r * (r + 1) := by omega
    simp only [layerZeroVert, hl0, ↓reduceDIte, hlt]
    have hl_eq : k + 1 = l := hl
    have hk_eq : k = l - 1 := by omega
    subst hk_eq
    have hj : j = ⟨0, hκ⟩ := Fin.ext hc
    subst hj
    rfl
  · simp only [InCopy] at hx
    subst hx
    simp only [kappaLayer] at hl
    subst hl
    rw [layerZeroVert_top]
    rfl

/-- Unordered shortcut layer pair `{s(i), s(i + 1)}` for some `i < r`. -/
def isShortcutLayers (r l₁ l₂ : ℕ) : Prop :=
  ∃ i : Fin r,
    (l₁ = kappaLayerSum r i.1 ∧ l₂ = kappaLayerSum r (i.1 + 1)) ∨
    (l₁ = kappaLayerSum r (i.1 + 1) ∧ l₂ = kappaLayerSum r i.1)

lemma isShortcutLayers_symm {r l₁ l₂ : ℕ} (h : isShortcutLayers r l₁ l₂) :
    isShortcutLayers r l₂ l₁ :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩

/-- Adjacency predicate for `kappaTightGraph r κ m`. -/
def kappaTightAdj (r κ m : ℕ) (x y : KappaTightVert r κ m) : Prop :=
  x ≠ y ∧
  (∃ p : Fin (m ^ r + 1), InCopy p x ∧ InCopy p y) ∧
  (Int.natAbs ((kappaLayer x : ℤ) - kappaLayer y) ≤ 1 ∨
    (isShortcutLayers r (kappaLayer x) (kappaLayer y) ∧
      kappaCoord x = 0 ∧ kappaCoord y = 0))

/-- The `(m ^ r + 1)`-copy glued graph `G` of `X_{r, κ}` identifying `V_0` across copies. -/
def kappaTightGraph (r κ m : ℕ) : SimpleGraph (KappaTightVert r κ m) where
  Adj := kappaTightAdj r κ m
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, ⟨p, hx, hy⟩, hstep | ⟨hs, hcx, hcy⟩⟩
    · exact ⟨hne.symm, ⟨p, hy, hx⟩, .inl (by omega)⟩
    · exact ⟨hne.symm, ⟨p, hy, hx⟩, .inr ⟨isShortcutLayers_symm hs, hcy, hcx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma kappaTightGraph_adj {r κ m : ℕ} {x y : KappaTightVert r κ m} :
    (kappaTightGraph r κ m).Adj x y ↔ kappaTightAdj r κ m x y := Iff.rfl

lemma kappaTightAdj_layerZeroVert_step {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) {l : ℕ} (hl : l < r * (r + 1)) :
    (kappaTightGraph r κ m).Adj (layerZeroVert hκ hr p l) (layerZeroVert hκ hr p (l + 1)) := by
  have hl1 : kappaLayer (layerZeroVert hκ hr p l : KappaTightVert r κ m) = l :=
    kappaLayer_layerZeroVert hκ hr p hl.le
  have hl2 : kappaLayer (layerZeroVert hκ hr p (l + 1) : KappaTightVert r κ m) = l + 1 :=
    kappaLayer_layerZeroVert hκ hr p hl
  refine ⟨fun heq ↦ ?_, ⟨p, inCopy_layerZeroVert hκ hr p l,
    inCopy_layerZeroVert hκ hr p (l + 1)⟩, .inl ?_⟩
  · have := congrArg kappaLayer heq
    omega
  · rw [hl1, hl2]; omega

lemma kappaTightAdj_shortcut {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) (i : Fin r) :
    (kappaTightGraph r κ m).Adj
      (layerZeroVert hκ hr p (kappaLayerSum r i.1))
      (layerZeroVert hκ hr p (kappaLayerSum r (i.1 + 1))) := by
  have hs1 : kappaLayer (layerZeroVert hκ hr p (kappaLayerSum r i.1) : KappaTightVert r κ m) =
      kappaLayerSum r i.1 :=
    kappaLayer_layerZeroVert hκ hr p (kappaLayerSum_le_top i.isLt.le)
  have hs2 :
      kappaLayer (layerZeroVert hκ hr p (kappaLayerSum r (i.1 + 1)) : KappaTightVert r κ m) =
        kappaLayerSum r (i.1 + 1) :=
    kappaLayer_layerZeroVert hκ hr p (kappaLayerSum_le_top i.isLt)
  have hlt := kappaLayerSum_lt_succ i.isLt
  refine ⟨fun heq ↦ ?_, ⟨p, inCopy_layerZeroVert hκ hr p _,
    inCopy_layerZeroVert hκ hr p _⟩, .inr ⟨⟨i, .inl ⟨hs1, hs2⟩⟩,
      kappaCoord_layerZeroVert hκ hr p _, kappaCoord_layerZeroVert hκ hr p _⟩⟩
  have := congrArg kappaLayer heq
  omega

/-- Canonical layer-by-layer coordinate-`0` walk up from `a` to `b` (`a ≤ b ≤ r * (r + 1)`). -/
def layerZeroWalkUp {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1)) :
    ∀ (a b : ℕ), a ≤ b → b ≤ r * (r + 1) →
      (kappaTightGraph r κ m).Walk (layerZeroVert hκ hr p a) (layerZeroVert hκ hr p b)
  | a, b, hab, hb =>
    if h : a = b then
      Walk.nil.copy rfl (by subst h; rfl)
    else
      Walk.cons (kappaTightAdj_layerZeroVert_step hκ hr p (by omega))
        (layerZeroWalkUp hκ hr p (a + 1) b (by omega) hb)
termination_by a b => b - a

lemma layerZeroWalkUp_length {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r * (r + 1)) :
    (layerZeroWalkUp hκ hr p a b hab hb).length = b - a := by
  fun_induction layerZeroWalkUp hκ hr p a b hab hb with
  | case1 => simp
  | case2 a b hab hb hne _ _ ih =>
    rw [Walk.length_cons, ih]
    omega

lemma layerZeroWalkUp_mem_support {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r * (r + 1)) {z : KappaTightVert r κ m}
    (hz : z ∈ (layerZeroWalkUp hκ hr p a b hab hb).support) :
    a ≤ kappaLayer z ∧ kappaLayer z ≤ b := by
  fun_induction layerZeroWalkUp hκ hr p a b hab hb with
  | case1 =>
    simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rw [kappaLayer_layerZeroVert hκ hr p (by assumption)]
    exact ⟨le_rfl, le_rfl⟩
  | case2 a b hab hb hne _ _ ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [kappaLayer_layerZeroVert hκ hr p (hab.trans hb)]
      exact ⟨le_rfl, hab⟩
    · have hih := ih hz
      omega

lemma layerZeroWalkUp_edge_diff {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r * (r + 1)) {u v : KappaTightVert r κ m}
    (hmem : s(u, v) ∈ (layerZeroWalkUp hκ hr p a b hab hb).edges) :
    Int.natAbs ((kappaLayer u : ℤ) - kappaLayer v) = 1 := by
  fun_induction layerZeroWalkUp hκ hr p a b hab hb with
  | case1 => simp at hmem
  | case2 a b hab hb hne _ _ ih =>
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · have hu : kappaLayer (layerZeroVert hκ hr p a : KappaTightVert r κ m) = a :=
        kappaLayer_layerZeroVert hκ hr p (hab.trans hb)
      have hv : kappaLayer (layerZeroVert hκ hr p (a + 1) : KappaTightVert r κ m) = a + 1 :=
        kappaLayer_layerZeroVert hκ hr p (by omega)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hu, hv]; omega
      · rw [hu, hv]; omega
    · exact ih hmem

end GraphDef

/-! ### 3. Vertex Connectivity and Bridgelessness -/

section Connectivity

private lemma exists_notMem_of_injective_of_encard_lt {α V : Type*} [Fintype α]
    {f : α → V} (hf : Function.Injective f) {s : Set V}
    (hs : s.encard < (Fintype.card α : ℕ∞)) : ∃ a : α, f a ∉ s := by
  by_contra! hall
  have hsub : Set.range f ⊆ s := by
    rintro _ ⟨a, rfl⟩
    exact hall a
  have hle := Set.encard_le_encard hsub
  rw [← Set.image_univ, hf.injOn.encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card] at hle
  exact absurd (hle.trans_lt hs) (lt_irrefl _)

/-- For every `κ ≥ 1` and `r ≥ 1`, `kappaTightGraph r κ m` is `κ`-vertex-connected. -/
theorem isVertexConnected_kappaTightGraph {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) :
    (kappaTightGraph r κ m).IsVertexConnected κ := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    have hcard : Fintype.card (KappaTightVert r κ m) =
        κ + (m ^ r + 1) * ((r * (r + 1) - 1) * κ + 1) := by
      simp [KappaTightVert, Fintype.card_sum, Fintype.card_prod]
    have h1 : 1 ≤ r * (r + 1) - 1 := by
      have : 2 ≤ r * (r + 1) := by nlinarith
      omega
    have h2 : 2 ≤ (r * (r + 1) - 1) * κ + 1 := by nlinarith
    have h3 : 1 ≤ m ^ r + 1 := Nat.succ_pos _
    have h4 : κ + 1 ≤ Fintype.card (KappaTightVert r κ m) := by nlinarith
    exact_mod_cast h4
  · obtain ⟨j₀, hj₀⟩ := exists_notMem_of_injective_of_encard_lt
      (f := sharedVert (r := r) (κ := κ) (m := m))
      (fun _ _ h ↦ sharedVert_inj.mp h) (by simpa [Fintype.card_fin] using hs)
    let v₀ : KappaTightVert r κ m := sharedVert j₀
    have hv₀ : v₀ ∉ s := hj₀
    have hreach_layer : ∀ (l : ℕ) (u : KappaTightVert r κ m) (hu : u ∉ s),
        kappaLayer u ≤ l → ((kappaTightGraph r κ m).induce sᶜ).Reachable ⟨v₀, hv₀⟩ ⟨u, hu⟩ := by
      intro l
      induction l with
      | zero =>
        intro u hu hlu
        rcases u with j | ⟨p, ⟨⟨k, hk⟩, j⟩ | ⟨⟩⟩
        · by_cases heq : sharedVert j = v₀
          · have hsub : (⟨v₀, hv₀⟩ : {x : KappaTightVert r κ m // x ∉ s}) = ⟨Sum.inl j, hu⟩ :=
              Subtype.ext heq.symm
            rw [hsub]
          · refine Adj.reachable ?_
            refine ⟨Ne.symm heq, ⟨0, trivial, trivial⟩, .inl ?_⟩
            simp [v₀, kappaLayer, sharedVert]
        · simp [kappaLayer] at hlu
        · have hpos : 2 ≤ r * (r + 1) := by nlinarith
          simp [kappaLayer] at hlu
          omega
      | succ l ih =>
        intro u hu hlu
        rcases lt_or_eq_of_le hlu with hlt | heq
        · exact ih u hu (Nat.lt_succ_iff.mp hlt)
        · have hup : ∃ p : Fin (m ^ r + 1), InCopy p u ∧ kappaLayer u = l + 1 := by
            rcases u with j | ⟨p, ⟨⟨k, hk⟩, j⟩ | ⟨⟩⟩
            · simp [kappaLayer] at heq
            · exact ⟨p, rfl, heq⟩
            · exact ⟨p, rfl, heq⟩
          obtain ⟨p, hp_copy, hp_lay⟩ := hup
          have hl_lt : l < r * (r + 1) := by
            have := kappaLayer_le_top u
            omega
          have hw : ∃ w : KappaTightVert r κ m, w ∉ s ∧ InCopy p w ∧ kappaLayer w = l := by
            rcases Nat.eq_zero_or_pos l with rfl | hl_pos
            · exact ⟨v₀, hv₀, trivial, rfl⟩
            · have hinj : Function.Injective
                  (midVert (r := r) (κ := κ) (m := m) p ⟨l - 1, by omega⟩) := by
                intro a b h
                cases h
                rfl
              obtain ⟨j, hj⟩ := exists_notMem_of_injective_of_encard_lt hinj
                (by simpa [Fintype.card_fin] using hs)
              refine ⟨midVert p ⟨l - 1, by omega⟩ j, hj, rfl, ?_⟩
              simp [kappaLayer_midVert]; omega
          obtain ⟨w, hw_not, hw_copy, hw_lay⟩ := hw
          have hadj : (kappaTightGraph r κ m).Adj w u := by
            refine ⟨fun hwu ↦ ?_, ⟨p, hw_copy, hp_copy⟩, .inl ?_⟩
            · have := congrArg kappaLayer hwu
              omega
            · omega
          exact (ih w hw_not hw_lay.le).trans (Adj.reachable hadj)
    intro ⟨u, hu⟩ ⟨w, hw⟩
    exact (hreach_layer (kappaLayer u) u hu le_rfl).symm.trans
      (hreach_layer (kappaLayer w) w hw le_rfl)

private lemma mem_support_of_sym2_mem_edges {V : Type*} {G : SimpleGraph V}
    {a b u v : V} {w : G.Walk u v} (h : s(a, b) ∈ w.edges) :
    a ∈ w.support ∧ b ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons x y z _ q ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hq
    · have ha : a ∈ s(x, y) := heq ▸ Sym2.mem_mk_left a b
      have hb : b ∈ s(x, y) := heq ▸ Sym2.mem_mk_right a b
      rw [Sym2.mem_iff] at ha hb
      refine ⟨?_, ?_⟩
      · rcases ha with rfl | rfl <;> simp
      · rcases hb with rfl | rfl <;> simp
    · obtain ⟨ha, hb⟩ := ih hq
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

private lemma kappaTight_step_walk_up {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) {a b : KappaTightVert r κ m} (ha : InCopy p a) (hb : InCopy p b)
    (hlay : kappaLayer a + 1 = kappaLayer b) :
    ∃ w : (kappaTightGraph r κ m).Walk a b, s(a, b) ∉ w.edges := by
  by_cases hca : kappaCoord a = 0
  · by_cases hcb : kappaCoord b = 0
    · have ha_eq := eq_layerZeroVert_of_inCopy hκ hr ha rfl hca
      have hb_eq := eq_layerZeroVert_of_inCopy hκ hr hb rfl hcb
      let l := kappaLayer a
      have hlt : l < r * (r + 1) := by have := kappaLayer_le_top b; omega
      obtain ⟨i, hi_lo, hi_hi⟩ := kappaLayerSum_block_of_lt_top hlt
      have hi_le : kappaLayerSum r i.1 ≤ r * (r + 1) := kappaLayerSum_le_top i.isLt.le
      have hi1_le : kappaLayerSum r (i.1 + 1) ≤ r * (r + 1) := kappaLayerSum_le_top i.isLt
      let w1 := (layerZeroWalkUp hκ hr p (kappaLayerSum r i.1) l hi_lo hlt.le).reverse
      let e_sc := kappaTightAdj_shortcut hκ hr p i
      let w2 := (layerZeroWalkUp hκ hr p (l + 1) (kappaLayerSum r (i.1 + 1)) hi_hi hi1_le).reverse
      have hb_eq' : layerZeroVert hκ hr p (l + 1) = b := by
        rw [show l + 1 = kappaLayer b from hlay]
        exact hb_eq.symm
      let w := (w1.append (Walk.cons e_sc w2)).copy ha_eq.symm hb_eq'
      refine ⟨w, fun hmem ↦ ?_⟩
      rw [Walk.edges_copy, Walk.edges_append, Walk.edges_cons, List.mem_append,
        List.mem_cons] at hmem
      rcases hmem with h1 | hsc | h2
      · rw [Walk.edges_reverse, List.mem_reverse] at h1
        have hb_supp := (mem_support_of_sym2_mem_edges h1).2
        have hbd := layerZeroWalkUp_mem_support hκ hr p (kappaLayerSum r i.1) l hi_lo hlt.le hb_supp
        omega
      · have hstep := kappaLayerSum_succ i.isLt
        rcases Sym2.eq_iff.mp hsc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hl1 := congrArg kappaLayer h1
          have hl2 := congrArg kappaLayer h2
          rw [kappaLayer_layerZeroVert hκ hr p hi_le] at hl1
          rw [kappaLayer_layerZeroVert hκ hr p hi1_le] at hl2
          omega
        · have hl1 := congrArg kappaLayer h1
          have hl2 := congrArg kappaLayer h2
          rw [kappaLayer_layerZeroVert hκ hr p hi1_le] at hl1
          rw [kappaLayer_layerZeroVert hκ hr p hi_le] at hl2
          omega
      · rw [Walk.edges_reverse, List.mem_reverse] at h2
        have ha_supp := (mem_support_of_sym2_mem_edges h2).1
        have hbd := layerZeroWalkUp_mem_support hκ hr p (l + 1) (kappaLayerSum r (i.1 + 1))
          hi_hi hi1_le ha_supp
        omega
    · let b₀ : KappaTightVert r κ m := layerZeroVert hκ hr p (kappaLayer b)
      have hb₀_lay : kappaLayer b₀ = kappaLayer b :=
        kappaLayer_layerZeroVert hκ hr p (kappaLayer_le_top b)
      have hb₀_ne_b : b₀ ≠ b := fun h ↦ hcb (by rw [← h, kappaCoord_layerZeroVert])
      have hb₀_ne_a : b₀ ≠ a := fun h ↦ by have := congrArg kappaLayer h; omega
      have hadj1 : (kappaTightGraph r κ m).Adj a b₀ :=
        ⟨hb₀_ne_a.symm, ⟨p, ha, inCopy_layerZeroVert hκ hr p _⟩, .inl (by omega)⟩
      have hadj2 : (kappaTightGraph r κ m).Adj b₀ b :=
        ⟨hb₀_ne_b, ⟨p, inCopy_layerZeroVert hκ hr p _, hb⟩, .inl (by omega)⟩
      refine ⟨Walk.cons hadj1 hadj2.toWalk, ?_⟩
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h | h) <;>
        have hb₀_mem : b₀ ∈ s(a, b) := by
          first | exact h ▸ Sym2.mem_mk_right a b₀ | exact h ▸ Sym2.mem_mk_left b₀ b
      all_goals
        rw [Sym2.mem_iff] at hb₀_mem
        rcases hb₀_mem with h_eq | h_eq <;> first | exact hb₀_ne_a h_eq | exact hb₀_ne_b h_eq
  · let a₀ : KappaTightVert r κ m := layerZeroVert hκ hr p (kappaLayer a)
    have ha₀_lay : kappaLayer a₀ = kappaLayer a :=
      kappaLayer_layerZeroVert hκ hr p (kappaLayer_le_top a)
    have ha₀_ne_a : a₀ ≠ a := fun h ↦ hca (by rw [← h, kappaCoord_layerZeroVert])
    have ha₀_ne_b : a₀ ≠ b := fun h ↦ by have := congrArg kappaLayer h; omega
    have hadj1 : (kappaTightGraph r κ m).Adj a a₀ :=
      ⟨ha₀_ne_a.symm, ⟨p, ha, inCopy_layerZeroVert hκ hr p _⟩, .inl (by omega)⟩
    have hadj2 : (kappaTightGraph r κ m).Adj a₀ b :=
      ⟨ha₀_ne_b, ⟨p, inCopy_layerZeroVert hκ hr p _, hb⟩, .inl (by omega)⟩
    refine ⟨Walk.cons hadj1 hadj2.toWalk, ?_⟩
    simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro (h | h) <;>
      have ha₀_mem : a₀ ∈ s(a, b) := by
        first | exact h ▸ Sym2.mem_mk_right a a₀ | exact h ▸ Sym2.mem_mk_left a₀ b
    all_goals
      rw [Sym2.mem_iff] at ha₀_mem
      rcases ha₀_mem with h_eq | h_eq <;> first | exact ha₀_ne_a h_eq | exact ha₀_ne_b h_eq

/-- For every `κ ≥ 1` and `r ≥ 1`, `kappaTightGraph r κ m` is bridgeless. -/
theorem isBridgeless_kappaTightGraph {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) :
    IsBridgeless (kappaTightGraph r κ m) := by
  have hconn : (kappaTightGraph r κ m).Connected :=
    (isVertexConnected_kappaTightGraph hκ hr).connected (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨hconn, fun e hbr ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : (kappaTightGraph r κ m).Adj x y :=
      hbr.reachable_iff_adj.mp (hconn.preconnected x y)
    have hnot_bridge_of_walk : ∀ {a b : KappaTightVert r κ m}
        (w : (kappaTightGraph r κ m).Walk a b),
        s(a, b) ∉ w.edges → ¬ (kappaTightGraph r κ m).IsBridge s(a, b) := by
      intro a b w hnot hb
      have hreach : ((kappaTightGraph r κ m).deleteEdges {s(a, b)}).Reachable a b := by
        refine ⟨w.toDeleteEdges {s(a, b)} fun f hf hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff] at hmem
        exact hnot (hmem ▸ hf)
      exact isBridge_iff.mp hb hreach
    obtain ⟨hne, ⟨p, hx_copy, hy_copy⟩, hstep | ⟨hshort, hcx, hcy⟩⟩ := hadj
    · have hlayer_cases : kappaLayer x = kappaLayer y ∨
          kappaLayer x + 1 = kappaLayer y ∨ kappaLayer y + 1 = kappaLayer x := by
        omega
      rcases hlayer_cases with hsame | hup | hdn
      · have hlt_top : kappaLayer x < r * (r + 1) := by
          rcases x with j | ⟨q, ⟨⟨k, hk⟩, j⟩ | ⟨⟩⟩ <;>
            rcases y with j' | ⟨q', ⟨⟨k', hk'⟩, j'⟩ | ⟨⟩⟩ <;>
            simp only [kappaLayer] at hsame ⊢ <;>
            first
            | omega
            | nlinarith
            | (simp only [InCopy] at hx_copy hy_copy
               subst hx_copy; subst hy_copy; exact absurd rfl hne)
        let z : KappaTightVert r κ m := layerZeroVert hκ hr p (kappaLayer x + 1)
        have hz_lay : kappaLayer z = kappaLayer x + 1 :=
          kappaLayer_layerZeroVert hκ hr p hlt_top
        have hzx : z ≠ x := fun h ↦ by have := congrArg kappaLayer h; omega
        have hzy : z ≠ y := fun h ↦ by have := congrArg kappaLayer h; omega
        have hadj1 : (kappaTightGraph r κ m).Adj x z :=
          ⟨hzx.symm, ⟨p, hx_copy, inCopy_layerZeroVert hκ hr p _⟩, .inl (by omega)⟩
        have hadj2 : (kappaTightGraph r κ m).Adj z y :=
          ⟨hzy, ⟨p, inCopy_layerZeroVert hκ hr p _, hy_copy⟩, .inl (by omega)⟩
        refine hnot_bridge_of_walk (Walk.cons hadj1 hadj2.toWalk) ?_ hbr
        simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro (h | h) <;>
          have hzmem : z ∈ s(x, y) := by
            first | exact h ▸ Sym2.mem_mk_right x z | exact h ▸ Sym2.mem_mk_left z y
        all_goals
          rw [Sym2.mem_iff] at hzmem
          rcases hzmem with hz_eq | hz_eq <;> first | exact hzx hz_eq | exact hzy hz_eq
      · obtain ⟨w, hw⟩ := kappaTight_step_walk_up hκ hr p hx_copy hy_copy hup
        exact hnot_bridge_of_walk w hw hbr
      · obtain ⟨w, hw⟩ := kappaTight_step_walk_up hκ hr p hy_copy hx_copy hdn
        refine hnot_bridge_of_walk w.reverse (fun hmem ↦ hw ?_) hbr
        rwa [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hmem
    · obtain ⟨i, hshort_lr⟩ := hshort
      have hsc_walk : ∀ {a b : KappaTightVert r κ m}, InCopy p a → InCopy p b →
          kappaCoord a = 0 → kappaCoord b = 0 →
          kappaLayer a = kappaLayerSum r i.1 → kappaLayer b = kappaLayerSum r (i.1 + 1) →
          ∃ w : (kappaTightGraph r κ m).Walk a b, s(a, b) ∉ w.edges := by
        intro a b ha hb hca hcb ha_l hb_l
        have ha_eq := eq_layerZeroVert_of_inCopy hκ hr ha ha_l hca
        have hb_eq := eq_layerZeroVert_of_inCopy hκ hr hb hb_l hcb
        refine ⟨(layerZeroWalkUp hκ hr p (kappaLayerSum r i.1) (kappaLayerSum r (i.1 + 1))
          (kappaLayerSum_lt_succ i.isLt).le (kappaLayerSum_le_top i.isLt)).copy
          ha_eq.symm hb_eq.symm, fun hmem ↦ ?_⟩
        rw [Walk.edges_copy] at hmem
        have hdiff := layerZeroWalkUp_edge_diff hκ hr p (kappaLayerSum r i.1)
          (kappaLayerSum r (i.1 + 1)) (kappaLayerSum_lt_succ i.isLt).le
          (kappaLayerSum_le_top i.isLt) hmem
        have hstep := kappaLayerSum_succ i.isLt; have hi := i.isLt; omega
      rcases hshort_lr with ⟨hx_lay, hy_lay⟩ | ⟨hx_lay, hy_lay⟩
      · obtain ⟨w, hw⟩ := hsc_walk hx_copy hy_copy hcx hcy hx_lay hy_lay
        exact hnot_bridge_of_walk w hw hbr
      · obtain ⟨w, hw⟩ := hsc_walk hy_copy hx_copy hcy hcx hy_lay hx_lay
        refine hnot_bridge_of_walk w.reverse (fun hmem ↦ hw ?_) hbr
        rwa [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hmem

end Connectivity

section CopyAPI

lemma isShortcutLayers_iff {r l₁ l₂ : ℕ} :
    isShortcutLayers r l₁ l₂ ↔ ∃ i : Fin r,
      (l₁ = kappaLayerSum r i.1 ∧ l₂ = kappaLayerSum r (i.1 + 1)) ∨
      (l₁ = kappaLayerSum r (i.1 + 1) ∧ l₂ = kappaLayerSum r i.1) := Iff.rfl

lemma kappaTightAdj_iff {r κ m : ℕ} {x y : KappaTightVert r κ m} :
    kappaTightAdj r κ m x y ↔ x ≠ y ∧
      (∃ p : Fin (m ^ r + 1), InCopy p x ∧ InCopy p y) ∧
      (Int.natAbs ((kappaLayer x : ℤ) - kappaLayer y) ≤ 1 ∨
        (isShortcutLayers r (kappaLayer x) (kappaLayer y) ∧
          kappaCoord x = 0 ∧ kappaCoord y = 0)) := Iff.rfl

lemma eq_sharedVert_of_kappaLayer_zero {r κ m : ℕ} (hr : 1 ≤ r) {x : KappaTightVert r κ m}
    (hx : kappaLayer x = 0) : ∃ j : Fin κ, x = sharedVert j := by
  rcases x with j | ⟨_, ⟨_, _⟩ | ⟨⟩⟩
  · exact ⟨j, rfl⟩
  · simp [kappaLayer] at hx
  · have : 2 ≤ r * (r + 1) := by nlinarith
    simp [kappaLayer] at hx; omega

lemma exists_inCopy {r κ m : ℕ} (x : KappaTightVert r κ m) :
    ∃ p : Fin (m ^ r + 1), InCopy p x := by
  rcases x with j | ⟨p, ⟨_, _⟩ | ⟨⟩⟩
  · exact ⟨0, trivial⟩
  · exact ⟨p, rfl⟩
  · exact ⟨p, rfl⟩

lemma inCopy_unique_of_kappaLayer_pos {r κ m : ℕ} {x : KappaTightVert r κ m}
    (hx : 0 < kappaLayer x) {p q : Fin (m ^ r + 1)} (hp : InCopy p x) (hq : InCopy q x) :
    p = q := by
  rcases x with _ | ⟨_, ⟨_, _⟩ | ⟨⟩⟩
  · simp [kappaLayer] at hx
  · exact hp.symm.trans hq
  · exact hp.symm.trans hq

end CopyAPI

end Papers.arxiv_1011_0620
