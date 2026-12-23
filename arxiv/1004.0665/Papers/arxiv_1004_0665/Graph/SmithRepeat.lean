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

public import Papers.arxiv_1004_0665.Graph.Extension
public import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker
public import PaperLib.Combinatorics.SpectralGraph.SmithGraphs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Extended graphs of spectral radius at most `2`, and repeated roots on the unit circle

This file continues the formalization of Section 10.1 of Calegari, Morrison and Snyder,
*Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2). It treats the two
ways in which the family `extendGraph Γ v m` can fail to have eigenvalues larger than `2`, or can
have repeated eigenvalues in `[-2, 2]`.

## Main definitions

* `IsDynkinAD G`: the graph `G` on `n` vertices is isomorphic to the Dynkin diagram `A_n` (a
  path) or, for `n ≥ 4`, to `D_n`.

## Main results

* `isDynkinAD_of_forall_adjSpectralRadius_le_two`: if `Γ` is connected and every
  `extendGraph Γ v m` has spectral radius at most `2`, then every `extendGraph Γ v m` is a Dynkin
  diagram `A_n` or `D_n`. This is the input from Smith's classification used for alternative (1)
  of Theorems 10.0.1 and 11.0.1.
* `eigenvalues_eq_rootOfUnity_add_inv_of_adjSpectralRadius_le_two`: if `extendGraph Γ v m` has
  spectral radius at most `2`, then each of its eigenvalues is `ζ + ζ⁻¹` for a root of unity `ζ`
  (Kronecker's theorem).
* `not_reciprocal_graphPolyA_of_exists_two_lt`: if `Γ` is connected and some `extendGraph Γ v m₀`
  has spectral radius greater than `2`, then `A = graphPolyA Γ v` is not of the form
  `± X ^ r * polyRev (2 * |V|) A`.
* `exists_unitCircle_rootMultiplicity_le`: for `m` large, the multiplicity of a point `ρ` of the
  unit circle as a root of `X ^ (2 * m + 2) * A - polyRev D A` exceeds its multiplicity as a root
  of `B = gcd(A, polyRev D A)` by at most one (Lemma 10.1.3).

## Implementation notes

* In Lemma 10.1.3 the paper takes for `B` a reciprocal factor of `A` carrying the roots of `A` on
  the unit circle. Here `B` is the greatest common divisor of `A` and its reversal over `ℚ`, and
  the conclusion is a bound on multiplicities, which implies that every repeated root of `F_m` on
  the unit circle is a root of `B`. The threshold is obtained by compactness of the circle and is
  not computed.

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  Comm. Math. Phys. 303 (2011), Section 10.1.
* J. H. Smith, *Some properties of the spectrum of a graph*, Combinatorial Structures and their
  Applications (1970).
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### Extended graphs all of whose spectral radii are at most `2` -/

/-- A graph on `W` is a Dynkin diagram of type `A_n` or `D_n`, where `n = |W|`: it is isomorphic
to the path graph on `n` vertices or, if `n ≥ 4`, to `dynkinDGraph n`. -/
def IsDynkinAD {W : Type*} [Fintype W] (G : SimpleGraph W) : Prop :=
  Nonempty (G ≃g pathGraph (Fintype.card W)) ∨
    (4 ≤ Fintype.card W ∧ Nonempty (G ≃g dynkinDGraph (Fintype.card W)))

/-- Any connected induced subgraph of `pathGraph N` is isomorphic to `pathGraph |S|`. -/
private lemma connected_induce_pathGraph_iso {N : ℕ} {S : Set (Fin N)}
    [Fintype S] (hS : ((pathGraph N).induce S).Connected) :
    Nonempty ((pathGraph N).induce S ≃g pathGraph (Fintype.card S)) := by
  classical
  have hne : (Finset.univ.filter (fun x : Fin N => x ∈ S)).Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := hS.nonempty
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let sFin := Finset.univ.filter (fun x : Fin N => x ∈ S)
  let a := sFin.min' hne
  let b := sFin.max' hne
  have haS : a ∈ S := (Finset.mem_filter.mp (Finset.min'_mem sFin hne)).right
  have hbS : b ∈ S := (Finset.mem_filter.mp (Finset.max'_mem sFin hne)).right
  -- Every vertex between a and b belongs to S by connectedness (path cut)
  have hinterval : ∀ x : Fin N, x ∈ S ↔ a.val ≤ x.val ∧ x.val ≤ b.val := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ sFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact ⟨Finset.min'_le sFin x hx', Finset.le_max' sFin x hx'⟩
    · rintro ⟨hax, hxb⟩
      by_contra hxS
      have hlt_a : a.val < x.val := lt_of_le_of_ne hax (fun h => hxS (by
        have : a = x := Fin.ext h; rwa [← this]))
      obtain ⟨w⟩ := hS ⟨a, haS⟩ ⟨b, hbS⟩
      -- Walk in S from a (val < x) to b (val ≥ x) must step across x
      have hstep : ∀ {u v : S} (p : ((pathGraph N).induce S).Walk u v),
          u.val.val < x.val → x.val ≤ v.val.val → False := by
        intro u v p
        induction p with
        | nil => intro h1 h2; omega
        | @cons u₁ u₂ v hadj p ih =>
          intro h1 h2
          have hadj' : u₁.val.val + 1 = u₂.val.val ∨ u₂.val.val + 1 = u₁.val.val := by
            simpa [SimpleGraph.induce_adj, pathGraph_adj] using hadj
          by_cases hu₂ : u₂.val.val < x.val
          · exact ih hu₂ h2
          · have heq : u₂.val = x := Fin.ext (by omega)
            exact hxS (heq ▸ u₂.property)
      exact hstep w hlt_a hxb
  have hab : a.val ≤ b.val := Finset.min'_le sFin b (Finset.max'_mem sFin hne)
  have hcard : Fintype.card S = b.val - a.val + 1 := by
    have hbij : Fintype.card S = (Finset.Icc a.val b.val).card := by
      have hcardS : Fintype.card S = sFin.card := by
        rw [Fintype.card_of_subtype sFin (fun x => by simp [sFin])]
      rw [hcardS]
      refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ?_)
      · rw [Finset.mem_Icc]
        exact (hinterval x).mp (Finset.mem_filter.mp hx).right
      · rw [Finset.mem_Icc] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinterval ⟨k, by omega⟩).mpr hk⟩
    rw [hbij, Nat.card_Icc]; omega
  let f : S → Fin (Fintype.card S) := fun u => ⟨u.val.val - a.val, by
    have hu := (hinterval u.val).mp u.property; omega⟩
  refine ⟨{
    toFun := f
    invFun := fun i => ⟨⟨a.val + i.val, by omega⟩,
      (hinterval ⟨a.val + i.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
    left_inv := fun u => by
      have hu := (hinterval u.val).mp u.property
      ext; dsimp [f]; omega
    right_inv := fun i => by ext; dsimp [f]; omega
    map_rel_iff' := fun {u v} => by
      have hu := (hinterval u.val).mp u.property
      have hv := (hinterval v.val).mp v.property
      -- Unfold induced-subgraph adjacency
      change (pathGraph (Fintype.card S)).Adj (f u) (f v) ↔ (pathGraph N).Adj u.val v.val
      rw [pathGraph_adj, pathGraph_adj]
      dsimp only [f]
      omega }⟩

/-- Any connected proper induced subgraph of `cycleGraph c` (`c ≥ 3`) is isomorphic to
`pathGraph |S|`. -/
private lemma connected_proper_induce_cycleGraph_iso {c : ℕ} (hc : 3 ≤ c) {S : Set (Fin c)}
    [Fintype S] (hS : ((cycleGraph c).induce S).Connected) (hproper : S ≠ Set.univ) :
    Nonempty ((cycleGraph c).induce S ≃g pathGraph (Fintype.card S)) := by
  classical
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  have ⟨z₀, hz₀⟩ : ∃ z₀ : Fin (c' + 2), z₀ ∉ S := by
    by_contra hall; push Not at hall
    exact hproper (Set.eq_univ_of_forall hall)
  let rot : S → Fin (c' + 2 - 1) := fun u => ⟨((u.val.val + (c' + 2) - z₀.val - 1) % (c' + 2)), by
    have hne : u.val ≠ z₀ := fun h => hz₀ (h ▸ u.property)
    have hlt : (u.val.val + (c' + 2) - z₀.val - 1) % (c' + 2) < c' + 2 := Nat.mod_lt _ (by omega)
    have hnot : (u.val.val + (c' + 2) - z₀.val - 1) % (c' + 2) ≠ c' + 2 - 1 := by
      intro heq
      have : u.val.val = z₀.val := by
        by_cases hcmp : z₀.val < u.val.val
        · have : u.val.val + (c' + 2) - z₀.val - 1 = (c' + 2) + (u.val.val - z₀.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · have : u.val.val + (c' + 2) - z₀.val - 1 < c' + 2 := by omega
          rw [Nat.mod_eq_of_lt this] at heq; omega
      exact hne (Fin.ext this)
    omega⟩
  have hval : ∀ w : S,
      (w.val.val + (c' + 2) - z₀.val - 1) % (c' + 2) =
        if z₀.val < w.val.val then w.val.val - z₀.val - 1
        else w.val.val + (c' + 2) - z₀.val - 1 := by
    intro w
    have hnw : w.val ≠ z₀ := fun h => hz₀ (h ▸ w.property)
    have hzw : w.val.val ≠ z₀.val := fun h => hnw (Fin.ext h)
    split_ifs with h
    · have : w.val.val + (c' + 2) - z₀.val - 1 = (c' + 2) + (w.val.val - z₀.val - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  let e : (cycleGraph (c' + 2)).induce S ↪g pathGraph (c' + 2 - 1) :=
    { toFun := rot
      inj' := fun u v huv => by
        have huv' : (u.val.val + (c' + 2) - z₀.val - 1) % (c' + 2) =
            (v.val.val + (c' + 2) - z₀.val - 1) % (c' + 2) := congrArg Fin.val huv
        have hzu : u.val.val ≠ z₀.val := fun h => hz₀ ((Fin.ext h) ▸ u.property)
        have hzv : v.val.val ≠ z₀.val := fun h => hz₀ ((Fin.ext h) ▸ v.property)
        rw [hval u, hval v] at huv'
        ext; split_ifs at huv' <;> omega
      map_rel_iff' := fun {u v} => by
        have hzu : u.val.val ≠ z₀.val := fun h => hz₀ ((Fin.ext h) ▸ u.property)
        have hzv : v.val.val ≠ z₀.val := fun h => hz₀ ((Fin.ext h) ▸ v.property)
        -- Unfold induced-subgraph adjacency
        change (pathGraph (c' + 2 - 1)).Adj (rot u) (rot v) ↔ (cycleGraph (c' + 2)).Adj u.val v.val
        rw [pathGraph_adj, cycleGraph_adj]
        dsimp only [rot]
        rw [hval u, hval v]
        have hsub : ∀ x y : Fin (c' + 2),
            x - y = (1 : Fin (c' + 2)) ↔
              (x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val = c' + 2 - 1)) := by
          intro x y
          rw [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < c' + 2)]
          by_cases hy : y.val + 1 < c' + 2
          · rw [Nat.mod_eq_of_lt hy]; omega
          · have : y.val + 1 = c' + 2 := by omega
            rw [this, Nat.mod_self]; omega
        rw [hsub u.val v.val, hsub v.val u.val]
        split_ifs <;> omega }
  let T : Set (Fin (c' + 2 - 1)) := Set.range e
  have hiso1 : (cycleGraph (c' + 2)).induce S ≃g (pathGraph (c' + 2 - 1)).induce T :=
    { toEquiv := Equiv.ofInjective e e.injective
      map_rel_iff' := fun {u v} => e.map_rel_iff }
  have hTconn : ((pathGraph (c' + 2 - 1)).induce T).Connected :=
    hS.map hiso1.toHom hiso1.surjective
  obtain ⟨hiso2⟩ := connected_induce_pathGraph_iso hTconn
  have hcard : Fintype.card T = Fintype.card S := (Fintype.card_congr hiso1.toEquiv).symm
  exact ⟨hiso1.trans (hiso2.trans (RelIso.mk (finCongr hcard) (by
    intro i j; simp [pathGraph_adj])))⟩

/-- If an induced subgraph `S` of `smithDoubleForkGraph k` contains the left leaves `0` and `1`
and omits a right leaf `b ∈ {k + 4, k + 5}`, then it is isomorphic to an induced subgraph `T` of
`dynkinDGraph (k + 5)` that still contains `0` and `1`. -/
private lemma graphSmithRepeat_doubleFork_leftFork_embed {k : ℕ}
    {S : Set (Fin (k + 6))} (b : Fin (k + 6)) (hb : b.val = k + 4 ∨ b.val = k + 5)
    (h0S : (⟨0, by omega⟩ : Fin (k + 6)) ∈ S)
    (h1S : (⟨1, by omega⟩ : Fin (k + 6)) ∈ S) (hbS : b ∉ S) :
    ∃ (T : Set (Fin (k + 5))),
      (⟨0, by omega⟩ : Fin (k + 5)) ∈ T ∧ (⟨1, by omega⟩ : Fin (k + 5)) ∈ T ∧
      Nonempty ((smithDoubleForkGraph k).induce S ≃g (dynkinDGraph (k + 5)).induce T) := by
  let f : S → Fin (k + 5) := fun u =>
    if h : u.val.val ≤ k + 4 then ⟨u.val.val, by omega⟩ else ⟨k + 4, by omega⟩
  have hf_val : ∀ u : S, (f u).val = if u.val.val ≤ k + 4 then u.val.val else k + 4 := by
    intro u; dsimp only [f]; split_ifs <;> rfl
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hub : u.val.val ≠ b.val := fun h => hbS ((Fin.ext h) ▸ u.property)
    have hvb : v.val.val ≠ b.val := fun h => hbS ((Fin.ext h) ▸ v.property)
    have hu_lt := u.val.isLt; have hv_lt := v.val.isLt
    have hval := congrArg Fin.val huv
    rw [hf_val u, hf_val v] at hval
    ext; split_ifs at hval <;> omega
  let T : Set (Fin (k + 5)) := Set.range f
  have hiso1 : (smithDoubleForkGraph k).induce S ≃g (dynkinDGraph (k + 5)).induce T :=
    { toEquiv := Equiv.ofInjective f hf_inj
      map_rel_iff' := fun {u v} => by
        have hub : u.val.val ≠ b.val := fun h => hbS ((Fin.ext h) ▸ u.property)
        have hvb : v.val.val ≠ b.val := fun h => hbS ((Fin.ext h) ▸ v.property)
        have hu_lt := u.val.isLt; have hv_lt := v.val.isLt
        -- Unfold induced-subgraph adjacency
        change (dynkinDGraph (k + 5)).Adj (f u) (f v) ↔ (smithDoubleForkGraph k).Adj u.val v.val
        rw [dynkinDGraph_adj, smithDoubleForkGraph_adj, hf_val u, hf_val v]
        split_ifs
        · constructor <;> intro h
          · rcases h with (h | h | ⟨h1, h2⟩) | (h | h | ⟨h1, h2⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega⟩)))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega⟩)))
          · rcases h with (h | h | ⟨h1, h2, _⟩ | _) | (h | h | ⟨h1, h2, _⟩ | _)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))
            · omega
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
            · omega
        · have hv5 : v.val.val = k + 5 := by omega
          rw [hv5]; constructor <;> intro h
          · rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
              first | (exfalso; omega) | exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))
          · rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) |
                (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;>
              first | (exfalso; omega) | exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · have hu5 : u.val.val = k + 5 := by omega
          rw [hu5]; constructor <;> intro h
          · rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
              first | (exfalso; omega) | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))
          · rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) |
                (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;>
              first | (exfalso; omega) | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · have hu5 : u.val.val = k + 5 := by omega
          have hv5 : v.val.val = k + 5 := by omega
          rw [hu5, hv5]; constructor <;> intro h
          · rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
              (exfalso; omega)
          · rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) |
                (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;> (exfalso; omega) }
  exact ⟨T, ⟨⟨⟨0, by omega⟩, h0S⟩, by simp [f]⟩, ⟨⟨⟨1, by omega⟩, h1S⟩, by simp [f]⟩, ⟨hiso1⟩⟩

/-- If a connected induced subgraph `S` of `smithDoubleForkGraph k` contains `0` and `1` and
omits one of `k + 4`, `k + 5`, then it is a Dynkin diagram `A_n` (when `|S| = 3`) or `D_n`
(when `|S| ≥ 4`). -/
private lemma connected_induce_doubleFork_leftFork_isDynkinAD {k : ℕ}
    {S : Set (Fin (k + 6))} [Fintype S]
    (hS : ((smithDoubleForkGraph k).induce S).Connected)
    (b : Fin (k + 6)) (hb : b.val = k + 4 ∨ b.val = k + 5)
    (h0S : (⟨0, by omega⟩ : Fin (k + 6)) ∈ S)
    (h1S : (⟨1, by omega⟩ : Fin (k + 6)) ∈ S) (hbS : b ∉ S) :
    IsDynkinAD ((smithDoubleForkGraph k).induce S) := by
  classical
  obtain ⟨T, h0T, h1T, ⟨hiso1⟩⟩ :=
    graphSmithRepeat_doubleFork_leftFork_embed b hb h0S h1S hbS
  have hTconn := hS.map hiso1.toHom hiso1.surjective
  have h2T : (⟨2, by omega⟩ : Fin (k + 5)) ∈ T := by
    obtain ⟨w⟩ := hTconn ⟨⟨0, by omega⟩, h0T⟩ ⟨⟨1, by omega⟩, h1T⟩
    cases w with
    | @cons _ u _ hadj _ =>
      have hadj' : (dynkinDGraph (k + 5)).Adj ⟨0, by omega⟩ u.val := hadj
      rw [dynkinDGraph_adj] at hadj'
      have hu2 : u.val = ⟨2, by omega⟩ := by ext; dsimp at hadj' ⊢; omega
      exact hu2 ▸ u.property
  let tFin := Finset.univ.filter (fun x : Fin (k + 5) => x ∈ T)
  have htne : tFin.Nonempty := ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2T⟩⟩
  let M := tFin.max' htne
  have hMge2 : 2 ≤ M.val := Finset.le_max' tFin ⟨2, by omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2T⟩)
  have hMT : M ∈ T := (Finset.mem_filter.mp (Finset.max'_mem tFin htne)).right
  have hT_iff : ∀ x : Fin (k + 5), x ∈ T ↔ x.val ≤ M.val := by
    intro x
    constructor
    · intro hx; exact Finset.le_max' tFin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    · intro hxM
      by_cases hx2 : x.val ≤ 2
      · interval_cases hxval : x.val
        · exact (Fin.ext hxval : x = ⟨0, by omega⟩) ▸ h0T
        · exact (Fin.ext hxval : x = ⟨1, by omega⟩) ▸ h1T
        · exact (Fin.ext hxval : x = ⟨2, by omega⟩) ▸ h2T
      · by_contra hxT
        obtain ⟨w⟩ := hTconn ⟨⟨2, by omega⟩, h2T⟩ ⟨M, hMT⟩
        have hstep : ∀ {u v : T} (p : ((dynkinDGraph (k + 5)).induce T).Walk u v),
            u.val.val < x.val → x.val ≤ v.val.val → False := by
          intro u v p
          induction p with
          | nil => intro h1 h2; omega
          | @cons u₁ u₂ v hadj p ih =>
            intro h1 h2
            have hadj' : (dynkinDGraph (k + 5)).Adj u₁.val u₂.val := hadj
            rw [dynkinDGraph_adj] at hadj'
            by_cases hu₂ : u₂.val.val < x.val
            · exact ih hu₂ h2
            · have heq : u₂.val = x := by ext; omega
              exact hxT (heq ▸ u₂.property)
        exact hstep w (by dsimp; omega) hxM
  have hcardT : Fintype.card T = M.val + 1 := by
    have hbij : Fintype.card T = (Finset.range (M.val + 1)).card := by
      have hcard' : Fintype.card T = tFin.card :=
        Fintype.card_of_subtype tFin (fun x => by simp [tFin])
      rw [hcard']
      refine Finset.card_bij (fun x _ => x.val)
        (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((hT_iff x).mp (Finset.mem_filter.mp hx).right)))
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hT_iff _).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hcardS : Fintype.card S = M.val + 1 := (Fintype.card_congr hiso1.toEquiv).trans hcardT
  by_cases hM2 : M.val = 2
  · have hS3 : Fintype.card S = 3 := by omega
    let p3f : T → Fin (Fintype.card S) := fun u =>
      if u.val.val = 0 then ⟨0, by omega⟩
      else if u.val.val = 2 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    let p3g : Fin (Fintype.card S) → T := fun i =>
      if i.val = 0 then ⟨⟨0, by omega⟩, h0T⟩
      else if i.val = 1 then ⟨⟨2, by omega⟩, h2T⟩
      else ⟨⟨1, by omega⟩, h1T⟩
    let isoP3 : (dynkinDGraph (k + 5)).induce T ≃g pathGraph (Fintype.card S) :=
      { toFun := p3f
        invFun := p3g
        left_inv := fun u => by
          rcases u with ⟨⟨uv, huv⟩, hu⟩
          have hu' : uv ≤ 2 := by have := (hT_iff ⟨uv, huv⟩).mp hu; dsimp at this; omega
          interval_cases uv <;> rfl
        right_inv := fun i => by
          rcases i with ⟨iv, hiv⟩
          have hiv' : iv < 3 := by omega
          interval_cases iv <;> rfl
        map_rel_iff' := fun {u v} => by
          rcases u with ⟨⟨uv, huv⟩, hu⟩
          rcases v with ⟨⟨vv, hvv⟩, hv⟩
          have hu' : uv ≤ 2 := by have := (hT_iff ⟨uv, huv⟩).mp hu; dsimp at this; omega
          have hv' : vv ≤ 2 := by have := (hT_iff ⟨vv, hvv⟩).mp hv; dsimp at this; omega
          -- Unfold induced-subgraph adjacency
          change (pathGraph (Fintype.card S)).Adj (p3f _) (p3f _) ↔ (dynkinDGraph (k + 5)).Adj _ _
          rw [pathGraph_adj, dynkinDGraph_adj]
          interval_cases uv <;> interval_cases vv <;> simp [p3f] }
    exact Or.inl ⟨hiso1.trans isoP3⟩
  · refine Or.inr ⟨by omega, ⟨hiso1.trans {
      toFun := fun u => ⟨u.val.val, by have hu := (hT_iff u.val).mp u.property; omega⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, (hT_iff ⟨i.val, by omega⟩).mpr (by dsimp; omega)⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun i => by ext; rfl
      map_rel_iff' := fun {u v} => by
        -- Unfold induced-subgraph adjacency
        change (dynkinDGraph (Fintype.card S)).Adj _ _ ↔ (dynkinDGraph (k + 5)).Adj u.val v.val
        rw [dynkinDGraph_adj, dynkinDGraph_adj]; rfl }⟩⟩

/-- If a connected induced subgraph `S` of `smithDoubleForkGraph k` misses one left leaf and one
right leaf, then it is isomorphic to `pathGraph |S|`. -/
private lemma connected_induce_doubleFork_bothMissed_isDynkinAD {k : ℕ}
    {S : Set (Fin (k + 6))} [Fintype S]
    (hS : ((smithDoubleForkGraph k).induce S).Connected)
    (a b : Fin (k + 6)) (ha : a.val = 0 ∨ a.val = 1) (hb : b.val = k + 4 ∨ b.val = k + 5)
    (haS : a ∉ S) (hbS : b ∉ S) :
    IsDynkinAD ((smithDoubleForkGraph k).induce S) := by
  classical
  let fpath : S → Fin (k + 4) := fun u =>
    if h1 : u.val.val ≤ 1 then ⟨0, by omega⟩
    else if h2 : u.val.val ≤ k + 3 then ⟨u.val.val - 1, by omega⟩
    else ⟨k + 3, by omega⟩
  have hfval : ∀ w : S,
      (fpath w).val =
        if w.val.val ≤ 1 then 0 else if w.val.val ≤ k + 3 then w.val.val - 1 else k + 3 := by
    intro w; dsimp only [fpath]; split_ifs <;> rfl
  have hfpath_adj : ∀ u v : S,
      (pathGraph (k + 4)).Adj (fpath u) (fpath v) ↔ (smithDoubleForkGraph k).Adj u.val v.val := by
    intro u v
    have hu_lt := u.val.isLt; have hv_lt := v.val.isLt
    rw [pathGraph_adj, smithDoubleForkGraph_adj, hfval u, hfval v]
    by_cases hu1 : u.val.val ≤ 1 <;> by_cases hv1 : v.val.val ≤ 1
    · simp only [hu1, hv1, ↓reduceIte]; constructor <;> intro h <;> omega
    · by_cases hv3 : v.val.val ≤ k + 3
      · simp only [hu1, hv1, hv3, ↓reduceIte]; constructor <;> intro h <;> omega
      · simp only [hu1, hv1, hv3, ↓reduceIte]; constructor <;> intro h <;> omega
    · by_cases hu3 : u.val.val ≤ k + 3
      · simp only [hu1, hu3, hv1, ↓reduceIte]; constructor <;> intro h <;> omega
      · simp only [hu1, hu3, hv1, ↓reduceIte]; constructor <;> intro h <;> omega
    · by_cases hu3 : u.val.val ≤ k + 3 <;> by_cases hv3 : v.val.val ≤ k + 3
      · simp only [hu1, hu3, hv1, hv3, ↓reduceIte]; constructor <;> intro h <;> omega
      · simp only [hu1, hu3, hv1, hv3, ↓reduceIte]; constructor <;> intro h <;> omega
      · simp only [hu1, hu3, hv1, hv3, ↓reduceIte]; constructor <;> intro h <;> omega
      · simp only [hu1, hu3, hv1, hv3, ↓reduceIte]; constructor <;> intro h <;> omega
  let e : (smithDoubleForkGraph k).induce S ↪g pathGraph (k + 4) :=
    { toFun := fpath
      inj' := fun u v huv => by
        have hua : u.val.val ≠ a.val := fun h => haS ((Fin.ext h) ▸ u.property)
        have hub : u.val.val ≠ b.val := fun h => hbS ((Fin.ext h) ▸ u.property)
        have hva : v.val.val ≠ a.val := fun h => haS ((Fin.ext h) ▸ v.property)
        have hvb : v.val.val ≠ b.val := fun h => hbS ((Fin.ext h) ▸ v.property)
        have hu_lt := u.val.isLt; have hv_lt := v.val.isLt
        have hval := congrArg Fin.val huv
        rw [hfval u, hfval v] at hval
        ext; split_ifs at hval <;> omega
      map_rel_iff' := fun {u v} => hfpath_adj u v }
  let T : Set (Fin (k + 4)) := Set.range e
  have hiso1 : (smithDoubleForkGraph k).induce S ≃g (pathGraph (k + 4)).induce T :=
    { toEquiv := Equiv.ofInjective e e.injective
      map_rel_iff' := fun {u v} => e.map_rel_iff }
  have hTconn := hS.map hiso1.toHom hiso1.surjective
  obtain ⟨hiso2⟩ := connected_induce_pathGraph_iso hTconn
  have hcard : Fintype.card T = Fintype.card S := (Fintype.card_congr hiso1.toEquiv).symm
  exact Or.inl ⟨hiso1.trans (hiso2.trans (RelIso.mk (finCongr hcard) (by
    intro i j; simp [pathGraph_adj])))⟩

/-- The automorphism `u ↦ (k + 5) - u` of `smithDoubleForkGraph k` exchanging its two forks. -/
private def graphSmithRepeat_doubleFork_revIso (k : ℕ) :
    smithDoubleForkGraph k ≃g smithDoubleForkGraph k :=
  { toFun := fun u => ⟨k + 5 - u.val, by omega⟩
    invFun := fun u => ⟨k + 5 - u.val, by omega⟩
    left_inv := fun u => by ext; dsimp; omega
    right_inv := fun u => by ext; dsimp; omega
    map_rel_iff' := fun {u v} => by
      simp only [smithDoubleForkGraph_adj]
      have hu_lt := u.isLt; have hv_lt := v.isLt
      have hfwd : ∀ a b : Fin (k + 6),
          ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) ∨
            (2 ≤ a.val ∧ a.val + 1 = b.val ∧ b.val ≤ k + 4) ∨
            (a.val = k + 3 ∧ b.val = k + 5)) →
          (((k + 5 - a.val = 0 ∧ k + 5 - b.val = 2) ∨ (k + 5 - a.val = 1 ∧ k + 5 - b.val = 2) ∨
            (2 ≤ k + 5 - a.val ∧ k + 5 - a.val + 1 = k + 5 - b.val ∧ k + 5 - b.val ≤ k + 4) ∨
            (k + 5 - a.val = k + 3 ∧ k + 5 - b.val = k + 5)) ∨
           ((k + 5 - b.val = 0 ∧ k + 5 - a.val = 2) ∨ (k + 5 - b.val = 1 ∧ k + 5 - a.val = 2) ∨
            (2 ≤ k + 5 - b.val ∧ k + 5 - b.val + 1 = k + 5 - a.val ∧ k + 5 - a.val ≤ k + 4) ∨
            (k + 5 - b.val = k + 3 ∧ k + 5 - a.val = k + 5))) := by
        intro a b hab
        have ha := a.isLt; have hb := b.isLt
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        · by_cases hb4 : b.val = k + 4
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      constructor
      · intro h
        have h1 : ∀ x : Fin (k + 6), k + 5 - (k + 5 - x.val) = x.val := fun x => by
          have := x.isLt; omega
        rcases h with h1' | h2'
        · simpa [h1] using hfwd ⟨k + 5 - u.val, by omega⟩ ⟨k + 5 - v.val, by omega⟩ h1'
        · simpa [h1] using (hfwd ⟨k + 5 - v.val, by omega⟩ ⟨k + 5 - u.val, by omega⟩ h2').symm
      · intro h
        rcases h with h1 | h2
        · exact hfwd u v h1
        · exact (hfwd v u h2).symm }

/-- Any connected proper induced subgraph of `smithDoubleForkGraph k` is a Dynkin diagram of type
`A_n` or `D_n`. -/
private lemma connected_proper_induce_doubleFork_isDynkinAD {k : ℕ}
    {S : Set (Fin (k + 6))} [Fintype S]
    (hS : ((smithDoubleForkGraph k).induce S).Connected) (hproper : S ≠ Set.univ) :
    IsDynkinAD ((smithDoubleForkGraph k).induce S) := by
  classical
  let revIso := graphSmithRepeat_doubleFork_revIso k
  have hmiss_leaf : (⟨0, by omega⟩ : Fin (k + 6)) ∉ S ∨ (⟨1, by omega⟩ : Fin (k + 6)) ∉ S ∨
      (⟨k + 4, by omega⟩ : Fin (k + 6)) ∉ S ∨ (⟨k + 5, by omega⟩ : Fin (k + 6)) ∉ S := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h0, h1, h4, h5⟩
    apply hproper; ext x; simp only [Set.mem_univ, iff_true]
    by_cases hx : x.val ≤ 1 ∨ k + 4 ≤ x.val
    · rcases hx with hx1 | hx4
      · interval_cases hxv : x.val
        · exact (Fin.ext hxv : x = ⟨0, by omega⟩) ▸ h0
        · exact (Fin.ext hxv : x = ⟨1, by omega⟩) ▸ h1
      · rcases (by omega : x.val = k + 4 ∨ x.val = k + 5) with hxv | hxv
        · exact (Fin.ext hxv : x = ⟨k + 4, by omega⟩) ▸ h4
        · exact (Fin.ext hxv : x = ⟨k + 5, by omega⟩) ▸ h5
    · by_contra hxS
      obtain ⟨w⟩ := hS ⟨⟨0, by omega⟩, h0⟩ ⟨⟨k + 4, by omega⟩, h4⟩
      have hstep : ∀ {u v : S} (p : ((smithDoubleForkGraph k).induce S).Walk u v),
          u.val.val < x.val → x.val ≤ v.val.val → False := by
        intro u v p
        induction p with
        | nil => intro h1 h2; omega
        | @cons u₁ u₂ v hadj p ih =>
          intro h1 h2
          have hadj' : (smithDoubleForkGraph k).Adj u₁.val u₂.val := hadj
          by_cases hu₂ : u₂.val.val < x.val
          · exact ih hu₂ h2
          · have heq : u₂.val = x := by rw [smithDoubleForkGraph_adj] at hadj'; ext; omega
            exact hxS (heq ▸ u₂.property)
      exact hstep w (by dsimp; omega) (by dsimp; omega)
  by_cases hL : (⟨0, by omega⟩ : Fin (k + 6)) ∉ S ∨ (⟨1, by omega⟩ : Fin (k + 6)) ∉ S
  · by_cases hR : (⟨k + 4, by omega⟩ : Fin (k + 6)) ∉ S ∨ (⟨k + 5, by omega⟩ : Fin (k + 6)) ∉ S
    · rcases hL with h0 | h1 <;> rcases hR with h4 | h5
      · exact connected_induce_doubleFork_bothMissed_isDynkinAD hS ⟨0, by omega⟩ ⟨k + 4, by omega⟩
          (Or.inl rfl) (Or.inl rfl) h0 h4
      · exact connected_induce_doubleFork_bothMissed_isDynkinAD hS ⟨0, by omega⟩ ⟨k + 5, by omega⟩
          (Or.inl rfl) (Or.inr rfl) h0 h5
      · exact connected_induce_doubleFork_bothMissed_isDynkinAD hS ⟨1, by omega⟩ ⟨k + 4, by omega⟩
          (Or.inr rfl) (Or.inl rfl) h1 h4
      · exact connected_induce_doubleFork_bothMissed_isDynkinAD hS ⟨1, by omega⟩ ⟨k + 5, by omega⟩
          (Or.inr rfl) (Or.inr rfl) h1 h5
    · push Not at hR
      let S' : Set (Fin (k + 6)) := revIso '' S
      have hisoRev : (smithDoubleForkGraph k).induce S ≃g (smithDoubleForkGraph k).induce S' :=
        { toFun := fun u => ⟨revIso u.val, ⟨u.val, u.property, rfl⟩⟩
          invFun := fun u => ⟨revIso.symm u.val, by
            rcases u.property with ⟨w, hw, hw'⟩
            rw [← hw', revIso.symm_apply_apply]; exact hw⟩
          left_inv := fun u => Subtype.ext (revIso.symm_apply_apply u.val)
          right_inv := fun u => Subtype.ext (revIso.apply_symm_apply u.val)
          map_rel_iff' := fun {u v} => revIso.map_rel_iff }
      have hS'conn := hS.map hisoRev.toHom hisoRev.surjective
      have h0' : (⟨0, by omega⟩ : Fin (k + 6)) ∈ S' :=
        ⟨⟨k + 5, by omega⟩, hR.right, by ext; simp [revIso, graphSmithRepeat_doubleFork_revIso]⟩
      have h1' : (⟨1, by omega⟩ : Fin (k + 6)) ∈ S' :=
        ⟨⟨k + 4, by omega⟩, hR.left, by ext; simp [revIso, graphSmithRepeat_doubleFork_revIso]⟩
      have hD' : IsDynkinAD ((smithDoubleForkGraph k).induce S') := by
        rcases hL with h0 | h1
        · refine connected_induce_doubleFork_leftFork_isDynkinAD hS'conn ⟨k + 5, by omega⟩
            (Or.inr rfl) h0' h1' fun ⟨w, hw, hw'⟩ => h0 ?_
          have hw_lt := w.isLt
          have hval : k + 5 - w.val = k + 5 := congrArg Fin.val hw'
          exact (by ext; dsimp only; omega : w = ⟨0, by omega⟩) ▸ hw
        · refine connected_induce_doubleFork_leftFork_isDynkinAD hS'conn ⟨k + 4, by omega⟩
            (Or.inl rfl) h0' h1' fun ⟨w, hw, hw'⟩ => h1 ?_
          have hw_lt := w.isLt
          have hval : k + 5 - w.val = k + 4 := congrArg Fin.val hw'
          exact (by ext; dsimp only; omega : w = ⟨1, by omega⟩) ▸ hw
      have hcard : Fintype.card S' = Fintype.card S := (Fintype.card_congr hisoRev.toEquiv).symm
      rcases hD' with he | ⟨h4, he⟩
      · obtain ⟨e⟩ := he
        exact Or.inl ⟨hisoRev.trans (e.trans (RelIso.mk (finCongr hcard) (by
          intro i j; simp [pathGraph_adj])))⟩
      · obtain ⟨e⟩ := he
        exact Or.inr ⟨hcard ▸ h4, ⟨hisoRev.trans (e.trans (RelIso.mk (finCongr hcard) (by
          intro i j; rw [dynkinDGraph_adj, dynkinDGraph_adj]; rfl)))⟩⟩
  · push Not at hL
    have hR : (⟨k + 4, by omega⟩ : Fin (k + 6)) ∉ S ∨ (⟨k + 5, by omega⟩ : Fin (k + 6)) ∉ S := by
      rcases hmiss_leaf with h0 | h1 | h4 | h5
      · exact absurd hL.left h0
      · exact absurd hL.right h1
      · exact Or.inl h4
      · exact Or.inr h5
    rcases hR with h4 | h5
    · exact connected_induce_doubleFork_leftFork_isDynkinAD hS ⟨k + 4, by omega⟩
        (Or.inl rfl) hL.left hL.right h4
    · exact connected_induce_doubleFork_leftFork_isDynkinAD hS ⟨k + 5, by omega⟩
        (Or.inr rfl) hL.left hL.right h5

/-- If `Γ` is connected and `extendGraph Γ v m` has spectral radius at most `2` for every `m`,
then every `extendGraph Γ v m` is a Dynkin diagram `A_n` or `D_n`. The proof applies Smith's
classification of the connected graphs of spectral radius at most `2` to a larger member of the
family, of which `extendGraph Γ v m` is a proper connected induced subgraph. -/
theorem isDynkinAD_of_forall_adjSpectralRadius_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V)
    (hle : ∀ m : ℕ, (extendGraph Γ v m).adjSpectralRadius ≤ 2) (m : ℕ) :
    IsDynkinAD (extendGraph Γ v m) := by
  classical
  let M := m + 10
  have hMconn := connected_extendGraph hΓ v M
  have hMsub : (extendGraph Γ v M).IsSmithSubgraph :=
    (hMconn.adjSpectralRadius_le_two_iff_isSmithSubgraph).mp (hle M)
  have hMcard : 10 ≤ Fintype.card (V ⊕ Fin M) := by
    have hv : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [Fintype.card_sum, Fintype.card_fin, M]; omega
  -- Embedding extendGraph Γ v m ↪g extendGraph Γ v M
  let embM : extendGraph Γ v m ↪g extendGraph Γ v M :=
    { toFun := Sum.map id (Fin.castLE (by omega : m ≤ M))
      inj' := Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective _⟩
      map_rel_iff' := fun {x y} => by
        cases x <;> cases y <;> rw [extendGraph_adj, extendGraph_adj] <;> rfl }
  have hcard_lt : Fintype.card (V ⊕ Fin m) < Fintype.card (V ⊕ Fin M) := by
    simp [Fintype.card_sum, M]
  rw [SimpleGraph.isSmithSubgraph_def] at hMsub
  rcases hMsub with ⟨c, hc, hf⟩ | hf | ⟨k, hf⟩ | hf | hf | hf
  · -- Embedded in cycleGraph c
    obtain ⟨f⟩ := hf
    let g := embM.trans f
    let S : Set (Fin c) := Set.range g
    have hiso : extendGraph Γ v m ≃g (cycleGraph c).induce S :=
      { toEquiv := Equiv.ofInjective g g.injective
        map_rel_iff' := fun {x y} => g.map_rel_iff }
    have hSconn := (connected_extendGraph hΓ v m).map hiso.toHom hiso.surjective
    have hproper : S ≠ Set.univ := by
      intro huniv
      have hcardS : Fintype.card S = c := by
        have hEq : S ≃ Fin c :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, huniv ▸ Set.mem_univ x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa using Fintype.card_congr hEq
      have hcard1 : Fintype.card (V ⊕ Fin m) = c :=
        (Fintype.card_congr hiso.toEquiv).trans hcardS
      have hcard2 : Fintype.card (V ⊕ Fin M) ≤ c := by
        simpa using Fintype.card_le_of_injective f f.injective
      omega
    obtain ⟨hiso2⟩ := connected_proper_induce_cycleGraph_iso hc hSconn hproper
    have hcard : Fintype.card S = Fintype.card (V ⊕ Fin m) :=
      (Fintype.card_congr hiso.toEquiv).symm
    exact Or.inl ⟨hiso.trans (hiso2.trans (RelIso.mk (finCongr hcard) (by
      intro i j; simp [pathGraph_adj])))⟩
  · obtain ⟨f⟩ := hf
    have := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at this; omega
  · -- Embedded in smithDoubleForkGraph k
    obtain ⟨f⟩ := hf
    let g := embM.trans f
    let S : Set (Fin (k + 6)) := Set.range g
    have hiso : extendGraph Γ v m ≃g (smithDoubleForkGraph k).induce S :=
      { toEquiv := Equiv.ofInjective g g.injective
        map_rel_iff' := fun {x y} => g.map_rel_iff }
    have hSconn := (connected_extendGraph hΓ v m).map hiso.toHom hiso.surjective
    have hproper : S ≠ Set.univ := by
      intro huniv
      have hcardS : Fintype.card S = k + 6 := by
        have hEq : S ≃ Fin (k + 6) :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, huniv ▸ Set.mem_univ x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa using Fintype.card_congr hEq
      have hcard1 : Fintype.card (V ⊕ Fin m) = k + 6 :=
        (Fintype.card_congr hiso.toEquiv).trans hcardS
      have hcard2 : Fintype.card (V ⊕ Fin M) ≤ k + 6 := by
        simpa using Fintype.card_le_of_injective f f.injective
      omega
    have hAD := connected_proper_induce_doubleFork_isDynkinAD hSconn hproper
    have hcard : Fintype.card S = Fintype.card (V ⊕ Fin m) :=
      (Fintype.card_congr hiso.toEquiv).symm
    rcases hAD with he | ⟨h4, he⟩
    · obtain ⟨e⟩ := he
      exact Or.inl ⟨hiso.trans (e.trans (RelIso.mk (finCongr hcard) (by
        intro i j; simp [pathGraph_adj])))⟩
    · obtain ⟨e⟩ := he
      exact Or.inr ⟨hcard ▸ h4, ⟨hiso.trans (e.trans (RelIso.mk (finCongr hcard) (by
        intro i j; rw [dynkinDGraph_adj, dynkinDGraph_adj]; rfl)))⟩⟩
  · obtain ⟨f⟩ := hf
    have := Fintype.card_le_of_injective f f.injective; simp only [Fintype.card_fin] at this; omega
  · obtain ⟨f⟩ := hf
    have := Fintype.card_le_of_injective f f.injective; simp only [Fintype.card_fin] at this; omega
  · obtain ⟨f⟩ := hf
    have := Fintype.card_le_of_injective f f.injective; simp only [Fintype.card_fin] at this; omega

/-- If `extendGraph Γ v m` has spectral radius at most `2`, then every eigenvalue of
`extendGraph Γ v m` has the form `ζ + ζ⁻¹` for some root of unity `ζ`. -/
theorem eigenvalues_eq_rootOfUnity_add_inv_of_adjSpectralRadius_le_two {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ)
    (hle : (extendGraph Γ v m).adjSpectralRadius ≤ 2)
    (i : Fin (Fintype.card (V ⊕ Fin m))) :
    ∃ ζ : ℂ, IsRootOfUnity ζ ∧ ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ζ + ζ⁻¹ := by
  set lam : ℂ := ((extendGraph Γ v m).adjEigenvalues i : ℂ)
  have hroot : Polynomial.aeval lam (extendCharpoly Γ v m) = 0 := by
    have h1 := eval_charpoly_adjMatrix_adjEigenvalues (extendGraph Γ v m) i
    rw [← extendCharpoly_map_real] at h1
    have hcomp : algebraMap ℤ ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
      ext; simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcomp, ← Polynomial.map_map]
    -- Rewrite real-to-complex cast as `Complex.ofRealHom`
    change Polynomial.eval (Complex.ofRealHom ((extendGraph Γ v m).adjEigenvalues i)) _ = 0
    rw [Polynomial.eval_map_apply, h1, map_zero]
  have hint : IsIntegral ℤ lam := ⟨extendCharpoly Γ v m, extendCharpoly_monic Γ v m, hroot⟩
  have halg : IsAlgebraic ℚ lam := hint.tower_top.isAlgebraic
  have hdvd : minpoly ℚ lam ∣ (extendCharpoly Γ v m).map (Int.castRingHom ℚ) := by
    apply minpoly.dvd
    have hcomp : algebraMap ℤ ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := by ext; simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hcomp]
    exact hroot
  have htr : IsTotallyReal lam := by
    rw [isTotallyReal_iff]
    refine ⟨halg, fun z hz => ?_⟩
    have hzP : Polynomial.aeval z (extendCharpoly Γ v m) = 0 := by
      have hzmin : Polynomial.aeval z (minpoly ℚ lam) = 0 := (Polynomial.mem_rootSet.mp hz).right
      obtain ⟨q, hq⟩ := hdvd
      have hcomp : algebraMap ℤ ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := by ext; simp
      rw [Polynomial.aeval_def, hcomp, ← Polynomial.eval₂_map, hq, Polynomial.eval₂_mul]
      have hzmin' : Polynomial.eval₂ (algebraMap ℚ ℂ) z (minpoly ℚ lam) = 0 := hzmin
      rw [hzmin', zero_mul]
    obtain ⟨j, rfl⟩ := isReal_of_aeval_extendCharpoly_eq_zero Γ v m hzP
    simp
  have hho : house lam ≤ 2 := by
    obtain ⟨z, hz, hznorm⟩ := exists_conjugate_norm_eq_house halg
    rw [← hznorm]
    have hzP : Polynomial.aeval z (extendCharpoly Γ v m) = 0 := by
      have hzmin : Polynomial.aeval z (minpoly ℚ lam) = 0 := (Polynomial.mem_rootSet.mp hz).right
      obtain ⟨q, hq⟩ := hdvd
      have hcomp : algebraMap ℤ ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := by ext; simp
      rw [Polynomial.aeval_def, hcomp, ← Polynomial.eval₂_map, hq, Polynomial.eval₂_mul]
      have hzmin' : Polynomial.eval₂ (algebraMap ℚ ℂ) z (minpoly ℚ lam) = 0 := hzmin
      rw [hzmin', zero_mul]
    obtain ⟨j, rfl⟩ := isReal_of_aeval_extendCharpoly_eq_zero Γ v m hzP
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_adjEigenvalues_le_adjSpectralRadius (extendGraph Γ v m) j).trans hle
  exact exists_rootOfUnity_add_inv_of_house_le_two hint htr hho

/-- The polynomial `graphPolyA Γ v` is nonzero. -/
private lemma graphSmithRepeat_graphPolyA_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    graphPolyA Γ v ≠ 0 := by
  intro hA0
  have hF0 := extendRecipPoly_formula Γ v 0
  rw [hA0, polyRev_zero, mul_zero, sub_zero] at hF0
  have hX2 : (Polynomial.X ^ 2 - 1 : ℤ[X]) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; simp at this
  have hFm0 : extendRecipPoly Γ v 0 = 0 := (mul_eq_zero.mp hF0).resolve_left hX2
  have hP0_zero : ∀ q : ℚ, q ≠ 0 → Polynomial.aeval (q + q⁻¹) (extendCharpoly Γ v 0) = 0 := by
    intro q hq
    have h := aeval_recipLift (K := ℚ)
      (N := Fintype.card V + 0) (P := extendCharpoly Γ v 0)
      (by rw [extendCharpoly_natDegree]) hq
    rw [← extendRecipPoly_def, hFm0, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hq)
  have hinf : Set.Infinite (Set.range (fun n : ℕ => ((n + 1 : ℚ) + ((n + 1 : ℚ))⁻¹))) := by
    refine Set.infinite_range_of_injective fun a b hab => ?_
    have ha : (1 : ℚ) ≤ a + 1 := by exact_mod_cast Nat.succ_pos a
    have hb : (1 : ℚ) ≤ b + 1 := by exact_mod_cast Nat.succ_pos b
    have ha0 : (a : ℚ) + 1 ≠ 0 := by linarith
    have hb0 : (b : ℚ) + 1 ≠ 0 := by linarith
    have hdiff : ((a : ℚ) + 1 - ((b : ℚ) + 1)) *
        (1 - 1 / (((a : ℚ) + 1) * ((b : ℚ) + 1))) = 0 := by
      field_simp at hab ⊢; linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact_mod_cast (show (a : ℚ) = b by linarith)
    · have hprod : ((a : ℚ) + 1) * ((b : ℚ) + 1) = 1 := by field_simp at h2; linarith
      have ha1 : (a : ℚ) + 1 = 1 := by nlinarith
      have hb1 : (b : ℚ) + 1 = 1 := by nlinarith
      exact_mod_cast (show (a : ℚ) = b by linarith)
  have hP0ne : (extendCharpoly Γ v 0).map (Int.castRingHom ℚ) ≠ 0 :=
    ((extendCharpoly_monic Γ v 0).map (Int.castRingHom ℚ)).ne_zero
  have hsub : Set.range (fun n : ℕ => ((n + 1 : ℚ) + ((n + 1 : ℚ))⁻¹)) ⊆
      ((extendCharpoly Γ v 0).map (Int.castRingHom ℚ)).roots.toFinset := by
    rintro _ ⟨n, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0ne, Polynomial.IsRoot.def]
    have hP0 := hP0_zero (n + 1) (by positivity)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hP0
  exact hinf ((Finset.finite_toSet _).subset hsub)

/-- If `Γ` is connected and some `extendGraph Γ v m₀` has spectral radius greater than `2`, then
`A = graphPolyA Γ v` is neither reciprocal nor anti-reciprocal up to a power of `X`: there are no
`ε = ± 1` and `r` with `A = ε * X ^ r * polyRev (2 * |V|) A`. -/
theorem not_reciprocal_graphPolyA_of_exists_two_lt {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V)
    (hgt : ∃ m₀ : ℕ, 2 < (extendGraph Γ v m₀).adjSpectralRadius) :
    ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      graphPolyA Γ v = Polynomial.C ε * Polynomial.X ^ r *
        polyRev (2 * Fintype.card V) (graphPolyA Γ v) := by
  rintro ⟨ε, r, hε, hrec⟩
  obtain ⟨m₀, hm₀⟩ := hgt
  have hAne : graphPolyA Γ v ≠ 0 := graphSmithRepeat_graphPolyA_ne_zero Γ v
  -- For every m ≥ m₀, ρ(Γ_m) > 2 gives a real root ρ_m > 1 of F_m(t), hence a root of A(t).
  have hrootA : ∀ m ≥ m₀, ∃ ρ : ℝ, 1 < ρ ∧ ρ + ρ⁻¹ = (extendGraph Γ v m).adjSpectralRadius ∧
      Polynomial.aeval (ρ : ℂ) (graphPolyA Γ v) = 0 := by
    intro m hm
    have hstrict := adjSpectralRadius_extendGraph_strictMono hΓ v
    have hlam_gt : 2 < (extendGraph Γ v m).adjSpectralRadius := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact hm₀
      · exact hm₀.trans (hstrict hlt)
    set lam := (extendGraph Γ v m).adjSpectralRadius
    have hdisc : 0 < lam ^ 2 - 4 := by nlinarith
    set ρ : ℝ := (lam + Real.sqrt (lam ^ 2 - 4)) / 2
    have hsqrt_pos : 0 < Real.sqrt (lam ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
    have hρ_gt : 1 < ρ := by dsimp [ρ]; linarith
    have hρ_ne : ρ ≠ 0 := by linarith
    have hsum : ρ + ρ⁻¹ = lam := by
      have hsq : Real.sqrt (lam ^ 2 - 4) ^ 2 = lam ^ 2 - 4 := Real.sq_sqrt hdisc.le
      have hprod : ρ * ((lam - Real.sqrt (lam ^ 2 - 4)) / 2) = 1 := by dsimp [ρ]; nlinarith
      rw [inv_eq_of_mul_eq_one_right hprod]; dsimp [ρ]; ring
    have hne : Nonempty (V ⊕ Fin m) := ⟨.inl v⟩
    have hcard_pos : 0 < Fintype.card (V ⊕ Fin m) := Fintype.card_pos
    have hlam_eig : lam = (extendGraph Γ v m).adjEigenvalues ⟨0, hcard_pos⟩ :=
      SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero (extendGraph Γ v m)
    have hP0 : Polynomial.aeval (lam : ℂ) (extendCharpoly Γ v m) = 0 := by
      have h1 := eval_charpoly_adjMatrix_adjEigenvalues (extendGraph Γ v m) ⟨0, hcard_pos⟩
      rw [← hlam_eig, ← extendCharpoly_map_real] at h1
      have hcomp : algebraMap ℤ ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcomp, ← Polynomial.map_map]
      -- Rewrite real-to-complex cast as `Complex.ofRealHom`
      change Polynomial.eval (Complex.ofRealHom lam) _ = 0
      rw [Polynomial.eval_map_apply, h1, map_zero]
    have hFm0 : Polynomial.aeval (ρ : ℂ) (extendRecipPoly Γ v m) = 0 := by
      rw [extendRecipPoly_def, aeval_recipLift (by rw [extendCharpoly_natDegree])
        (Complex.ofReal_ne_zero.mpr hρ_ne)]
      have hcast : (ρ : ℂ) + (ρ : ℂ)⁻¹ = (lam : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_add, hsum]
      rw [hcast, hP0, mul_zero]
    have hform := congrArg (Polynomial.aeval (ρ : ℂ)) (extendRecipPoly_formula Γ v m)
    rw [map_mul, hFm0, mul_zero, map_sub, map_mul, map_pow, Polynomial.aeval_X] at hform
    have hrec_eval := congrArg (Polynomial.aeval (ρ : ℂ)) hrec
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hrec_eval
    have hfac : ((ρ : ℂ) ^ (2 * m + 2) * ((ε : ℂ) * (ρ : ℂ) ^ r) - 1) *
        Polynomial.aeval (ρ : ℂ) (polyRev (2 * Fintype.card V) (graphPolyA Γ v)) = 0 := by
      rw [hrec_eval] at hform; linear_combination -hform
    have hfac1_ne : (ρ : ℂ) ^ (2 * m + 2) * ((ε : ℂ) * (ρ : ℂ) ^ r) - 1 ≠ 0 := by
      intro heq
      have hnorm := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp heq)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < ρ), norm_one] at hnorm
      have hεnorm : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
      rw [hεnorm, one_mul, ← pow_add] at hnorm
      have hgt1 : 1 < ρ ^ (2 * m + 2 + r) := one_lt_pow₀ hρ_gt (by omega)
      linarith
    have hrev_zero : Polynomial.aeval (ρ : ℂ) (polyRev (2 * Fintype.card V) (graphPolyA Γ v)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hfac1_ne
    exact ⟨ρ, hρ_gt, hsum, by rw [hrec_eval, hrev_zero, mul_zero]⟩
  choose ρ hρ_gt hρ_sum hρ_root using hrootA
  have hinj : Function.Injective (fun k : ℕ => (ρ (m₀ + k) (Nat.le_add_right m₀ k) : ℂ)) := by
    intro a b hab
    have hr : ρ (m₀ + a) (Nat.le_add_right m₀ a) = ρ (m₀ + b) (Nat.le_add_right m₀ b) :=
      Complex.ofReal_injective hab
    have hlam : (extendGraph Γ v (m₀ + a)).adjSpectralRadius =
        (extendGraph Γ v (m₀ + b)).adjSpectralRadius := by
      rw [← hρ_sum (m₀ + a) (Nat.le_add_right m₀ a), ← hρ_sum (m₀ + b) (Nat.le_add_right m₀ b), hr]
    have hab' := (adjSpectralRadius_extendGraph_strictMono hΓ v).injective hlam
    omega
  have hinf := Set.infinite_range_of_injective hinj
  have hAneC : (graphPolyA Γ v).map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    exact hAne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
  have hsub : Set.range (fun k : ℕ => (ρ (m₀ + k) (Nat.le_add_right m₀ k) : ℂ)) ⊆
      ((graphPolyA Γ v).map (Int.castRingHom ℂ)).roots.toFinset := by
    rintro _ ⟨k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hAneC, Polynomial.IsRoot.def]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      hρ_root (m₀ + k) (Nat.le_add_right m₀ k)
  exact hinf ((Finset.finite_toSet _).subset hsub)

/-! ### Lemma 10.1.3: repeated roots on the unit circle -/

/-- Degree-`n` reversal of a complex polynomial `P`: the analogue of `polyRev` over `ℂ`. -/
private noncomputable def graphSmithRepeat_revC (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ (n - j)

private lemma graphSmithRepeat_revC_eval {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    (graphSmithRepeat_revC n P).eval z = z ^ n * P.eval z⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' (n := n + 1) (Nat.lt_succ_of_le hP)]
  dsimp only [graphSmithRepeat_revC]
  -- Rewrite polynomial evaluation via `evalRingHom` to distribute over `Finset.sum`
  change Polynomial.evalRingHom z _ = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : z ^ (n - j) = z ^ n * (z⁻¹) ^ j := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero j hz), ← pow_add,
      Nat.sub_add_cancel hj']
  rw [hpow]; ring

private lemma graphSmithRepeat_revC_mul {n₁ n₂ : ℕ} {P Q : ℂ[X]}
    (hP : P.natDegree ≤ n₁) (hQ : Q.natDegree ≤ n₂) :
    graphSmithRepeat_revC (n₁ + n₂) (P * Q) =
      graphSmithRepeat_revC n₁ P * graphSmithRepeat_revC n₂ Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro z hz
  have hz0 : z ≠ 0 := hz.right
  have hPQ : (P * Q).natDegree ≤ n₁ + n₂ := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ)
  -- Unfold set membership in `{z | eval z LHS = eval z RHS}`
  change (graphSmithRepeat_revC (n₁ + n₂) (P * Q)).eval z =
    (graphSmithRepeat_revC n₁ P * graphSmithRepeat_revC n₂ Q).eval z
  rw [Polynomial.eval_mul, graphSmithRepeat_revC_eval hPQ hz0, graphSmithRepeat_revC_eval hP hz0,
    graphSmithRepeat_revC_eval hQ hz0, Polynomial.eval_mul, pow_add]
  ring

private lemma graphSmithRepeat_revC_pow {a : ℂ} (ha : a ≠ 0) (m : ℕ) :
    graphSmithRepeat_revC m ((Polynomial.X - Polynomial.C a) ^ m) =
      Polynomial.C ((-a) ^ m) * (Polynomial.X - Polynomial.C a⁻¹) ^ m := by
  have hlin : graphSmithRepeat_revC 1 (Polynomial.X - Polynomial.C a) =
      Polynomial.C (-a) * (Polynomial.X - Polynomial.C a⁻¹) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
    intro z hz
    have hz0 : z ≠ 0 := hz.right
    -- Unfold set membership in `{z | eval z LHS = eval z RHS}`
    change (graphSmithRepeat_revC 1 (Polynomial.X - Polynomial.C a)).eval z =
      (Polynomial.C (-a) * (Polynomial.X - Polynomial.C a⁻¹)).eval z
    rw [graphSmithRepeat_revC_eval ((Polynomial.natDegree_sub_le _ _).trans (by simp)) hz0]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_one]
    field_simp; ring
  induction m with
  | zero => simp [graphSmithRepeat_revC]
  | succ m ih =>
    rw [pow_succ, graphSmithRepeat_revC_mul (by
        calc ((Polynomial.X - Polynomial.C a) ^ m).natDegree
            ≤ m * (Polynomial.X - Polynomial.C a).natDegree := Polynomial.natDegree_pow_le
          _ ≤ m * 1 := by gcongr; exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
          _ = m := mul_one m)
      ((Polynomial.natDegree_sub_le _ _).trans (by simp)),
      ih, hlin, pow_succ, map_mul, pow_succ]
    ring

private lemma graphSmithRepeat_revC_invol {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n) :
    graphSmithRepeat_revC n (graphSmithRepeat_revC n P) = P := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro z hz
  have hz0 : z ≠ 0 := hz.right
  have hdeg_rev : (graphSmithRepeat_revC n P).natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact Polynomial.natDegree_mul_le.trans (by simp)
  -- Unfold set membership in `{z | eval z LHS = eval z RHS}`
  change (graphSmithRepeat_revC n (graphSmithRepeat_revC n P)).eval z = P.eval z
  rw [graphSmithRepeat_revC_eval hdeg_rev hz0, graphSmithRepeat_revC_eval hP (inv_ne_zero hz0),
    inv_inv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]

/-- On the unit circle `‖ρ‖ = 1`, `A_ℂ` and `(polyRev D A)_ℂ` have the same root multiplicity
at `ρ`. -/
private lemma graphSmithRepeat_rootMultiplicity_polyRev_eq {D : ℕ} {A : ℤ[X]}
    (hAne : A ≠ 0) (hdeg : A.natDegree ≤ D) {ρ : ℂ} (hρ : ‖ρ‖ = 1) :
    ((A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).rootMultiplicity ρ =
      (((polyRev D A).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).rootMultiplicity ρ := by
  set Aℚ : ℚ[X] := A.map (Int.castRingHom ℚ)
  set Arevℚ : ℚ[X] := (polyRev D A).map (Int.castRingHom ℚ)
  have hAℚ_ne : Aℚ ≠ 0 := fun h =>
    hAne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [Aℚ] using h))
  have hρ_ne : ρ ≠ 0 := by intro h; rw [h, norm_zero] at hρ; norm_num at hρ
  have hconj : (starRingEnd ℂ) ρ = ρ⁻¹ := by
    have hmul : ρ * (starRingEnd ℂ) ρ = 1 := by rw [Complex.mul_conj', hρ]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hAℂ_ne : Aℚ.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hAℚ_ne
  have hArevℂ_ne : Arevℚ.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h0
    have hrev_ne : polyRev D A ≠ 0 := by
      intro hr0
      have hev : ∀ t : ℚ, t ≠ 0 → Polynomial.aeval t⁻¹ A = 0 := fun t ht => by
        have := aeval_polyRev (K := ℚ) hdeg ht
        rw [hr0, map_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ ht)
      exact hAne (intPoly_eq_of_aeval_rat_eq fun t ht => by
        simpa [map_zero] using hev t⁻¹ (inv_ne_zero ht))
    have hrevℚ_ne : Arevℚ ≠ 0 := fun h =>
      hrev_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        (by simpa [Arevℚ] using h))
    exact Polynomial.map_ne_zero hrevℚ_ne h0
  have hArev_eq : Arevℚ.map (algebraMap ℚ ℂ) =
      graphSmithRepeat_revC D (Aℚ.map (algebraMap ℚ ℂ)) := by
    dsimp only [Arevℚ, Aℚ, graphSmithRepeat_revC]
    rw [polyRev_def, Polynomial.map_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_map]
  have hdegAℂ : (Aℚ.map (algebraMap ℚ ℂ)).natDegree ≤ D :=
    (Polynomial.natDegree_map_le).trans ((Polynomial.natDegree_map_le).trans hdeg)
  have hiff : ∀ k : ℕ, (Polynomial.X - Polynomial.C ρ) ^ k ∣ Aℚ.map (algebraMap ℚ ℂ) ↔
      (Polynomial.X - Polynomial.C ρ) ^ k ∣ Arevℚ.map (algebraMap ℚ ℂ) := by
    intro k
    have hconj_iff : (Polynomial.X - Polynomial.C ρ) ^ k ∣ Aℚ.map (algebraMap ℚ ℂ) ↔
        (Polynomial.X - Polynomial.C ρ⁻¹) ^ k ∣ Aℚ.map (algebraMap ℚ ℂ) := by
      have hfix : (Aℚ.map (algebraMap ℚ ℂ)).map (starRingEnd ℂ) = Aℚ.map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]; congr 1; ext x; simp
      constructor <;> intro hd
      · have hd' := Polynomial.map_dvd (starRingEnd ℂ) hd
        rwa [hfix, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          hconj] at hd'
      · have hd' := Polynomial.map_dvd (starRingEnd ℂ) hd
        rw [hfix, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_inv₀, hconj, inv_inv] at hd'
        exact hd'
    rw [hconj_iff]
    constructor
    · rintro ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hAℂ_ne hQ
      have hdeg_pow : ((Polynomial.X - Polynomial.C ρ⁻¹) ^ k).natDegree = k := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hkQ : k + Q.natDegree ≤ D := by
        have := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C _).pow k).ne_zero hQne,
          hdeg_pow] at this
        omega
      rw [hArev_eq, hQ, ← (by omega : k + (D - k) = D),
        graphSmithRepeat_revC_mul (le_of_eq hdeg_pow) (by omega),
        graphSmithRepeat_revC_pow (inv_ne_zero hρ_ne) k, inv_inv]
      exact ⟨Polynomial.C ((-ρ⁻¹) ^ k) * graphSmithRepeat_revC (D - k) Q, by ring⟩
    · rintro ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hArevℂ_ne hQ
      have hdeg_pow : ((Polynomial.X - Polynomial.C ρ) ^ k).natDegree = k := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hdegArevℂ : (Arevℚ.map (algebraMap ℚ ℂ)).natDegree ≤ D :=
        (Polynomial.natDegree_map_le).trans ((Polynomial.natDegree_map_le).trans
          (natDegree_polyRev_le D A))
      have hkQ : k + Q.natDegree ≤ D := by
        have := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C _).pow k).ne_zero hQne,
          hdeg_pow] at this
        omega
      have hA_eq := (graphSmithRepeat_revC_invol hdegAℂ).symm
      rw [← hArev_eq] at hA_eq
      rw [hA_eq, hQ, ← (by omega : k + (D - k) = D),
        graphSmithRepeat_revC_mul (le_of_eq hdeg_pow) (by omega),
        graphSmithRepeat_revC_pow hρ_ne k]
      exact ⟨Polynomial.C ((-ρ) ^ k) * graphSmithRepeat_revC (D - k) Q, by ring⟩
  exact le_antisymm
    ((Polynomial.le_rootMultiplicity_iff hArevℂ_ne).mpr ((hiff _).mp
      (Polynomial.pow_rootMultiplicity_dvd _ _)))
    ((Polynomial.le_rootMultiplicity_iff hAℂ_ne).mpr ((hiff _).mpr
      (Polynomial.pow_rootMultiplicity_dvd _ _)))

/-- For `Cℂ, Dℂ : ℂ[X]` and `‖ρ‖ = 1`, if `(2m + 2) * ‖Cℂ.eval ρ‖ > ‖Cℂ'.eval ρ‖ + ‖Dℂ'.eval ρ‖`,
then `gm = X^(2m+2) * Cℂ - Dℂ` is nonzero and has `rootMultiplicity ρ gm ≤ 1`. -/
private lemma graphSmithRepeat_gm_rootMultiplicity_le_one {Cℂ Dℂ : ℂ[X]} {m : ℕ} {ρ : ℂ}
    (hρ : ‖ρ‖ = 1)
    (hdom : ‖Cℂ.derivative.eval ρ‖ + ‖Dℂ.derivative.eval ρ‖ <
      ((2 * m + 2 : ℕ) : ℝ) * ‖Cℂ.eval ρ‖) :
    let gm : ℂ[X] := Polynomial.X ^ (2 * m + 2) * Cℂ - Dℂ
    gm ≠ 0 ∧ gm.rootMultiplicity ρ ≤ 1 := by
  intro gm
  have hderiv_ne : gm.derivative.eval ρ ≠ 0 := by
    have hderiv_eq : gm.derivative.eval ρ =
        ((2 * m + 2 : ℕ) : ℂ) * ρ ^ (2 * m + 1) * Cℂ.eval ρ +
          ρ ^ (2 * m + 2) * Cℂ.derivative.eval ρ - Dℂ.derivative.eval ρ := by
      simp [gm, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]
    intro h0
    have hlead_eq : ((2 * m + 2 : ℕ) : ℂ) * ρ ^ (2 * m + 1) * Cℂ.eval ρ =
        Dℂ.derivative.eval ρ - ρ ^ (2 * m + 2) * Cℂ.derivative.eval ρ := by
      rw [hderiv_eq] at h0; linear_combination h0
    have hnorm_lhs : ‖((2 * m + 2 : ℕ) : ℂ) * ρ ^ (2 * m + 1) * Cℂ.eval ρ‖ =
        ((2 * m + 2 : ℕ) : ℝ) * ‖Cℂ.eval ρ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hρ, one_pow, mul_one]
    have hnorm_rhs : ‖Dℂ.derivative.eval ρ - ρ ^ (2 * m + 2) * Cℂ.derivative.eval ρ‖ ≤
        ‖Cℂ.derivative.eval ρ‖ + ‖Dℂ.derivative.eval ρ‖ := by
      calc ‖Dℂ.derivative.eval ρ - ρ ^ (2 * m + 2) * Cℂ.derivative.eval ρ‖
          ≤ ‖Dℂ.derivative.eval ρ‖ + ‖ρ ^ (2 * m + 2) * Cℂ.derivative.eval ρ‖ := norm_sub_le _ _
        _ = ‖Dℂ.derivative.eval ρ‖ + ‖Cℂ.derivative.eval ρ‖ := by simp [hρ]
        _ = ‖Cℂ.derivative.eval ρ‖ + ‖Dℂ.derivative.eval ρ‖ := add_comm _ _
    rw [hlead_eq] at hnorm_lhs; linarith
  have hgm_ne : gm ≠ 0 := fun h => by
    rw [h, Polynomial.derivative_zero, Polynomial.eval_zero] at hderiv_ne; exact hderiv_ne rfl
  refine ⟨hgm_ne, ?_⟩
  by_contra hgt1
  have hge2 : 2 ≤ gm.rootMultiplicity ρ := by omega
  obtain ⟨Q, hQ⟩ := (Polynomial.le_rootMultiplicity_iff hgm_ne).mp hge2
  have hderivQ : gm.derivative =
      (Polynomial.X - Polynomial.C ρ) *
        (2 * Q + (Polynomial.X - Polynomial.C ρ) * Q.derivative) := by
    rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]; ring
  exact hderiv_ne (by rw [hderivQ]; simp)

/-- **Lemma 10.1.3.** Let `A : ℤ[X]` be nonzero of degree at most `D`, and let `B` be the
greatest common divisor of `A` and `polyRev D A` in `ℚ[X]`. Then there is `N_rep` such that for
all `m ≥ N_rep` and every `ρ : ℂ` with `‖ρ‖ = 1`, the multiplicity of `ρ` as a root of
`G_m = X ^ (2 * m + 2) * A - polyRev D A` is at most its multiplicity as a root of `B`, plus one.

For `A = graphPolyA Γ v` and `D = 2 * |V|` we have `G_m = (X ^ 2 - 1) * F_m` by
`extendRecipPoly_formula`, so every repeated root of `F_m` on the unit circle is a root of `B`,
as in the paper. The paper's "effectively computable" threshold is not made explicit here.

The statement also carries, after `‖ρ‖ = 1`, the hypothesis
`(X ^ 2 - 1) * (G_m / (X ^ 2 - 1)) = G_m` over `ℂ` (that is, `X ^ 2 - 1` divides `G_m`). This
hypothesis is not used in the proof. -/
theorem exists_unitCircle_rootMultiplicity_le {D : ℕ} {A : ℤ[X]} (hAne : A ≠ 0)
    (hdeg : A.natDegree ≤ D) :
    let Aℚ : ℚ[X] := A.map (Int.castRingHom ℚ)
    let Arevℚ : ℚ[X] := (polyRev D A).map (Int.castRingHom ℚ)
    let B : ℚ[X] := EuclideanDomain.gcd Aℚ Arevℚ
    ∃ N_rep : ℕ, ∀ m ≥ N_rep, ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((Polynomial.X ^ 2 - 1 : ℂ[X]) *
        ((Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ) /
          (Polynomial.X ^ 2 - 1 : ℂ[X])) =
        (Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ)) →
      ((Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤
        (B.map (algebraMap ℚ ℂ)).rootMultiplicity ρ + 1 := by
  intro Aℚ Arevℚ B
  have hAℚ_ne : Aℚ ≠ 0 := fun h =>
    hAne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [Aℚ] using h))
  obtain ⟨Cℚ, hAC⟩ := EuclideanDomain.gcd_dvd_left Aℚ Arevℚ
  obtain ⟨Dℚ, hAD⟩ := EuclideanDomain.gcd_dvd_right Aℚ Arevℚ
  -- Fold `EuclideanDomain.gcd Aℚ Arevℚ` into the local binding `B`
  change Aℚ = B * Cℚ at hAC
  -- Fold `EuclideanDomain.gcd Aℚ Arevℚ` into the local binding `B`
  change Arevℚ = B * Dℚ at hAD
  have hBne : B ≠ 0 := by intro hB0; rw [hB0, zero_mul] at hAC; exact hAℚ_ne hAC
  have hCne : Cℚ ≠ 0 := by intro hC0; rw [hC0, mul_zero] at hAC; exact hAℚ_ne hAC
  have hcop : IsCoprime Cℚ Dℚ := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h => hCne h.left) fun p hpu _ hpc hpd => ?_
    have hBp_dvd_A : B * p ∣ Aℚ := by obtain ⟨q, hq⟩ := hpc; exact ⟨q, by rw [hAC, hq]; ring⟩
    have hBp_dvd_Arev : B * p ∣ Arevℚ := by obtain ⟨q, hq⟩ := hpd; exact ⟨q, by rw [hAD, hq]; ring⟩
    obtain ⟨q, hq⟩ := EuclideanDomain.dvd_gcd hBp_dvd_A hBp_dvd_Arev
    have h1 : p * q = 1 := mul_left_cancel₀ hBne (by rw [mul_one, ← mul_assoc]; exact hq.symm)
    exact hpu (isUnit_iff_exists_inv.mpr ⟨q, h1⟩)
  let Cℂ : ℂ[X] := Cℚ.map (algebraMap ℚ ℂ)
  let Dℂ : ℂ[X] := Dℚ.map (algebraMap ℚ ℂ)
  let Bℂ : ℂ[X] := B.map (algebraMap ℚ ℂ)
  have hBℂne : Bℂ ≠ 0 := Polynomial.map_ne_zero hBne
  have hCℂne : Cℂ ≠ 0 := Polynomial.map_ne_zero hCne
  have hC_no_unit : ∀ ρ : ℂ, ‖ρ‖ = 1 → Cℂ.eval ρ ≠ 0 := by
    intro ρ hρ hC0
    have hA_eq : Aℚ.map (algebraMap ℚ ℂ) = Bℂ * Cℂ := by rw [hAC, Polynomial.map_mul]
    have hArev_eq : Arevℚ.map (algebraMap ℚ ℂ) = Bℂ * Dℂ := by rw [hAD, Polynomial.map_mul]
    have hm1 : (Aℚ.map (algebraMap ℚ ℂ)).rootMultiplicity ρ =
        (Arevℚ.map (algebraMap ℚ ℂ)).rootMultiplicity ρ :=
      graphSmithRepeat_rootMultiplicity_polyRev_eq hAne hdeg hρ
    have hDℂne : Dℂ ≠ 0 := by
      intro hD0
      have h0 : Arevℚ.map (algebraMap ℚ ℂ) = 0 := by rw [hArev_eq, hD0, mul_zero]
      rw [h0, Polynomial.rootMultiplicity_zero] at hm1
      have hpos : 0 < (Aℚ.map (algebraMap ℚ ℂ)).rootMultiplicity ρ := by
        rw [hA_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hBℂne hCℂne)]
        have : 0 < Cℂ.rootMultiplicity ρ := (Polynomial.rootMultiplicity_pos hCℂne).mpr hC0
        omega
      omega
    rw [hA_eq, hArev_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hBℂne hCℂne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hBℂne hDℂne)] at hm1
    have hCpos : 0 < Cℂ.rootMultiplicity ρ := (Polynomial.rootMultiplicity_pos hCℂne).mpr hC0
    have hD0 : Dℂ.eval ρ = 0 := (Polynomial.rootMultiplicity_pos hDℂne).mp (by omega)
    obtain ⟨u, v, huv⟩ := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    have hev := congrArg (Polynomial.eval ρ) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.coe_mapRingHom] at hev
    -- Fold mapped polynomials into local bindings `Cℂ` and `Dℂ`
    change u.eval ρ * Cℂ.eval ρ + v.eval ρ * Dℂ.eval ρ = 1 at hev
    rw [hC0, hD0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hsne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z₀, hz₀, hz₀_min⟩ := hcomp.exists_isMinOn hsne (Cℂ.continuous.norm).continuousOn
  have hcmin_pos : 0 < ‖Cℂ.eval z₀‖ :=
    norm_pos_iff.mpr (hC_no_unit z₀ (by simpa [Metric.mem_sphere] using hz₀))
  obtain ⟨z₁, _, hz₁_max⟩ := hcomp.exists_isMaxOn hsne
    ((Cℂ.derivative.continuous.norm).add (Dℂ.derivative.continuous.norm)).continuousOn
  set cmin := ‖Cℂ.eval z₀‖
  set Mmax := ‖Cℂ.derivative.eval z₁‖ + ‖Dℂ.derivative.eval z₁‖
  obtain ⟨N_rep, hN_rep⟩ := exists_nat_gt (Mmax / cmin)
  refine ⟨N_rep, fun m hm ρ hρ _ => ?_⟩
  let gm : ℂ[X] := Polynomial.X ^ (2 * m + 2) * Cℂ - Dℂ
  have hfact : (Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ) =
      Bℂ * gm := by
    have hcomp_hom : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := by ext; simp
    rw [hcomp_hom, ← Polynomial.map_map, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X]
    -- Fold `A.map (Int.castRingHom ℚ)` and `(polyRev D A).map _` into `Aℚ` and `Arevℚ`
    change (Polynomial.X ^ (2 * m + 2) * Aℚ - Arevℚ).map (algebraMap ℚ ℂ) = Bℂ * gm
    rw [hAC, hAD, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X]
    dsimp only [gm, Bℂ, Cℂ, Dℂ]; ring
  have hρ_mem : ρ ∈ Metric.sphere (0 : ℂ) 1 := by simpa [Metric.mem_sphere] using hρ
  have hdom : ‖Cℂ.derivative.eval ρ‖ + ‖Dℂ.derivative.eval ρ‖ <
      ((2 * m + 2 : ℕ) : ℝ) * ‖Cℂ.eval ρ‖ := by
    have hcmin_le : cmin ≤ ‖Cℂ.eval ρ‖ := hz₀_min hρ_mem
    have hMmax_ge : ‖Cℂ.derivative.eval ρ‖ + ‖Dℂ.derivative.eval ρ‖ ≤ Mmax := hz₁_max hρ_mem
    have hcast_m : (N_rep : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N_rep ≤ 2 * m + 2)
    have : Mmax < (N_rep : ℝ) * cmin := (div_lt_iff₀ hcmin_pos).mp hN_rep
    nlinarith
  obtain ⟨hgm_ne, hgm_le⟩ := graphSmithRepeat_gm_rootMultiplicity_le_one (Cℂ := Cℂ) (Dℂ := Dℂ)
    (m := m) hρ hdom
  rw [hfact, Polynomial.rootMultiplicity_mul (mul_ne_zero hBℂne hgm_ne)]
  dsimp only [Bℂ] at *
  omega

end Papers.arxiv_1004_0665
