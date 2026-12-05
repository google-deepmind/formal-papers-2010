module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Forger, Mário Otávio Salles,
   "Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory", arXiv:1010.0337
   (v1), https://arxiv.org/abs/1010.0337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1010_0337.Defs
public import Papers.arxiv_1010_0337.MultisymplecticForms
public import Papers.arxiv_1010_0337.MultisymplecticComponents
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Reverse Classification of Multisymplectic Hamiltonian Vector Fields

This module proves the reverse direction of Theorem 1 of Forger and Salles
(`arXiv:1010.0337v1`): the repaired component equations (`IsMultihamiltonianComponentsWithOn` /
`IsMultihamiltonianComponentsOn`) imply `i_X ω = df` for `f = canonicalMultihamiltonianForm X f₀`
and hence global (and local) multihamiltonianness.

## Main declarations

- `interiorProduct_eq_extDeriv_canonicalMultihamiltonianForm`: verification that `i_X ω = df`
  under `IsMultihamiltonianComponentsWithOn` (for all `m, N`).
- `IsMultihamiltonianComponentsOn.isGloballyMultihamiltonianOn`: component equations on an open
  set `U` imply global (hence local) multihamiltonianness on `U`.

## Source correspondence

- Section 2 (`main.tex`, lines 280–364): reverse direction of
  Theorem 1, Equations (10), (13), and (14).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap

/-! ### Private Algebraic and Exterior Derivative Helpers -/

private lemma reindexFin_rfl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℕ} (h : a = a) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h α = α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (α β : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (α + β) = reindexFin h α + reindexFin h β := by ext v; simp [reindexFin_apply]

private lemma reindexFin_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (α β : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (α - β) = reindexFin h α - reindexFin h β := by ext v; simp [reindexFin_apply]

private lemma reindexFin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (c : ℝ) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (c • α) = c • reindexFin h α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) {ι : Type*} (s : Finset ι)
    (f : ι → E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (∑ i ∈ s, f i) = ∑ i ∈ s, reindexFin h (f i) := by ext v; simp [reindexFin_apply]

private lemma wedge_sum_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E [⋀^Fin k]→L[ℝ] ℝ)
    (β : E [⋀^Fin l]→L[ℝ] ℝ) : wedge (∑ i ∈ s, f i) β = ∑ i ∈ s, wedge (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ext u; simp [wedge_def]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha, wedge_add_left, ih]

private lemma wedge_reindex_right_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k a b : ℕ} (h : a = b) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin a]→L[ℝ] ℝ) (w : Fin (k + b) → E) :
    wedge φ (reindexFin h ψ) w = wedge φ ψ (w ∘ Fin.cast (congrArg (k + ·) h)) := by
  subst h; rw [reindexFin_rfl]; rfl

private lemma reindex_wedge_reindex_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k a b c : ℕ} (h1 : a = b) (h2 : k + b = c) (h3 : k + a = c)
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h2 (wedge φ (reindexFin h1 ψ)) = reindexFin h3 (wedge φ ψ) := by
  ext w; rw [reindexFin_apply, reindexFin_apply, wedge_reindex_right_apply]; congr 1

private lemma wedge_one_wedge_one_anticomm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (α β : E [⋀^Fin 1]→L[ℝ] ℝ) (γ : E [⋀^Fin m]→L[ℝ] ℝ) :
    reindexFin (Nat.add_comm 1 (m + 1))
        (wedge α (reindexFin (Nat.add_comm 1 m) (wedge β γ))) =
      -reindexFin (show 1 + (1 + m) = m + 2 by omega) (wedge β (wedge α γ)) := by
  have hab : wedge α β = -wedge β α := by
    ext u; rw [ContinuousAlternatingMap.neg_apply, wedge_comm α β u]; simp
  ext w
  let u : Fin (1 + 1 + m) → E := w ∘ finCongr (show 1 + 1 + m = m + 2 by omega)
  have hu1 : (w ∘ finCongr (Nat.add_comm 1 (m + 1))) ∘
      Fin.cast (congrArg (1 + ·) (Nat.add_comm 1 m)) =
      u ∘ Fin.cast (Nat.add_assoc 1 1 m).symm := by ext i; simp [u]
  have hu2 : u ∘ Fin.cast (Nat.add_assoc 1 1 m).symm =
      w ∘ finCongr (show 1 + (1 + m) = m + 2 by omega) := by ext i; simp [u]
  rw [reindexFin_apply, wedge_reindex_right_apply, hu1, ← wedge_assoc α β γ u, hab,
    ← neg_one_smul ℝ (wedge β α), wedge_smul_left, ContinuousAlternatingMap.smul_apply,
    neg_one_smul, wedge_assoc β α γ u, hu2,
    ← reindexFin_apply (show 1 + (1 + m) = m + 2 by omega), ← ContinuousAlternatingMap.neg_apply]

private lemma wedge_one_self_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (α : E [⋀^Fin 1]→L[ℝ] ℝ) (γ : E [⋀^Fin m]→L[ℝ] ℝ) :
    wedge α (wedge α γ) = 0 := by
  have haa : wedge α α = 0 := by
    ext u
    have hu : u = ![u 0, u 1] := by funext j; fin_cases j <;> rfl
    rw [hu, ContinuousAlternatingMap.wedge_apply_one_one]
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    ring
  ext u
  let v : Fin ((1 + 1) + m) → E := u ∘ Fin.cast (Nat.add_assoc 1 1 m)
  have hu : u = v ∘ Fin.cast (Nat.add_assoc 1 1 m).symm := by ext i; simp [v]
  rw [hu, ← wedge_assoc α α γ v, haa]
  simp [wedge_def]

private lemma extDeriv_fun_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {l : ℕ} {g : E → ℝ} {z : E} (hg : DifferentiableAt ℝ g z)
    (α : E [⋀^Fin l]→L[ℝ] ℝ) :
    extDeriv (fun y ↦ g y • α) z =
      reindexFin (Nat.add_comm 1 l)
        (wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ g z)) α) := by
  have hleib := TauCeti.extDeriv_function_smul (c := g) (ω := fun _ ↦ α)
    hg (differentiableAt_const α) (x := z)
  have hconst : extDeriv (fun _ : E ↦ α) z = 0 := by
    rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  rw [hconst, smul_zero, zero_add] at hleib
  ext w; change extDeriv (g • fun _ ↦ α) z w = _
  rw [hleib, alternatizeUncurryFin_smulRight_apply, reindexFin_apply, wedge_def,
    pairedWedge_apply, pairedWedge_apply]; simp

private lemma extDeriv_fun_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → E → E [⋀^Fin n]→L[ℝ] F) (z : E) (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    extDeriv (fun y ↦ ∑ i ∈ s, g i y) z = ∑ i ∈ s, extDeriv (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : (fun y ↦ g a y + ∑ i ∈ s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := rfl
    rw [hsum, extDeriv_add (hg a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma ofSubsingleton_fderiv_eq {n N : ℕ} (L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ) :
    ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) L =
      (∑ μ : Fin n, L (basisX μ) • dxForm μ) +
      (∑ i : Fin N, L (basisQ i) • dqForm i) +
      (∑ i : Fin N, ∑ μ : Fin n, L (basisP i μ) • dpForm i μ) +
      L (basisE n N) • deForm n N := by
  ext v
  have hof : ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) L v = L (v 0) := by
    change ((ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) L).toAlternatingMap) v = _
    rw [ofSubsingleton_toAlternatingMap]; rfl
  rw [hof, fderiv_ext_eq_sum L (v 0)]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, dxForm_apply, dqForm_apply, dpForm_apply,
    deForm_apply, extX_apply, extQ_apply, extP_apply, extE_apply]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact mul_comm _ _

private lemma reindexFin_wedge_ofSubsingleton_dnxSub {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 1 + 1) N →L[ℝ] ℝ) (μ : Fin (k + 1 + 1)) :
    reindexFin (Nat.add_comm 1 (k + 1))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 1 + 1) N) ℝ (0 : Fin 1) L)
          (dnxSubForm (m := k + 1) (N := N) μ)) =
      L (basisX μ) • dnxForm (k + 1 + 1) N +
      (∑ i : Fin N, L (basisQ i) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) +
      (∑ i : Fin N, ∑ κ : Fin (k + 1 + 1), L (basisP i κ) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i κ) (dnxSubForm μ))) +
      L (basisE (k + 1 + 1) N) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (deForm (k + 1 + 1) N) (dnxSubForm μ)) := by
  let ψ : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    dnxSubForm (m := k + 1) (N := N) μ
  let sx : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    ∑ lam : Fin (k + 1 + 1), L (basisX lam) • dxForm lam
  let sq : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    ∑ i : Fin N, L (basisQ i) • dqForm i
  let sp : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    ∑ i : Fin N, ∑ κ : Fin (k + 1 + 1), L (basisP i κ) • dpForm i κ
  let se : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    L (basisE (k + 1 + 1) N) • deForm (k + 1 + 1) N
  rw [ofSubsingleton_fderiv_eq L]
  change reindexFin (Nat.add_comm 1 (k + 1)) (wedge (sx + sq + sp + se) ψ) = _
  rw [wedge_add_left (sx + sq + sp) se ψ, wedge_add_left (sx + sq) sp ψ, wedge_add_left sx sq ψ,
    reindexFin_add, reindexFin_add, reindexFin_add]
  congr 1
  · congr 1
    · congr 1
      · dsimp only [sx, ψ]
        rw [wedge_sum_left, reindexFin_sum]
        rw [Finset.sum_eq_single μ
          (fun lam _ hlam ↦ by
            rw [wedge_smul_left, reindexFin_smul, reindexFin_wedge_dx_dnxSubForm]
            simp [hlam])
          (fun hμ ↦ absurd (Finset.mem_univ μ) hμ),
          wedge_smul_left, reindexFin_smul, reindexFin_wedge_dx_dnxSubForm]
        simp
      · dsimp only [sq, ψ]
        rw [wedge_sum_left, reindexFin_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [wedge_smul_left, reindexFin_smul]
    · dsimp only [sp, ψ]
      rw [wedge_sum_left, reindexFin_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [wedge_sum_left, reindexFin_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ by rw [wedge_smul_left, reindexFin_smul]
  · dsimp only [se, ψ]
    rw [wedge_smul_left, reindexFin_smul]

private lemma extDeriv_smul_dnxSub {k N : ℕ}
    {g : ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N} (hg : DifferentiableAt ℝ g z)
    (μ : Fin (k + 1 + 1)) :
    extDeriv (fun y ↦ g y • dnxSubForm (m := k + 1) (N := N) μ) z =
      (fderiv ℝ g z (basisX μ)) • dnxForm (k + 1 + 1) N +
      (∑ i : Fin N, (fderiv ℝ g z (basisQ i)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) +
      (∑ i : Fin N, ∑ κ : Fin (k + 1 + 1), (fderiv ℝ g z (basisP i κ)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i κ) (dnxSubForm μ))) +
      (fderiv ℝ g z (basisE (k + 1 + 1) N)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (deForm (k + 1 + 1) N) (dnxSubForm μ)) := by
  rw [extDeriv_fun_smul_const hg, reindexFin_wedge_ofSubsingleton_dnxSub]

private lemma reindexFin_wedge_ofSubsingleton_dq_dnxSubSub {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 1 + 1) N →L[ℝ] ℝ)
    (i : Fin N) (μ ν : Fin (k + 1 + 1)) (c : ℝ)
    (hQ : ∀ j : Fin N, j ≠ i → L (basisQ j) = 0)
    (hP : ∀ (j : Fin N) (κ : Fin (k + 1 + 1)),
      L (basisP j κ) = if j = i ∧ κ = μ then c else 0)
    (hE : L (basisE (k + 1 + 1) N) = 0) :
    reindexFin (Nat.add_comm 1 (k + 1))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 1 + 1) N) ℝ (0 : Fin 1) L)
          (reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)))) =
      -(∑ lam : Fin (k + 1 + 1), L (basisX lam) •
          reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
            ((if lam = ν then dnxSubForm μ else 0) -
              (if lam = μ then dnxSubForm ν else 0)))) -
        c • reindexFin (show 1 + (1 + k) = k + 2 by omega)
          (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν))) := by
  let ψ : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))
  let sx : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    ∑ lam : Fin (k + 1 + 1), L (basisX lam) • dxForm lam
  let sq : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    ∑ j : Fin N, L (basisQ j) • dqForm j
  let sp : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    ∑ j : Fin N, ∑ κ : Fin (k + 1 + 1), L (basisP j κ) • dpForm j κ
  let se : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin 1]→L[ℝ] ℝ :=
    L (basisE (k + 1 + 1) N) • deForm (k + 1 + 1) N
  rw [ofSubsingleton_fderiv_eq L]
  change reindexFin (Nat.add_comm 1 (k + 1)) (wedge (sx + sq + sp + se) ψ) = _
  rw [wedge_add_left (sx + sq + sp) se ψ, wedge_add_left (sx + sq) sp ψ, wedge_add_left sx sq ψ,
    reindexFin_add, reindexFin_add, reindexFin_add]
  have hterm_x : reindexFin (Nat.add_comm 1 (k + 1)) (wedge sx ψ) =
      -(∑ lam : Fin (k + 1 + 1), L (basisX lam) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
          ((if lam = ν then dnxSubForm μ else 0) -
            (if lam = μ then dnxSubForm ν else 0)))) := by
    dsimp only [sx, ψ]
    rw [wedge_sum_left, reindexFin_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [wedge_smul_left, reindexFin_smul, wedge_one_wedge_one_anticomm, smul_neg,
      ← reindex_wedge_reindex_right (Nat.add_comm 1 k) (Nat.add_comm 1 (k + 1))
        (show 1 + (1 + k) = k + 2 by omega),
      reindexFin_wedge_dx_dnxSubSubForm]
  have hterm_q : reindexFin (Nat.add_comm 1 (k + 1)) (wedge sq ψ) = 0 := by
    dsimp only [sq, ψ]
    rw [wedge_sum_left, reindexFin_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [wedge_smul_left, reindexFin_smul]
    by_cases hij : j = i
    · subst hij
      rw [wedge_one_wedge_one_anticomm,
        ← reindex_wedge_reindex_right rfl (show 1 + (1 + k) = k + 2 by omega)
          (show 1 + (1 + k) = k + 2 by omega)]
      have hzero : wedge (dqForm (n := k + 1 + 1) j)
          (wedge (dqForm (n := k + 1 + 1) j) (dnxSubSubForm (m := k) μ ν)) = 0 :=
        wedge_one_self_left _ _
      rw [reindexFin_rfl, hzero]
      ext w; simp [reindexFin_apply]
    · rw [hQ j hij, zero_smul]
  have hterm_p : reindexFin (Nat.add_comm 1 (k + 1)) (wedge sp ψ) =
      -(c • reindexFin (show 1 + (1 + k) = k + 2 by omega)
        (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν)))) := by
    dsimp only [sp, ψ]
    rw [wedge_sum_left, reindexFin_sum]
    rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by
        rw [wedge_sum_left, reindexFin_sum]
        refine Finset.sum_eq_zero fun κ _ ↦ ?_
        rw [wedge_smul_left, reindexFin_smul, hP j κ]
        simp [hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [wedge_sum_left, reindexFin_sum]
    rw [Finset.sum_eq_single μ
      (fun κ _ hκ ↦ by
        rw [wedge_smul_left, reindexFin_smul, hP i κ]
        simp [hκ])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    rw [wedge_smul_left, reindexFin_smul, hP i μ]
    simp only [and_self, ↓reduceIte]
    rw [wedge_one_wedge_one_anticomm, smul_neg]
  have hterm_e : reindexFin (Nat.add_comm 1 (k + 1)) (wedge se ψ) = 0 := by
    dsimp only [se]
    rw [wedge_smul_left, reindexFin_smul, hE, zero_smul]
  rw [hterm_x, hterm_q, hterm_p, hterm_e, add_zero, add_zero, sub_eq_add_neg]

private lemma extDeriv_smul_dq_dnxSubSub {k N : ℕ}
    {g : ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N} (hg : DifferentiableAt ℝ g z)
    (i : Fin N) (μ ν : Fin (k + 1 + 1)) (c : ℝ)
    (hQ : ∀ j : Fin N, j ≠ i → fderiv ℝ g z (basisQ j) = 0)
    (hP : ∀ (j : Fin N) (κ : Fin (k + 1 + 1)),
      fderiv ℝ g z (basisP j κ) = if j = i ∧ κ = μ then c else 0)
    (hE : fderiv ℝ g z (basisE (k + 1 + 1) N) = 0) :
    extDeriv (fun y ↦ g y • reindexFin (Nat.add_comm 1 k)
        (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) z =
      -(∑ lam : Fin (k + 1 + 1), fderiv ℝ g z (basisX lam) •
          reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
            ((if lam = ν then dnxSubForm μ else 0) -
              (if lam = μ then dnxSubForm ν else 0)))) -
        c • reindexFin (show 1 + (1 + k) = k + 2 by omega)
          (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν))) := by
  rw [extDeriv_fun_smul_const hg,
    reindexFin_wedge_ofSubsingleton_dq_dnxSubSub _ i μ ν c hQ hP hE]

private lemma extDeriv_sum_p_mul_x_wedge_dq_dnxSubSub {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N}
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N} (hXz : DifferentiableAt ℝ X z)
    (hXXp : ∀ (μ : Fin (k + 1 + 1)) (r : Fin N) (κ : Fin (k + 1 + 1)),
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisP r κ) = 0)
    (hXXe : ∀ (μ : Fin (k + 1 + 1)),
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisE (k + 1 + 1) N) = 0)
    (hXq : 1 < N → ∀ (μ : Fin (k + 1 + 1)) (r : Fin N),
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ r) = 0)
    (i : Fin N) :
    extDeriv (fun y : ExtendedMultiphaseCoord (k + 1 + 1) N ↦
      ∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1),
        (extP y (i, μ) * extX (X y) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) z =
      ∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1),
        (-(∑ lam : Fin (k + 1 + 1),
          (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX lam)) •
            (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
              ((if lam = ν then dnxSubForm μ else 0) -
                (if lam = μ then dnxSubForm ν else 0))))) -
          extX (X z) ν •
            reindexFin (show 1 + (1 + k) = k + 2 by omega)
              (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν)))) := by
  have hdiff : ∀ μ ν : Fin (k + 1 + 1),
      DifferentiableAt ℝ (fun y : ExtendedMultiphaseCoord (k + 1 + 1) N ↦
        extP y (i, μ) * extX (X y) ν) z := fun μ ν ↦
    ((extP_coord_contDiff (k + 1 + 1) N i μ).contDiffAt.differentiableAt (by simp)).mul
      (extX_differentiableAt hXz ν)
  rw [extDeriv_fun_sum Finset.univ _ z fun μ _ ↦
    DifferentiableAt.fun_sum fun ν _ ↦ (hdiff μ ν).smul_const _]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [extDeriv_fun_sum Finset.univ _ z fun ν _ ↦ (hdiff μ ν).smul_const _]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hderiv : ∀ v, fderiv ℝ (fun y ↦ extP y (i, μ) * extX (X y) ν) z v =
      extP v (i, μ) * extX (X z) ν + extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z v :=
    fun v ↦ by
      rw [fderiv_fun_mul ((extP_coord_contDiff (k + 1 + 1) N i μ).contDiffAt.differentiableAt
          (by simp)) (extX_differentiableAt hXz ν),
        _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        extP_coord_fderiv]; ring
  have hQ : ∀ j : Fin N, j ≠ i →
      fderiv ℝ (fun y ↦ extP y (i, μ) * extX (X y) ν) z (basisQ j) = 0 := fun j hij ↦ by
    have hN1 : 1 < N := by
      have hi := i.isLt
      have hj := j.isLt
      have hne := Fin.val_ne_of_ne hij
      omega
    have hPq : extP (basisQ (n := k + 1 + 1) j) (i, μ) = 0 := by simp [basisQ_def]
    rw [hderiv, hPq, zero_mul, zero_add, hXq hN1 ν j, mul_zero]
  have hP : ∀ (j : Fin N) (κ : Fin (k + 1 + 1)),
      fderiv ℝ (fun y ↦ extP y (i, μ) * extX (X y) ν) z (basisP j κ) =
        if j = i ∧ κ = μ then extX (X z) ν else 0 := fun j κ ↦ by
    have hPp : extP (basisP (n := k + 1 + 1) j κ) (i, μ) =
        if j = i ∧ κ = μ then 1 else 0 := by
      simp [basisP_def, Pi.single_apply, Prod.mk.injEq, eq_comm]
    rw [hderiv, hXXp ν j κ, mul_zero, add_zero, hPp]
    split_ifs <;> simp
  have hE : fderiv ℝ (fun y ↦ extP y (i, μ) * extX (X y) ν) z (basisE (k + 1 + 1) N) = 0 := by
    have hPe : extP (basisE (k + 1 + 1) N) (i, μ) = 0 := by simp [basisE_def]
    rw [hderiv, hPe, zero_mul, zero_add, hXXe ν, mul_zero]
  rw [extDeriv_smul_dq_dnxSubSub (hdiff μ ν) i μ ν (extX (X z) ν) hQ hP hE]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hPx : extP (basisX (N := N) lam) (i, μ) = 0 := by simp [basisX_def]
  rw [hderiv, hPx, zero_mul, zero_add]

private lemma canonical_fScalar_diff {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N} (hXz : DifferentiableAt ℝ X z)
    (hf₀z : ∀ μ, DifferentiableAt ℝ (f₀ μ) z) (μ : Fin (m + 1)) :
    let _ := U
    DifferentiableAt ℝ (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
      (∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y) z :=
  ((DifferentiableAt.fun_sum fun i _ ↦
      ((extP_coord_contDiff (m + 1) N i μ).contDiffAt.differentiableAt (by simp)).mul
        (extQ_differentiableAt hXz i)).add
    (((extE_coord_contDiff (m + 1) N).contDiffAt.differentiableAt (by simp)).mul
      (extX_differentiableAt hXz μ))).add (hf₀z μ)

private lemma canonical_fScalar_fderiv {m N : ℕ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N} (hXz : DifferentiableAt ℝ X z)
    (hf₀z : ∀ μ, DifferentiableAt ℝ (f₀ μ) z)
    (μ : Fin (m + 1)) (v : ExtendedMultiphaseCoord (m + 1) N) :
    fderiv ℝ (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        (∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y) z v =
      (∑ i : Fin N, (extP v (i, μ) * extQ (X z) i +
        extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z v)) +
      (extE v * extX (X z) μ + extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z v) +
      fderiv ℝ (f₀ μ) z v := by
  have hterm_diff : ∀ i : Fin N, DifferentiableAt ℝ (fun y ↦ extP y (i, μ) * extQ (X y) i) z :=
    fun i ↦ ((extP_coord_contDiff (m + 1) N i μ).contDiffAt.differentiableAt (by simp)).mul
      (extQ_differentiableAt hXz i)
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin N, extP y (i, μ) * extQ (X y) i) z :=
    DifferentiableAt.fun_sum fun i _ ↦ hterm_diff i
  have hE_diff : DifferentiableAt ℝ (fun y ↦ extE y * extX (X y) μ) z :=
    ((extE_coord_contDiff (m + 1) N).contDiffAt.differentiableAt (by simp)).mul
      (extX_differentiableAt hXz μ)
  have hf_eq : (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        (∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y) =
      ((fun y ↦ ∑ i : Fin N, extP y (i, μ) * extQ (X y) i) +
        fun y ↦ extE y * extX (X y) μ) + f₀ μ := rfl
  rw [hf_eq, fderiv_add (hsum_diff.add hE_diff) (hf₀z μ), _root_.add_apply,
    fderiv_add hsum_diff hE_diff, _root_.add_apply,
    fderiv_fun_sum fun i _ ↦ hterm_diff i, _root_.sum_apply]
  have hterm : ∀ i : Fin N,
      fderiv ℝ (fun y ↦ extP y (i, μ) * extQ (X y) i) z v =
        extP v (i, μ) * extQ (X z) i + extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z v :=
    fun i ↦ by
      rw [fderiv_fun_mul ((extP_coord_contDiff (m + 1) N i μ).contDiffAt.differentiableAt
          (by simp)) (extQ_differentiableAt hXz i),
        _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        extP_coord_fderiv]; ring
  simp_rw [hterm]
  congr 1; congr 1
  rw [fderiv_fun_mul ((extE_coord_contDiff (m + 1) N).contDiffAt.differentiableAt (by simp))
      (extX_differentiableAt hXz μ),
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    extE_coord_fderiv]; ring

private lemma wedge_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    wedge α (0 : E [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  ext u; simp [wedge_def]

private lemma wedge_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) (β γ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge α (β - γ) = wedge α β - wedge α γ := by
  rw [sub_eq_add_neg, wedge_add_right, ← neg_one_smul ℝ γ, wedge_smul_right,
    neg_one_smul ℝ (wedge α γ), sub_eq_add_neg]

private lemma reverse_X_split {k N : ℕ}
    (X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N)
    (z : ExtendedMultiphaseCoord (k + 1 + 1) N) (i : Fin N) :
    (∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1),
      -(∑ lam : Fin (k + 1 + 1),
        (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX lam)) •
          reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
            ((if lam = ν then dnxSubForm μ else 0) -
              (if lam = μ then dnxSubForm ν else 0))))) =
    ∑ μ : Fin (k + 1 + 1),
      ((∑ ν : Fin (k + 1 + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
        (∑ ν : Fin (k + 1 + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν))) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ)) := by
  have hterm : ∀ μ ν lam : Fin (k + 1 + 1),
      (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX lam)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
          ((if lam = ν then dnxSubForm μ else 0) -
            (if lam = μ then dnxSubForm ν else 0))) =
      (if lam = ν then (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ)) else 0) -
      (if lam = μ then (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX μ)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm ν)) else 0) := by
    intro μ ν lam
    ext u
    by_cases h1 : lam = ν <;> by_cases h2 : lam = μ
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, h1.symm.trans h2,
        sub_self, wedge_zero_right]
      simp [ContinuousAlternatingMap.smul_apply, reindexFin_apply]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, h1, sub_zero]
      simp [ContinuousAlternatingMap.smul_apply, reindexFin_apply]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, h2, zero_sub]
      have hneg : wedge (dqForm (n := k + 1 + 1) (N := N) i) (-dnxSubForm ν) =
          -wedge (dqForm (n := k + 1 + 1) (N := N) i) (dnxSubForm ν) := by
        rw [← neg_one_smul ℝ (dnxSubForm ν), wedge_smul_right, neg_one_smul]
      rw [hneg]
      simp [ContinuousAlternatingMap.smul_apply, reindexFin_apply]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, sub_self,
        wedge_zero_right]
      simp [ContinuousAlternatingMap.smul_apply, reindexFin_apply]
  have hsum1 : ∀ μ ν : Fin (k + 1 + 1),
      (∑ lam : Fin (k + 1 + 1),
        (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX lam)) •
          reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i)
            ((if lam = ν then dnxSubForm μ else 0) -
              (if lam = μ then dnxSubForm ν else 0)))) =
      (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ)) -
      (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX μ)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm ν)) := by
    intro μ ν
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hsum1, Finset.sum_sub_distrib, neg_sub]
  rw [Finset.sum_comm (f := fun μ ν ↦
    (extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX μ)) •
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm ν)))]
  have hsum_smul : ∀ (a : Fin (k + 1 + 1) → ℝ)
      (φ : ExtendedMultiphaseCoord (k + 1 + 1) N [⋀^Fin (k + 2)]→L[ℝ] ℝ),
      (∑ x : Fin (k + 1 + 1), a x • φ) = (∑ x : Fin (k + 1 + 1), a x) • φ := by
    intro a φ
    ext w
    simp [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [sub_smul, hsum_smul, hsum_smul]

private lemma interiorProduct_eq_extDeriv_canonical_zero {N : ℕ}
    {U : Set (ExtendedMultiphaseCoord 1 N)}
    {X : ExtendedMultiphaseCoord 1 N → ExtendedMultiphaseCoord 1 N}
    {f₀ : Fin 1 → ExtendedMultiphaseCoord 1 N → ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsMultihamiltonianComponentsWithOn U X f₀)
    {z : ExtendedMultiphaseCoord 1 N} (hz : z ∈ U) :
    interiorProduct X (fun _ ↦ multisymplecticForm 0 N) z =
      extDeriv (canonicalMultihamiltonianForm X f₀) z := by
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hcomp' := (isMultihamiltonianComponentsWithOn_iff U X f₀).mp hcomp
  have hf₀z : ∀ μ, DifferentiableAt ℝ (f₀ μ) z := fun μ ↦
    ((hcomp'.1 μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨hXXp, hXXe, hQPp, hQPe, hf₀p, hf₀e, _, hPcomp, hEcomp⟩ := hcomp'.2 z hz
  let fScalar : ExtendedMultiphaseCoord 1 N → ℝ := fun y ↦
    (∑ i : Fin N, extP y (i, 0) * extQ (X y) i) + extE y * extX (X y) 0 + f₀ 0 y
  have hfScalar_diff : DifferentiableAt ℝ fScalar z :=
    canonical_fScalar_diff (U := U) hXz hf₀z 0
  have hfScalar_deriv : ∀ v, fderiv ℝ fScalar z v =
      (∑ i : Fin N, (extP v (i, 0) * extQ (X z) i +
        extP z (i, 0) * fderiv ℝ (fun y ↦ extQ (X y) i) z v)) +
      (extE v * extX (X z) 0 + extE z * fderiv ℝ (fun y ↦ extX (X y) 0) z v) +
      fderiv ℝ (f₀ 0) z v :=
    canonical_fScalar_fderiv hXz hf₀z 0
  rw [interiorProduct_multisymplecticForm_zero]
  have hform : canonicalMultihamiltonianForm (m := 0) X f₀ =
      fun y ↦ constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) (fScalar y) := by
    ext y w
    rw [canonicalMultihamiltonianForm_def]
    dsimp only
    rw [add_zero, Fin.sum_univ_one]
    have hsub0 : dnxSubForm (m := 0) (N := N) 0 =
        constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) 1 := by
      ext u; rw [dnxSubForm_apply, dnxForm_apply]
      let A : Matrix (Fin 1) (Fin 1) ℝ :=
        fun i j ↦ (Matrix.vecCons (basisX (N := N) 0) u i).1 j
      change Matrix.det A = _; rw [Matrix.det_fin_one]; simp [A]
    simp [hsub0, fScalar]
  rw [hform]
  let constCLM := (constOfIsEmptyLIE ℝ (ExtendedMultiphaseCoord 1 N) ℝ (Fin 0)).toLinearIsometry
    |>.toContinuousLinearMap
  have hcomp_c : (fun y : ExtendedMultiphaseCoord 1 N ↦
      constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) (fScalar y)) =
      constCLM ∘ fScalar := by ext y w; simp [constCLM]
  ext v
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv, hcomp_c, TauCeti.extDeriv_apply_fin_one, fderiv_comp z constCLM.differentiableAt
    hfScalar_diff, ContinuousLinearMap.comp_apply, constCLM.fderiv]
  have hsum01 : ∀ g : Fin 1 → ℝ, (∑ μ : Fin 1, g μ) = g 0 := fun g ↦ Fin.sum_univ_one g
  have hF_e : fderiv ℝ fScalar z (basisE 1 N) = extX (X z) 0 := by
    rw [hfScalar_deriv]
    have hPe : ∀ i, extP (basisE 1 N) (i, 0) = 0 := fun _ ↦ by simp [basisE_def]
    have hEe : extE (basisE 1 N) = 1 := by simp [basisE_def]
    simp_rw [hPe, hEe, hQPe, hXXe 0, hf₀e 0]
    simp
  have hF_p : ∀ k : Fin N, fderiv ℝ fScalar z (basisP (n := 1) k 0) = extQ (X z) k := fun k ↦ by
    rw [hfScalar_deriv]
    have hPp : ∀ i, extP (basisP (n := 1) k 0) (i, 0) = if i = k then 1 else 0 := fun i ↦ by
      simp [basisP_def, Pi.single_apply, Prod.mk.injEq]
    have hEp : extE (basisP (n := 1) k 0) = 0 := by simp
    simp_rw [hPp, hEp, hQPp _ k 0, hXXp 0 k 0, hf₀p 0 k 0]
    simp [Finset.sum_ite_eq']
  have hF_x : fderiv ℝ fScalar z (basisX (n := 1) (N := N) 0) = -extE (X z) := by
    rw [hfScalar_deriv]
    have hPx : ∀ i, extP (basisX (n := 1) (N := N) 0) (i, 0) = 0 := fun _ ↦ by simp [basisX_def]
    have hEx : extE (basisX (n := 1) (N := N) 0) = 0 := by simp [basisX_def]
    have hE' := hEcomp
    simp_rw [hsum01] at hE'
    simp_rw [hPx, hEx]
    simp only [zero_mul, zero_add]
    rw [hE']
    ring
  have hF_q : ∀ i : Fin N, fderiv ℝ fScalar z (basisQ (n := 1) i) = -extP (X z) (i, 0) :=
    fun i ↦ by
      rw [hfScalar_deriv]
      have hPq : ∀ j, extP (basisQ (n := 1) i) (j, 0) = 0 := fun _ ↦ by simp [basisQ_def]
      have hEq : extE (basisQ (n := 1) i) = 0 := by simp [basisQ_def]
      have hp := hPcomp i 0
      simp_rw [hsum01] at hp
      simp_rw [hPq, hEq]
      simp only [zero_mul, zero_add]
      linarith
  have hval : constCLM (fderiv ℝ fScalar z (v 0)) ![] = fderiv ℝ fScalar z (v 0) := rfl
  rw [hval, fderiv_ext_eq_sum (fderiv ℝ fScalar z) (v 0)]
  simp_rw [hsum01, hF_e, hF_p, hF_x, hF_q]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    dpForm_apply, dqForm_apply, deForm_apply, dxForm_apply, Matrix.cons_val_zero,
    extX_apply, extQ_apply, extP_apply, extE_apply, Finset.sum_sub_distrib, mul_neg,
    Finset.sum_neg_distrib]
  simp_rw [mul_comm _ ((v 0).2.2.1 _), mul_comm _ ((v 0).2.1 _)]
  ring

private lemma canonical_succ_sum1_eval {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N}
    {f₀ : Fin (k + 1 + 1) → ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N}
    (hXz : DifferentiableAt ℝ X z) (hf₀z : ∀ μ, DifferentiableAt ℝ (f₀ μ) z)
    (hXXp : ∀ μ (r : Fin N) κ, fderiv ℝ (fun y ↦ extX (X y) μ) z (basisP r κ) = 0)
    (hXXe : ∀ μ, fderiv ℝ (fun y ↦ extX (X y) μ) z (basisE (k + 1 + 1) N) = 0)
    (hQPp : ∀ (i r : Fin N) κ, fderiv ℝ (fun y ↦ extQ (X y) i) z (basisP r κ) = 0)
    (hQPe : ∀ i : Fin N, fderiv ℝ (fun y ↦ extQ (X y) i) z (basisE (k + 1 + 1) N) = 0)
    (hf₀p : ∀ μ (r : Fin N) κ, fderiv ℝ (f₀ μ) z (basisP r κ) = 0)
    (hf₀e : ∀ μ, fderiv ℝ (f₀ μ) z (basisE (k + 1 + 1) N) = 0) :
    (∑ μ : Fin (k + 1 + 1),
      extDeriv (fun y ↦
        ((∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y) •
          dnxSubForm (m := k + 1) (N := N) μ) z) =
    (∑ μ : Fin (k + 1 + 1),
      ((∑ i : Fin N, extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) +
        extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ) +
        fderiv ℝ (f₀ μ) z (basisX μ)) • dnxForm (k + 1 + 1) N) +
    (∑ μ : Fin (k + 1 + 1), ∑ i : Fin N,
      ((∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
        extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) +
        fderiv ℝ (f₀ μ) z (basisQ i)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) +
    (∑ μ : Fin (k + 1 + 1), ∑ i : Fin N, ∑ κ : Fin (k + 1 + 1),
      (if κ = μ then extQ (X z) i else 0) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i κ) (dnxSubForm μ))) +
    (∑ μ : Fin (k + 1 + 1), extX (X z) μ •
      reindexFin (Nat.add_comm 1 (k + 1))
        (wedge (deForm (k + 1 + 1) N) (dnxSubForm μ))) := by
  let fScalar : Fin (k + 1 + 1) → ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ := fun μ y ↦
    (∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y
  have hfScalar_diff : ∀ μ, DifferentiableAt ℝ (fScalar μ) z :=
    canonical_fScalar_diff (U := Set.univ) hXz hf₀z
  have hfScalar_deriv : ∀ μ v,
      fderiv ℝ (fScalar μ) z v =
        (∑ i : Fin N, (extP v (i, μ) * extQ (X z) i +
          extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z v)) +
        (extE v * extX (X z) μ + extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z v) +
        fderiv ℝ (f₀ μ) z v :=
    canonical_fScalar_fderiv hXz hf₀z
  have hE_side : ∀ μ, fderiv ℝ (fScalar μ) z (basisE (k + 1 + 1) N) = extX (X z) μ := fun μ ↦ by
    rw [hfScalar_deriv μ]
    have hPe : ∀ i, extP (basisE (k + 1 + 1) N) (i, μ) = 0 := fun _ ↦ by simp [basisE_def]
    have hEe : extE (basisE (k + 1 + 1) N) = 1 := by simp [basisE_def]
    simp_rw [hPe, hEe, hQPe, hXXe μ, hf₀e μ]
    simp
  have hP_side : ∀ μ j κ, fderiv ℝ (fScalar μ) z (basisP j κ) =
      if κ = μ then extQ (X z) j else 0 := fun μ j κ ↦ by
    rw [hfScalar_deriv μ]
    have hPp : ∀ i, extP (basisP (n := k + 1 + 1) j κ) (i, μ) =
        if i = j ∧ κ = μ then 1 else 0 := fun i ↦ by
      simp [basisP_def, Pi.single_apply, Prod.mk.injEq, eq_comm]
    have hEp : extE (basisP (n := k + 1 + 1) j κ) = 0 := by simp
    simp_rw [hPp, hEp, hQPp _ j κ, hXXp μ j κ, hf₀p μ j κ]
    simp only [mul_zero, add_zero, zero_mul]
    split_ifs with hκμ
    · subst hκμ; simp [Finset.sum_ite_eq']
    · simp [hκμ]
  have hX_side : ∀ μ, fderiv ℝ (fScalar μ) z (basisX μ) =
      (∑ i : Fin N, extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) +
      extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ) +
      fderiv ℝ (f₀ μ) z (basisX μ) := fun μ ↦ by
    rw [hfScalar_deriv μ]
    have hPx : ∀ i, extP (basisX (N := N) μ) (i, μ) = 0 := fun _ ↦ by simp [basisX_def]
    have hEx : extE (basisX (N := N) μ) = 0 := by simp [basisX_def]
    simp_rw [hPx, hEx]
    simp
  have hQ_side : ∀ μ i, fderiv ℝ (fScalar μ) z (basisQ i) =
      (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
      extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) +
      fderiv ℝ (f₀ μ) z (basisQ i) := fun μ i ↦ by
    rw [hfScalar_deriv μ]
    have hPq : ∀ j, extP (basisQ (n := k + 1 + 1) i) (j, μ) = 0 := fun _ ↦ by simp [basisQ_def]
    have hEq : extE (basisQ (n := k + 1 + 1) i) = 0 := by simp [basisQ_def]
    simp_rw [hPq, hEq]
    simp
  change (∑ μ : Fin (k + 1 + 1),
      extDeriv (fun y ↦ fScalar μ y • dnxSubForm (m := k + 1) (N := N) μ) z) = _
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [extDeriv_smul_dnxSub (hfScalar_diff μ) μ, hX_side μ, hE_side μ]
  simp_rw [hQ_side μ, hP_side μ]

private lemma canonical_succ_P_clean {k N : ℕ}
    (X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N)
    (z : ExtendedMultiphaseCoord (k + 1 + 1) N) :
    (∑ μ : Fin (k + 1 + 1), ∑ i : Fin N, ∑ κ : Fin (k + 1 + 1),
      (if κ = μ then extQ (X z) i else 0) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i κ) (dnxSubForm μ))) =
    ∑ i : Fin N, ∑ μ : Fin (k + 1 + 1), extQ (X z) i •
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i μ) (dnxSubForm μ)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single μ (fun κ _ hκ ↦ by simp [hκ]) (fun h ↦ absurd (Finset.mem_univ μ) h)]
  simp

private lemma canonical_succ_E_clean {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N}
    {f₀ : Fin (k + 1 + 1) → ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N}
    (hEcomp : extE (X z) =
      -extE z * (∑ μ : Fin (k + 1 + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) -
      (∑ i : Fin N, ∑ μ : Fin (k + 1 + 1),
        extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) -
      (∑ μ : Fin (k + 1 + 1), fderiv ℝ (f₀ μ) z (basisX μ))) :
    extE (X z) • dnxForm (k + 1 + 1) N =
      -(∑ μ : Fin (k + 1 + 1),
        ((∑ i : Fin N, extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) +
          extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ) +
          fderiv ℝ (f₀ μ) z (basisX μ)) • dnxForm (k + 1 + 1) N) := by
  rw [← Finset.sum_smul, ← neg_smul]
  refine congrArg (· • dnxForm (k + 1 + 1) N) ?_
  rw [hEcomp]
  have h1 : (∑ μ : Fin (k + 1 + 1),
      ((∑ i : Fin N, extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) +
        extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ) +
        fderiv ℝ (f₀ μ) z (basisX μ))) =
      (∑ μ : Fin (k + 1 + 1), ∑ i : Fin N,
        extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) +
      (∑ μ : Fin (k + 1 + 1), extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) +
      (∑ μ : Fin (k + 1 + 1), fderiv ℝ (f₀ μ) z (basisX μ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h2 : (∑ μ : Fin (k + 1 + 1), extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) =
      extE z * ∑ μ : Fin (k + 1 + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ) :=
    (Finset.mul_sum (s := Finset.univ)
      (f := fun μ ↦ fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) (a := extE z)).symm
  have h3 : (∑ μ : Fin (k + 1 + 1), ∑ i : Fin N,
        extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) =
      ∑ i : Fin N, ∑ μ : Fin (k + 1 + 1),
        extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ) :=
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun μ i ↦ extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ))
  rw [h1, h2, h3]
  ring

private lemma canonical_succ_Q_clean {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N}
    {f₀ : Fin (k + 1 + 1) → ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N}
    (hPcomp : ∀ (i : Fin N) (μ : Fin (k + 1 + 1)),
      extP (X z) (i, μ) =
        -extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) -
        (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
        (∑ ν : Fin (k + 1 + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
        (∑ ν : Fin (k + 1 + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) -
        fderiv ℝ (f₀ μ) z (basisQ i)) :
    (∑ i : Fin N, ∑ μ : Fin (k + 1 + 1), extP (X z) (i, μ) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) =
    (∑ i : Fin N, ∑ μ : Fin (k + 1 + 1),
      ((∑ ν : Fin (k + 1 + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
        (∑ ν : Fin (k + 1 + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν))) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) -
    (∑ μ : Fin (k + 1 + 1), ∑ i : Fin N,
      ((∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
        extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) +
        fderiv ℝ (f₀ μ) z (basisQ i)) •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) := by
  rw [Finset.sum_comm (f := fun μ i ↦
    ((∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
      extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) +
      fderiv ℝ (f₀ μ) z (basisQ i)) •
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ)))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← sub_smul]
  refine congrArg (· • reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) ?_
  rw [hPcomp i μ]
  ring

private lemma interiorProduct_eq_extDeriv_canonical_succ {k N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (k + 1 + 1) N)}
    {X : ExtendedMultiphaseCoord (k + 1 + 1) N → ExtendedMultiphaseCoord (k + 1 + 1) N}
    {f₀ : Fin (k + 1 + 1) → ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsMultihamiltonianComponentsWithOn U X f₀)
    {z : ExtendedMultiphaseCoord (k + 1 + 1) N} (hz : z ∈ U) :
    interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) z =
      extDeriv (canonicalMultihamiltonianForm (m := k + 1) X f₀) z := by
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hcomp' := (isMultihamiltonianComponentsWithOn_iff U X f₀).mp hcomp
  have hf₀z : ∀ μ, DifferentiableAt ℝ (f₀ μ) z := fun μ ↦
    ((hcomp'.1 μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨hXXp, hXXe, hQPp, hQPe, hf₀p, hf₀e, hXq, hPcomp, hEcomp⟩ := hcomp'.2 z hz
  let fScalar : Fin (k + 1 + 1) → ExtendedMultiphaseCoord (k + 1 + 1) N → ℝ := fun μ y ↦
    (∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y
  have hfScalar_diff : ∀ μ, DifferentiableAt ℝ (fScalar μ) z :=
    canonical_fScalar_diff (U := U) hXz hf₀z
  rw [interiorProduct_multisymplecticForm]
  have hform : canonicalMultihamiltonianForm (m := k + 1) X f₀ =
      (fun y ↦ ∑ μ : Fin (k + 1 + 1), fScalar μ y • dnxSubForm (m := k + 1) (N := N) μ) -
      fun y ↦ ∑ i : Fin N, ∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1),
        (extP y (i, μ) * extX (X y) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
    ext y w; rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      canonicalMultihamiltonianForm_succ_eq]
    simp [fScalar]
  have hdiff1 : DifferentiableAt ℝ
      (fun y ↦ ∑ μ : Fin (k + 1 + 1), fScalar μ y • dnxSubForm (m := k + 1) (N := N) μ) z :=
    DifferentiableAt.fun_sum fun μ _ ↦ (hfScalar_diff μ).smul_const _
  have hdiff_prod : ∀ i μ ν,
      DifferentiableAt ℝ (fun y ↦ extP y (i, μ) * extX (X y) ν) z := fun i μ ν ↦
    ((extP_coord_contDiff (k + 1 + 1) N i μ).contDiffAt.differentiableAt (by simp)).mul
      (extX_differentiableAt hXz ν)
  have hdiff2 : DifferentiableAt ℝ (fun y ↦
      ∑ i : Fin N, ∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1),
        (extP y (i, μ) * extX (X y) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) z :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun μ _ ↦
      DifferentiableAt.fun_sum fun ν _ ↦ (hdiff_prod i μ ν).smul_const _
  rw [hform, TauCeti.extDeriv_sub hdiff1 hdiff2,
    extDeriv_fun_sum Finset.univ _ z fun μ _ ↦ (hfScalar_diff μ).smul_const _,
    extDeriv_fun_sum Finset.univ _ z fun i _ ↦
      DifferentiableAt.fun_sum fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦
        (hdiff_prod i μ ν).smul_const _]
  have hsum1_eval := canonical_succ_sum1_eval hXz hf₀z hXXp hXXe hQPp hQPe hf₀p hf₀e
  have hinner2 : ∀ i : Fin N,
      extDeriv (fun y : ExtendedMultiphaseCoord (k + 1 + 1) N ↦
        ∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1),
          (extP y (i, μ) * extX (X y) ν) •
            reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) z =
      (∑ μ : Fin (k + 1 + 1),
        ((∑ ν : Fin (k + 1 + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
          (∑ ν : Fin (k + 1 + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν))) •
          reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) -
      (∑ μ : Fin (k + 1 + 1), ∑ ν : Fin (k + 1 + 1), extX (X z) ν •
        reindexFin (show 1 + (1 + k) = k + 2 by omega)
          (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν)))) := fun i ↦ by
    rw [extDeriv_sum_p_mul_x_wedge_dq_dnxSubSub (k := k) (N := N) hXz hXXp hXXe hXq i]
    simp only [Finset.sum_sub_distrib]
    rw [reverse_X_split X z i]
  rw [hsum1_eval]
  simp_rw [hinner2, Finset.sum_sub_distrib]
  rw [canonical_succ_P_clean X z, canonical_succ_E_clean hEcomp, canonical_succ_Q_clean hPcomp]
  abel

public section

/-! ### Reverse Direction: Component Equations Imply `i_X ω = df` -/

/-- Under the repaired component equations (`IsMultihamiltonianComponentsWithOn U X f₀`), the
canonical Hamiltonian `m`-form `f = canonicalMultihamiltonianForm X f₀` satisfies `i_X ω = df`
on `U` (Equations (7), (13), and (14)). -/
theorem interiorProduct_eq_extDeriv_canonicalMultihamiltonianForm {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsMultihamiltonianComponentsWithOn U X f₀)
    {z : ExtendedMultiphaseCoord (m + 1) N} (hz : z ∈ U) :
    interiorProduct X (fun _ ↦ multisymplecticForm m N) z =
      extDeriv (canonicalMultihamiltonianForm X f₀) z := by
  cases m with
  | zero => exact interiorProduct_eq_extDeriv_canonical_zero hU hX hcomp hz
  | succ k => exact interiorProduct_eq_extDeriv_canonical_succ hU hX hcomp hz

/-- The multisymplectic component equations on an open set `U` imply global (hence local)
multihamiltonianness on `U`. -/
theorem IsMultihamiltonianComponentsOn.isGloballyMultihamiltonianOn {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsMultihamiltonianComponentsOn U X) :
    IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm m N) U X := by
  rw [isGloballyMultihamiltonianOn_iff]
  rw [isMultihamiltonianComponentsOn_iff] at hcomp
  rcases hcomp with ⟨f₀, hf₀⟩
  have hf₀' := (isMultihamiltonianComponentsWithOn_iff U X f₀).mp hf₀
  refine ⟨canonicalMultihamiltonianForm X f₀, ?_, fun z hz ↦
    interiorProduct_eq_extDeriv_canonicalMultihamiltonianForm hU hX hf₀ hz⟩
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ExtendedMultiphaseCoord (m + 1) N ↦
      ∑ μ : Fin (m + 1),
        ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ + f₀ μ z) •
          dnxSubForm (m := m) (N := N) μ) U :=
    ContDiffOn.sum fun μ _ ↦
      (((ContDiffOn.sum fun i _ ↦
          (extP_coord_contDiff (m + 1) N i μ).contDiffOn.mul (extQ_contDiffOn hX i)).add
        ((extE_coord_contDiff (m + 1) N).contDiffOn.mul (extX_contDiffOn hX μ))).add
        (hf₀'.1 μ)).smul contDiff_const.contDiffOn
  have hform : canonicalMultihamiltonianForm X f₀ =
      (fun z ↦ ∑ μ : Fin (m + 1),
        ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ + f₀ μ z) •
          dnxSubForm (m := m) (N := N) μ) +
      fun z ↦ match m with
        | 0 => 0
        | k + 1 =>
          (1 / 2 : ℝ) •
            ∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
              (extP z (i, ν) * extX (X z) μ - extP z (i, μ) * extX (X z) ν) •
                reindexFin (Nat.add_comm 1 k)
                  (wedge (dqForm i) (dnxSubSubForm (m := k) (N := N) μ ν)) := by
    ext z w
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, canonicalMultihamiltonianForm_def]
    cases m <;> rfl
  rw [hform]
  refine h1.add ?_
  cases m with
  | zero => exact contDiff_const.contDiffOn
  | succ k =>
    refine (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun μ _ ↦ ContDiffOn.sum fun ν _ ↦
      (((extP_coord_contDiff (k + 2) N i ν).contDiffOn.mul (extX_contDiffOn hX μ)).sub
        ((extP_coord_contDiff (k + 2) N i μ).contDiffOn.mul (extX_contDiffOn hX ν))).smul
        contDiff_const.contDiffOn).const_smul (1 / 2 : ℝ)

end

end Papers.arxiv_1010_0337
