module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky Alexander A. Sherstov, "A
   Separation of NP and coNP in Multiparty Communication Complexity", toc-v006a010, DOI:
   https://doi.org/10.4086/toc.2010.v006a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v006a010.Defs
public import Papers.toc_v006a010.Discrepancy
public import Papers.toc_v006a010.DualAndPattern
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty Pattern Discrepancy (Section 5, Claims 5.3–5.4 and Theorem 5.2)

This module formalizes Claims 5.3 and 5.4 and Theorem 5.2 (David–Pitassi) of Gavinsky and
Sherstov (2010).

## Main definitions

* `Papers.«toc-v006a010».multipartyPatternFun`: the `(k + 1)`-party function
  `H_α(x, y₁, ..., y_k) = h(x|_{α(y₁, ..., y_k)})`.
* `Papers.«toc-v006a010».multipartyPatternDist`: the `(k + 1)`-party probability distribution
  `P_α(x, y₁, ..., y_k) = 2 ^ (-(k + 1) n + m) * μ(x|_{α(y₁, ..., y_k)})`.

## Main results

* `Papers.«toc-v006a010».claim_5_3_general`, `Papers.«toc-v006a010».claim_5_3`: Fourier
  vanishing when `|⋃ S_z| > m * 2^k - d * 2^(k-1)` (`paper.md:430-432`).
* `Papers.«toc-v006a010».claim_5_4`: `|Γ(Y)| ≤ 2 ^ (-|⋃ S_z|)` (`paper.md:434-435`).
* `Papers.«toc-v006a010».prob_card_biUnion_sizedSubset_eq_le`: union-size tail bound for `K`
  independent uniform `m`-subsets of `[n]`.
* `Papers.«toc-v006a010».theorem_5_2`: David–Pitassi expected multiparty discrepancy bound
  `𝔼_α [disc_{P_α}(H_α) ^ (2^k)] ≤ 2 ^ (-n / 2) + 2 ^ (-d * 2^k + 1)` (`paper.md:408-448`).
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### Claim 5.3 and Claim 5.4 -/

/-- **General double-counting Claim 5.3**: for any finite index type `U` and embeddings
`ι : U → Fin m ↪ Fin n`, if `2 * |⋃ u, range(ι u)| > 2 * m * |U| - d * |U|` and `ψ` has zero
Fourier coefficients below degree `d`, then `𝔼_x ∏ u, ψ(x ∘ ι u) = 0`. -/
theorem claim_5_3_general {U : Type*} [Fintype U] {m n d : ℕ}
    (ι : U → Fin m ↪ Fin n) {ψ : BitString m → ℝ}
    (hψ : ∀ S : Finset (Fin m), #S < d → fourierCoeff ψ S = 0)
    (hunion : 2 * m * Fintype.card U - d * Fintype.card U <
      2 * #(univ.biUnion fun u => univ.map (ι u))) :
    𝔼 x : BitString n, ∏ u : U, ψ (fun j => x (ι u j)) = 0 := by
  classical
  set S : U → Finset (Fin n) := fun u => univ.map (ι u)
  set shared : U → Finset (Fin n) := fun u => S u ∩ (univ.erase u).biUnion S
  set uniq : U → Finset (Fin n) := fun u => S u \ (univ.erase u).biUnion S
  have hS_card (u : U) : #(S u) = m := by simp [S]
  have hsplit (u : U) : #(uniq u) + #(shared u) = m := by
    simp [uniq, shared, hS_card u]
  suffices hex : ∃ u₀ : U, #(shared u₀) < d by
    obtain ⟨u₀, hu₀⟩ := hex
    exact expect_prod_comp_eq_zero_of_unique_coords ι hψ u₀ hu₀
  by_contra hall
  push Not at hall
  set W : Finset (Fin n) := univ.biUnion S
  set W₁ : Finset (Fin n) := univ.biUnion uniq
  have hW₁_sub : W₁ ⊆ W := by
    intro a ha
    obtain ⟨u, _, hau⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨u, mem_univ u, sdiff_subset hau⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set U) uniq := by
    intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hau hav
    have hmem : a ∈ (univ.erase u).biUnion S :=
      mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨huv.symm, mem_univ v⟩, sdiff_subset hav⟩
    exact (mem_sdiff.mp hau).2 hmem
  have hW₁_card : #W₁ = ∑ u : U, #(uniq u) :=
    card_biUnion fun u _ v _ huv => hdisj trivial trivial huv
  have hmult : 2 * #(W \ W₁) ≤ ∑ u : U, #(shared u) := by
    have hcount : ∑ u : U, #(shared u) = ∑ a ∈ W, #{u : U | a ∈ shared u} := by
      have h1 : ∑ u : U, #(shared u) = ∑ u : U, ∑ a ∈ W, if a ∈ shared u then 1 else 0 := by
        refine sum_congr rfl fun u _ => ?_
        have hsub : shared u ⊆ W :=
          inter_subset_left.trans (subset_biUnion_of_mem S (mem_univ u))
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, card_eq_sum_ones]
      rw [h1, sum_comm]
      exact sum_congr rfl fun a _ => by simp
    rw [hcount]
    calc 2 * #(W \ W₁) = ∑ _a ∈ W \ W₁, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ W \ W₁, #{u : U | a ∈ shared u} := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨haW, haW₁⟩ := mem_sdiff.mp ha
          obtain ⟨u₁, _, hau₁⟩ := mem_biUnion.mp haW
          have hnot_u₁ : a ∉ uniq u₁ := fun h => haW₁ (mem_biUnion.mpr ⟨u₁, mem_univ u₁, h⟩)
          have hmem_other : a ∈ (univ.erase u₁).biUnion S := by
            by_contra hnot
            exact hnot_u₁ (mem_sdiff.mpr ⟨hau₁, hnot⟩)
          obtain ⟨u₂, hu₂, hau₂⟩ := mem_biUnion.mp hmem_other
          have hne : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
          have h1 : u₁ ∈ univ.filter (fun u => a ∈ shared u) :=
            mem_filter.mpr ⟨mem_univ u₁, mem_inter.mpr ⟨hau₁, hmem_other⟩⟩
          have h2 : u₂ ∈ univ.filter (fun u => a ∈ shared u) :=
            mem_filter.mpr ⟨mem_univ u₂, mem_inter.mpr ⟨hau₂,
              mem_biUnion.mpr ⟨u₁, mem_erase.mpr ⟨hne.symm, mem_univ u₁⟩, hau₁⟩⟩⟩
          have hpair : ({u₁, u₂} : Finset U) ⊆ univ.filter (fun u => a ∈ shared u) := by
            intro u hu; rcases mem_insert.mp hu with rfl | hu'
            · exact h1
            · rw [mem_singleton.mp hu']; exact h2
          calc 2 = #({u₁, u₂} : Finset U) := (card_pair hne.symm).symm
            _ ≤ #{u : U | a ∈ shared u} := card_le_card hpair
      _ ≤ ∑ a ∈ W, #{u : U | a ∈ shared u} := sum_le_sum_of_subset sdiff_subset
  have hW_eq : #W = #W₁ + #(W \ W₁) := by
    have := card_sdiff_add_card_eq_card hW₁_sub; omega
  have hsum_split : (∑ u : U, #(uniq u)) + (∑ u : U, #(shared u)) = m * Fintype.card U := by
    rw [← sum_add_distrib]
    simp_rw [hsplit]
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hsum_shared : d * Fintype.card U ≤ ∑ u : U, #(shared u) := by
    calc d * Fintype.card U = ∑ _u : U, d := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ u : U, #(shared u) := sum_le_sum fun u _ => hall u
  have h2m : 2 * m * Fintype.card U = 2 * (m * Fintype.card U) := by ring
  omega

/-- **Claim 5.3** (`paper.md:430-432`): for a family of `2 ^ k` subsets
`S : BitString k → SizedSubset n m`, if `2 * |⋃_z S_z| > 2 * m * 2^k - d * 2^k`, then
`𝔼_x ∏_z ψ(x|_{S_z}) = 0`. -/
theorem claim_5_3 {k m n d : ℕ} (S : BitString k → SizedSubset n m) {ψ : BitString m → ℝ}
    (hψ : ∀ T : Finset (Fin m), #T < d → fourierCoeff ψ T = 0)
    (hunion : 2 * m * 2 ^ k - d * 2 ^ k < 2 * #(univ.biUnion fun z => (S z).1)) :
    𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (S z)) = 0 := by
  let ι : BitString k → Fin m ↪ Fin n := fun z => ((S z).1.orderEmbOfFin (S z).2).toEmbedding
  have hrange (z : BitString k) : univ.map (ι z) = (S z).1 := by
    ext a
    simp only [ι, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem (S z).1 (S z).2 j,
      fun ha => by
        have hmem : a ∈ Set.range ((S z).1.orderEmbOfFin (S z).2) := by
          rw [Finset.range_orderEmbOfFin]; exact ha
        exact hmem⟩
  have hcard : Fintype.card (BitString k) = 2 ^ k := card_bitString k
  have hbiUnion : (univ.biUnion fun z => univ.map (ι z)) = univ.biUnion fun z => (S z).1 := by
    congr 1; funext z; exact hrange z
  exact claim_5_3_general ι hψ (by rw [hcard, hbiUnion]; exact hunion)

/-- **Claim 5.4** (`paper.md:434-435`): for every family `S : BitString k → SizedSubset n m` and
`ψ` with `∑ |ψ| = 1`, `|𝔼_x ∏_z ψ(x|_{S_z})| ≤ 2 ^ (-|⋃_z S_z|)`. -/
theorem claim_5_4 {k m n : ℕ} (S : BitString k → SizedSubset n m) {ψ : BitString m → ℝ}
    (hψ : ∑ z : BitString m, |ψ z| = 1) :
    |𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (S z))| ≤
      (2 : ℝ) ^ (-(#(univ.biUnion fun z => (S z).1) : ℤ)) := by
  let ι : BitString k → Fin m → Fin n := fun z j => (S z).1.orderEmbOfFin (S z).2 j
  have himg (z : BitString k) : univ.image (ι z) = (S z).1 := by
    ext a
    simp only [ι, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem (S z).1 (S z).2 j,
      fun ha => by
        have hmem : a ∈ Set.range ((S z).1.orderEmbOfFin (S z).2) := by
          rw [Finset.range_orderEmbOfFin]; exact ha
        exact hmem⟩
  have hbi : (univ.biUnion fun z => univ.image (ι z)) = univ.biUnion fun z => (S z).1 := by
    congr 1; funext z; exact himg z
  have hrew : (fun x : BitString n => ∏ z : BitString k, ψ (restrictSubset x (S z))) =
      fun x : BitString n => ∏ z : BitString k, ψ (fun j => x (ι z j)) := by
    funext x
    refine prod_congr rfl fun z _ => congrArg ψ (funext fun j => restrictSubset_apply x (S z) j)
  rw [hrew]
  simpa [ι, hbi] using abs_expect_prod_comp_le_two_pow_neg_card_union ι hψ

/-! ### Subset-union collision bound for independent uniform `m`-subsets -/

/-- For `a ≤ n` and `j ≤ n`, `a.descFactorial j / n.descFactorial j ≤ (a / n) ^ j`. -/
theorem descFactorial_div_le_pow {a n j : ℕ} (han : a ≤ n) (hjn : j ≤ n) :
    (a.descFactorial j : ℝ) / (n.descFactorial j : ℝ) ≤ ((a : ℝ) / (n : ℝ)) ^ j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have ha0 : a = 0 := by omega
    have hj0 : j = 0 := by omega
    simp [ha0, hj0]
  have hmul : ∀ t ≤ n, (a.descFactorial t : ℝ) * (n : ℝ) ^ t ≤
      (n.descFactorial t : ℝ) * (a : ℝ) ^ t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      push_cast
      have hih := ih (by omega)
      by_cases hat : a ≤ t
      · have h0 : a - t = 0 := Nat.sub_eq_zero_of_le hat
        rw [h0]
        simp only [CharP.cast_eq_zero, zero_mul]
        positivity
      · push Not at hat
        have hstep : ((a - t : ℕ) : ℝ) * (n : ℝ) ≤ ((n - t : ℕ) : ℝ) * (a : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
          nlinarith [Nat.cast_nonneg (α := ℝ) t]
        calc ((a - t : ℕ) : ℝ) * (a.descFactorial t : ℝ) * ((n : ℝ) ^ t * (n : ℝ))
            = (((a - t : ℕ) : ℝ) * (n : ℝ)) * ((a.descFactorial t : ℝ) * (n : ℝ) ^ t) := by ring
          _ ≤ (((n - t : ℕ) : ℝ) * (a : ℝ)) * ((n.descFactorial t : ℝ) * (a : ℝ) ^ t) :=
              mul_le_mul hstep hih (by positivity) (by positivity)
          _ = ((n - t : ℕ) : ℝ) * (n.descFactorial t : ℝ) * ((a : ℝ) ^ t * (a : ℝ)) := by ring
  have hndesc_pos : (0 : ℝ) < (n.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  rw [div_pow, div_le_div_iff₀ hndesc_pos (by positivity), mul_comm ((a : ℝ) ^ j)]
  exact hmul j hjn

private theorem card_inj_mapsTo_le {n m : ℕ} (J : Finset (Fin m)) (U : Finset (Fin n)) :
    #{f : {f : Fin m → Fin n // Function.Injective f} | ∀ t ∈ J, f.1 t ∈ U} ≤
      (#U).descFactorial #J * (n - #J).descFactorial (m - #J) := by
  classical
  let Inj := {f : Fin m → Fin n // Function.Injective f}
  let InjOnJ := {g : J → U // Function.Injective g}
  let fiber (g : InjOnJ) : Finset Inj :=
    univ.filter fun f => ∀ t : J, f.1 t.1 = (g.1 t).1
  have hsub_union :
      (univ.filter fun f : Inj => ∀ t ∈ J, f.1 t ∈ U) ⊆ univ.biUnion fiber := by
    intro f hf
    have hmaps := (mem_filter.mp hf).2
    let g : InjOnJ := ⟨fun t => ⟨f.1 t.1, hmaps t.1 t.2⟩, fun t₁ t₂ h =>
      Subtype.ext (f.2 (congrArg Subtype.val h))⟩
    exact mem_biUnion.mpr ⟨g, mem_univ g, mem_filter.mpr ⟨mem_univ f, fun _ => rfl⟩⟩
  have hfiber_card (g : InjOnJ) : #(fiber g) ≤ (n - #J).descFactorial (m - #J) := by
    let img : Finset (Fin n) := univ.image fun t : J => (g.1 t).1
    have himg_card : #img = #J := by
      rw [card_image_of_injective _ fun t₁ t₂ h => g.2 (Subtype.ext h), card_univ, Fintype.card_coe]
    let comp := {a : Fin n // a ∉ img}
    have hcomp_card : Fintype.card comp = n - #J := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun a => a ∈ img)
      rw [filter_mem_eq_inter, univ_inter, himg_card, card_univ, Fintype.card_fin] at h1
      rw [Fintype.card_subtype]; omega
    let dom := {t : Fin m // t ∉ J}
    have hdom_card : Fintype.card dom = m - #J := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun t => t ∈ J)
      rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at h1
      rw [Fintype.card_subtype]; omega
    have hmap : #(fiber g) ≤ Fintype.card (dom ↪ comp) := by
      have hinj_emb : Function.Injective (fun f : fiber g =>
          (⟨fun t : dom => ⟨f.1.1 t.1, by
              intro hmem
              obtain ⟨t', -, ht'⟩ := mem_image.mp hmem
              have heq := f.1.2 (((mem_filter.mp f.2).2 t').trans ht')
              exact t.2 (heq ▸ t'.2)⟩,
            fun t₁ t₂ h => Subtype.ext (f.1.2 (congrArg Subtype.val h))⟩ : dom ↪ comp)) := by
        intro f₁ f₂ h
        apply Subtype.ext
        apply Subtype.ext
        funext t
        by_cases ht : t ∈ J
        · rw [(mem_filter.mp f₁.2).2 ⟨t, ht⟩, (mem_filter.mp f₂.2).2 ⟨t, ht⟩]
        · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨t, ht⟩)
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj_emb
    simpa [Fintype.card_embedding_eq, hcomp_card, hdom_card] using hmap
  have hcard_injOnJ : Fintype.card InjOnJ = (#U).descFactorial #J := by
    let e : InjOnJ ≃ (J ↪ U) :=
      { toFun := fun g => ⟨g.1, g.2⟩
        invFun := fun g => ⟨g.1, g.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  calc #{f : Inj | ∀ t ∈ J, f.1 t ∈ U}
      ≤ #(univ.biUnion fiber) := card_le_card hsub_union
    _ ≤ ∑ g : InjOnJ, #(fiber g) := card_biUnion_le
    _ ≤ ∑ _g : InjOnJ, (n - #J).descFactorial (m - #J) := sum_le_sum fun g _ => hfiber_card g
    _ = (#U).descFactorial #J * (n - #J).descFactorial (m - #J) := by
        rw [sum_const, card_univ, hcard_injOnJ, smul_eq_mul]

private theorem card_inj_fin (n m : ℕ) :
    Fintype.card {f : Fin m → Fin n // Function.Injective f} = n.descFactorial m := by
  let e : {f : Fin m → Fin n // Function.Injective f} ≃ (Fin m ↪ Fin n) :=
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private def injColl {n m K : ℕ} (f : Fin K → {g : Fin m → Fin n // Function.Injective g}) :
    Finset (Fin K × Fin m) :=
  univ.filter fun p => ∃ r' : Fin K, r' < p.1 ∧ (f p.1).1 p.2 ∈ univ.image (f r').1

private theorem card_biUnion_add_card_injColl {n m K : ℕ}
    (f : Fin K → {g : Fin m → Fin n // Function.Injective g}) :
    #(univ.biUnion fun r => univ.image (f r).1) + #(injColl f) = m * K := by
  classical
  induction K with
  | zero => simp [injColl]
  | succ K ih =>
    let fPrev : Fin K → {g : Fin m → Fin n // Function.Injective g} := fun r => f r.castSucc
    let g := f (Fin.last K)
    set U : Finset (Fin n) := univ.biUnion fun r : Fin K => univ.image (fPrev r).1
    set A : Finset (Fin n) := univ.image g.1
    have hA_card : #A = m := by rw [card_image_of_injective _ g.2, card_univ, Fintype.card_fin]
    have hU_union : (univ.biUnion fun r : Fin (K + 1) => univ.image (f r).1) = U ∪ A := by
      ext a
      simp only [mem_biUnion, mem_univ, true_and, mem_union, U, A, fPrev, g]
      constructor
      · rintro ⟨r, hr⟩
        refine Fin.lastCases ?_ ?_ r hr
        · intro h; exact Or.inr h
        · intro r' h; exact Or.inl ⟨r', h⟩
      · rintro (⟨r', hr'⟩ | h)
        · exact ⟨r'.castSucc, hr'⟩
        · exact ⟨Fin.last K, h⟩
    have hcard_UA : #(U ∪ A) + #(A ∩ U) = #U + m := by
      rw [inter_comm, ← hA_card]; exact card_union_add_card_inter U A
    -- Split `injColl f` into `r < Fin.last K` and `r = Fin.last K`.
    let oldPart := (injColl f).filter fun p => p.1 ≠ Fin.last K
    let newPart := (injColl f).filter fun p => p.1 = Fin.last K
    have hcoll_split : #(injColl f) = #oldPart + #newPart :=
      (card_filter_add_card_filter_not (s := injColl f) (fun p => p.1 ≠ Fin.last K)).symm.trans
        (by simp [oldPart, newPart])
    have hold_card : #oldPart = #(injColl fPrev) := by
      symm
      refine Finset.card_nbij (fun p : Fin K × Fin m => (p.1.castSucc, p.2)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨r', hr'lt, hr'mem⟩ := (mem_filter.mp hp).2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          ⟨r'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hr'lt, hr'mem⟩⟩,
          Fin.castSucc_ne_last p.1⟩)
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        have ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Fin.castSucc_injective K h1) h2
      · intro q hq
        obtain ⟨hqcoll, hne⟩ := mem_filter.mp (mem_coe.mp hq)
        obtain ⟨r', hr'lt, hr'mem⟩ := (mem_filter.mp hqcoll).2
        have hr'ne : r' ≠ Fin.last K := ne_of_lt (lt_of_lt_of_le hr'lt (Fin.le_last _))
        refine ⟨(q.1.castPred hne, q.2), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
          ⟨r'.castPred hr'ne, ?_, ?_⟩⟩), ?_⟩
        · exact Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hr'lt)
        · simpa [fPrev, Fin.castSucc_castPred] using hr'mem
        · exact Prod.ext (Fin.castSucc_castPred q.1 hne) rfl
    have hnew_card : #newPart = #(A ∩ U) := by
      refine Finset.card_nbij (fun p : Fin (K + 1) × Fin m => g.1 p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpcoll, hpeq⟩ := mem_filter.mp hp
        obtain ⟨r', hr'lt, hr'mem⟩ := (mem_filter.mp hpcoll).2
        have hr'ne : r' ≠ Fin.last K := by
          rw [hpeq] at hr'lt; exact ne_of_lt hr'lt
        have hmemA : g.1 p.2 ∈ A := mem_image_of_mem g.1 (mem_univ p.2)
        have hmemU : g.1 p.2 ∈ U := by
          refine mem_biUnion.mpr ⟨r'.castPred hr'ne, mem_univ _, ?_⟩
          have h1 : (f p.1).1 p.2 = g.1 p.2 := by rw [hpeq]
          simpa [fPrev, Fin.castSucc_castPred, h1] using hr'mem
        exact mem_coe.mpr (mem_inter.mpr ⟨hmemA, hmemU⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (mem_filter.mp hp₁).2
        have h2 := (mem_filter.mp hp₂).2
        exact Prod.ext (h1.trans h2.symm) (g.2 heq)
      · intro a ha
        obtain ⟨haA, haU⟩ := mem_inter.mp (mem_coe.mp ha)
        obtain ⟨t, -, rfl⟩ := mem_image.mp haA
        obtain ⟨r', -, hr'mem⟩ := mem_biUnion.mp haU
        refine ⟨(Fin.last K, t), mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          ⟨r'.castSucc, Fin.castSucc_lt_last r', ?_⟩⟩, rfl⟩), rfl⟩
        simpa [fPrev, g] using hr'mem
    rw [hU_union, hcoll_split, hold_card, hnew_card]
    have hih := ih fPrev
    change #U + #(injColl fPrev) = m * K at hih
    have hmK : m * (K + 1) = m * K + m := by ring
    omega

/-- For `K` independent uniform `m`-subsets of `Fin n` (`m ≤ n`) and `i ≤ m * K`, the probability
that their union has size `m * K - i` is at most `choose (m * K) i * (m * K / n) ^ i`. -/
theorem prob_card_biUnion_sizedSubset_eq_le {n m K i : ℕ} (hm : m ≤ n) (hi : i ≤ m * K) :
    (#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
        (Fintype.card (Fin K → SizedSubset n m) : ℝ) ≤
      ((m * K).choose i : ℝ) * ((m * K : ℝ) / (n : ℝ)) ^ i := by
  classical
  let Inj := {g : Fin m → Fin n // Function.Injective g}
  have hInj_card : Fintype.card Inj = n.descFactorial m := card_inj_fin n m
  -- Step 1: Bound the fraction of ordered tuples `f : Fin K → Inj` with `I ⊆ injColl f`.
  have hfixed_I : ∀ (K' : ℕ) (I : Finset (Fin K' × Fin m)),
      (#{f : Fin K' → Inj | I ⊆ injColl f} : ℝ) / (n.descFactorial m : ℝ) ^ K' ≤
        ((m * K' : ℝ) / (n : ℝ)) ^ #I := by
    intro K'
    induction K' with
    | zero =>
      intro I
      have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
      subst hI
      simp
    | succ K' ih =>
      intro I
      let IPrev : Finset (Fin K' × Fin m) :=
        univ.filter fun p => (p.1.castSucc, p.2) ∈ I
      let J : Finset (Fin m) := univ.filter fun t => (Fin.last K', t) ∈ I
      have hI_card : #I = #IPrev + #J := by
        have hsplit := (card_filter_add_card_filter_not (s := I) (fun p => p.1 ≠ Fin.last K')).symm
        have h1 : #(I.filter fun p => p.1 ≠ Fin.last K') = #IPrev := by
          symm
          refine Finset.card_nbij (fun p : Fin K' × Fin m => (p.1.castSucc, p.2)) ?_ ?_ ?_
          · intro p hp
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hp).2, Fin.castSucc_ne_last p.1⟩)
          · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            have ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext (Fin.castSucc_injective K' h1) h2
          · intro q hq
            obtain ⟨hqI, hne⟩ := mem_filter.mp (mem_coe.mp hq)
            refine ⟨(q.1.castPred hne, q.2), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), ?_⟩
            · simpa [Fin.castSucc_castPred] using hqI
            · exact Prod.ext (Fin.castSucc_castPred q.1 hne) rfl
        have h2 : #(I.filter fun p => ¬p.1 ≠ Fin.last K') = #J := by
          symm
          refine Finset.card_nbij (fun t : Fin m => (Fin.last K', t)) ?_ ?_ ?_
          · intro t ht
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp ht).2, not_not.mpr rfl⟩)
          · intro t₁ _ t₂ _ h; exact congrArg Prod.snd h
          · intro q hq
            obtain ⟨hqI, heq⟩ := mem_filter.mp (mem_coe.mp hq)
            have hq1 : q.1 = Fin.last K' := not_not.mp heq
            exact ⟨q.2, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hq1 ▸ hqI⟩),
              Prod.ext hq1.symm rfl⟩
        omega
      -- Decompose `Fin (K' + 1) → Inj` into `(Fin K' → Inj) × Inj`.
      let eSnoc : (Fin (K' + 1) → Inj) ≃ (Fin K' → Inj) × Inj :=
        { toFun := fun f => (fun r => f r.castSucc, f (Fin.last K'))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by
            funext r
            exact Fin.lastCases (by simp) (fun i => by simp) r
          right_inv := fun ⟨f, g⟩ => by
            ext r : 2
            · simp
            · simp }
      have hcond_iff (p : (Fin K' → Inj) × Inj) :
          I ⊆ injColl (eSnoc.symm p) ↔
            IPrev ⊆ injColl p.1 ∧
              ∀ t ∈ J, p.2.1 t ∈ univ.biUnion fun r : Fin K' => univ.image (p.1 r).1 := by
        constructor
        · intro hsub
          refine ⟨fun q hq => ?_, fun t ht => ?_⟩
          · have hmem := hsub (mem_filter.mp hq).2
            obtain ⟨r', hr', hval⟩ := (mem_filter.mp hmem).2
            have hr'_ne : r' ≠ Fin.last K' := by
              intro heq; rw [heq] at hr'
              exact not_lt_of_ge (Fin.le_last _) hr'
            refine mem_filter.mpr ⟨mem_univ q, ⟨r'.castPred hr'_ne, ?_, ?_⟩⟩
            · rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]; exact hr'
            · have hsymm : eSnoc.symm p = Fin.snoc p.1 p.2 := rfl
              rw [hsymm] at hval
              have hr'_eq : r' = (r'.castPred hr'_ne).castSucc :=
                (Fin.castSucc_castPred r' hr'_ne).symm
              rw [hr'_eq, Fin.snoc_castSucc, Fin.snoc_castSucc] at hval
              exact hval
          · have hmem := hsub (mem_filter.mp ht).2
            obtain ⟨r', hr', hval⟩ := (mem_filter.mp hmem).2
            have hr'_ne : r' ≠ Fin.last K' := ne_of_lt hr'
            refine mem_biUnion.mpr ⟨r'.castPred hr'_ne, mem_univ _, ?_⟩
            have hsymm : eSnoc.symm p = Fin.snoc p.1 p.2 := rfl
            rw [hsymm] at hval
            have hr'_eq : r' = (r'.castPred hr'_ne).castSucc :=
              (Fin.castSucc_castPred r' hr'_ne).symm
            rw [Fin.snoc_last, hr'_eq, Fin.snoc_castSucc] at hval
            exact hval
        · rintro ⟨hprev, hlast⟩ q hqI
          refine mem_filter.mpr ⟨mem_univ q, ?_⟩
          by_cases hq1 : q.1 = Fin.last K'
          · have htJ : q.2 ∈ J := mem_filter.mpr ⟨mem_univ _, hq1 ▸ hqI⟩
            obtain ⟨r', -, hr'⟩ := mem_biUnion.mp (hlast q.2 htJ)
            refine ⟨r'.castSucc, hq1 ▸ Fin.castSucc_lt_last r', ?_⟩
            simpa [eSnoc, hq1, Fin.snoc_last, Fin.snoc_castSucc] using hr'
          · have hqPrev : (q.1.castPred hq1, q.2) ∈ IPrev :=
              mem_filter.mpr ⟨mem_univ _, by simpa [Fin.castSucc_castPred] using hqI⟩
            obtain ⟨r', hr', hval⟩ := (mem_filter.mp (hprev hqPrev)).2
            refine ⟨r'.castSucc, ?_, ?_⟩
            · simpa [Fin.castSucc_castPred] using Fin.castSucc_lt_castSucc_iff.mpr hr'
            · have hsymm : eSnoc.symm p = Fin.snoc p.1 p.2 := rfl
              rw [hsymm]
              have hqeq : q.1 = (q.1.castPred hq1).castSucc := (Fin.castSucc_castPred q.1 hq1).symm
              rw [hqeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hval
      have hcard_eq :
          #{f : Fin (K' + 1) → Inj | I ⊆ injColl f} =
            ∑ fPrev ∈ univ.filter (fun fPrev : Fin K' → Inj => IPrev ⊆ injColl fPrev),
              #{g : Inj | ∀ t ∈ J,
                g.1 t ∈ univ.biUnion fun r : Fin K' => univ.image (fPrev r).1} := by
        have hbij : #{f : Fin (K' + 1) → Inj | I ⊆ injColl f} =
            #{p : (Fin K' → Inj) × Inj | I ⊆ injColl (eSnoc.symm p)} := by
          refine Finset.card_nbij eSnoc ?_ (fun _ _ _ _ h => eSnoc.injective h) ?_
          · intro f hf
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hf).2⟩)
          · intro p hp
            exact ⟨eSnoc.symm p, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩),
              eSnoc.apply_symm_apply p⟩
        rw [hbij]
        simp_rw [hcond_iff]
        rw [card_filter, Fintype.sum_prod_type]
        rw [sum_filter]
        refine sum_congr rfl fun fPrev _ => ?_
        by_cases hf : IPrev ⊆ injColl fPrev
        · simp only [hf, true_and, ↓reduceIte]
          rw [card_filter]
        · simp [hf]
      have hfiber_bound (fPrev : Fin K' → Inj) :
          (#{g : Inj | ∀ t ∈ J,
            g.1 t ∈ univ.biUnion fun r : Fin K' => univ.image (fPrev r).1} : ℝ) /
              (n.descFactorial m : ℝ) ≤
            ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #J := by
        set U := univ.biUnion fun r : Fin K' => univ.image (fPrev r).1
        have hU_le_mK : #U ≤ m * K' := by
          calc #U ≤ ∑ r : Fin K', #(univ.image (fPrev r).1) := card_biUnion_le
            _ = ∑ _r : Fin K', m := sum_congr rfl fun r _ => by
                rw [card_image_of_injective _ (fPrev r).2, card_univ, Fintype.card_fin]
            _ = m * K' := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        have hU_le_n : #U ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
        have hJ_le_m : #J ≤ m := (card_le_univ J).trans_eq (Fintype.card_fin m)
        have hJ_le_n : #J ≤ n := hJ_le_m.trans hm
        have hdesc_split : n.descFactorial m =
            n.descFactorial #J * (n - #J).descFactorial (m - #J) := by
          have hadd : ∀ b : ℕ, n.descFactorial (#J + b) =
              n.descFactorial #J * (n - #J).descFactorial b := by
            intro b
            induction b with
            | zero => simp
            | succ b ih =>
              rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
                Nat.sub_sub]
              ring
          simpa [Nat.add_sub_of_le hJ_le_m] using hadd (m - #J)
        have hdesc_pos : (0 : ℝ) < ((n - #J).descFactorial (m - #J) : ℝ) := by
          exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
        have hndesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) := by
          exact_mod_cast Nat.descFactorial_pos.mpr hm
        have h1 : (#{g : Inj | ∀ t ∈ J, g.1 t ∈ U} : ℝ) / (n.descFactorial m : ℝ) ≤
            ((#U).descFactorial #J : ℝ) / (n.descFactorial #J : ℝ) := by
          have hden_eq : (n.descFactorial m : ℝ) =
              (n.descFactorial #J : ℝ) * ((n - #J).descFactorial (m - #J) : ℝ) := by
            exact_mod_cast hdesc_split
          calc (#{g : Inj | ∀ t ∈ J, g.1 t ∈ U} : ℝ) / (n.descFactorial m : ℝ)
              ≤ (((#U).descFactorial #J : ℝ) * ((n - #J).descFactorial (m - #J) : ℝ)) /
                  ((n.descFactorial #J : ℝ) * ((n - #J).descFactorial (m - #J) : ℝ)) := by
                rw [hden_eq]
                gcongr
                exact_mod_cast card_inj_mapsTo_le J U
            _ = ((#U).descFactorial #J : ℝ) / (n.descFactorial #J : ℝ) :=
                mul_div_mul_right _ _ hdesc_pos.ne'
        have h2 := descFactorial_div_le_pow hU_le_n hJ_le_n
        have h3 : ((#U : ℝ) / (n : ℝ)) ^ #J ≤ ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #J := by
          gcongr
          have : (#U : ℝ) ≤ (m * K' : ℝ) := by exact_mod_cast hU_le_mK
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact h1.trans (h2.trans h3)
      have hndesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr hm
      rw [hcard_eq, pow_succ', ← div_div, Nat.cast_sum, sum_div]
      calc (∑ fPrev ∈ univ.filter (fun fPrev : Fin K' → Inj => IPrev ⊆ injColl fPrev),
              (#{g : Inj | ∀ t ∈ J,
                g.1 t ∈ univ.biUnion fun r : Fin K' => univ.image (fPrev r).1} : ℝ) /
                (n.descFactorial m : ℝ)) / (n.descFactorial m : ℝ) ^ K'
          ≤ (∑ _fPrev ∈ univ.filter (fun fPrev : Fin K' → Inj => IPrev ⊆ injColl fPrev),
              ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #J) / (n.descFactorial m : ℝ) ^ K' := by
            gcongr with fPrev _
            exact hfiber_bound fPrev
        _ = ((#{fPrev : Fin K' → Inj | IPrev ⊆ injColl fPrev} : ℝ) / (n.descFactorial m : ℝ) ^ K') *
              ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #J := by
            rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
        _ ≤ ((m * K' : ℝ) / (n : ℝ)) ^ #IPrev * ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #J := by
            gcongr; exact ih IPrev
        _ ≤ ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #IPrev * ((m * (K' + 1) : ℝ) / (n : ℝ)) ^ #J := by
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) m]
        _ = ((m * ((K' + 1 : ℕ) : ℝ)) / (n : ℝ)) ^ #I := by
            rw [← pow_add, hI_card]; push_cast; rfl
  -- Step 2: Convert from unordered `SizedSubset n m` to ordered `Inj` (exact `m!`-to-1 map).
  let toSub (g : Inj) : SizedSubset n m :=
    ⟨univ.image g.1, by rw [card_image_of_injective _ g.2, card_univ, Fintype.card_fin]⟩
  have hfiber_toSub (S : SizedSubset n m) : #{g : Inj | toSub g = S} = m.factorial := by
    let iso := S.1.orderIsoOfFin S.2
    have hbij : #{g : Inj | toSub g = S} = Fintype.card (Equiv.Perm (Fin m)) := by
      symm
      rw [← Finset.card_univ]
      refine Finset.card_nbij (fun σ : Equiv.Perm (Fin m) =>
        (⟨fun t => (iso (σ t)).1,
          Subtype.val_injective.comp (iso.injective.comp σ.injective)⟩ : Inj)) ?_ ?_ ?_
      · intro σ _
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, Subtype.ext ?_⟩)
        ext a
        simp only [toSub, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨t, ht⟩ => ht ▸ (iso (σ t)).2,
          fun ha => ⟨σ.symm (iso.symm ⟨a, ha⟩), by simp⟩⟩
      · intro σ₁ _ σ₂ _ h
        ext t
        have ht := congrFun (congrArg Subtype.val h) t
        exact congrArg Fin.val (iso.injective (Subtype.ext ht))
      · intro g hg
        have hgS : univ.image g.1 = S.1 := congrArg Subtype.val (mem_filter.mp (mem_coe.mp hg)).2
        have hmem (t : Fin m) : g.1 t ∈ S.1 := hgS ▸ mem_image_of_mem _ (mem_univ t)
        let fn : Fin m → Fin m := fun t => iso.symm ⟨g.1 t, hmem t⟩
        have hfn_inj : Function.Injective fn := fun t₁ t₂ h =>
          g.2 (congrArg Subtype.val (iso.symm.injective h))
        let σ : Equiv.Perm (Fin m) :=
          Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
        refine ⟨σ, mem_coe.mpr (mem_univ σ), Subtype.ext (funext fun t => ?_)⟩
        simp [σ, fn]
    rw [hbij, Fintype.card_perm, Fintype.card_fin]
  have hcard_ratio :
      (#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
          (Fintype.card (Fin K → SizedSubset n m) : ℝ) =
        (#{f : Fin K → Inj | #(univ.biUnion fun r => univ.image (f r).1) = m * K - i} : ℝ) /
          (n.descFactorial m : ℝ) ^ K := by
    have hnum : #{f : Fin K → Inj | #(univ.biUnion fun r => univ.image (f r).1) = m * K - i} =
        #{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} *
          (m.factorial) ^ K := by
      rw [card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin K → Inj => fun r => toSub (f r))
          (t := univ.filter fun S : Fin K → SizedSubset n m =>
            #(univ.biUnion fun r => (S r).1) = m * K - i)
          (fun f hf => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩)]
      have hfib (S : Fin K → SizedSubset n m)
          (hS : S ∈ univ.filter fun S : Fin K → SizedSubset n m =>
            #(univ.biUnion fun r => (S r).1) = m * K - i) :
          ∑ _f ∈ (univ.filter fun f : Fin K → Inj =>
              #(univ.biUnion fun r => univ.image (f r).1) = m * K - i).filter
              (fun f => (fun r => toSub (f r)) = S), 1 = (m.factorial) ^ K := by
        rw [sum_const, smul_eq_mul, mul_one]
        have hfilt : ((univ.filter fun f : Fin K → Inj =>
              #(univ.biUnion fun r => univ.image (f r).1) = m * K - i).filter
              (fun f => (fun r => toSub (f r)) = S)) =
            Fintype.piFinset fun r : Fin K => univ.filter fun g : Inj => toSub g = S r := by
          ext f
          simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
          exact ⟨fun ⟨_, h⟩ r => h r, fun h => ⟨by
            have hS' := (mem_filter.mp hS).2
            have heq : (fun r => univ.image (f r).1) = fun r => (S r).1 :=
              funext fun r => congrArg Subtype.val (h r)
            rwa [heq], h⟩⟩
        rw [hfilt, Fintype.card_piFinset]
        simp_rw [hfiber_toSub, prod_const, card_univ, Fintype.card_fin]
      rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
    have hden : (n.descFactorial m) ^ K =
        Fintype.card (Fin K → SizedSubset n m) * (m.factorial) ^ K := by
      rw [Fintype.card_fun, Fintype.card_fin, card_sizedSubset, ← mul_pow,
        mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hdenR : (n.descFactorial m : ℝ) ^ K =
        (Fintype.card (Fin K → SizedSubset n m) : ℝ) * (m.factorial : ℝ) ^ K := by
      exact_mod_cast hden
    have hfac_ne : ((m.factorial : ℝ) ^ K) ≠ 0 := by positivity
    rw [hnum, hdenR]
    push_cast
    exact (mul_div_mul_right _ _ hfac_ne).symm
  -- Step 3: Union bound over all `I` of size `i`.
  rw [hcard_ratio]
  have hsub_union :
      (univ.filter fun f : Fin K → Inj => #(univ.biUnion fun r => univ.image (f r).1) = m * K - i) ⊆
        (powersetCard i (univ : Finset (Fin K × Fin m))).biUnion
          fun I => univ.filter fun f : Fin K → Inj => I ⊆ injColl f := by
    intro f hf
    have hsum := card_biUnion_add_card_injColl f
    have heq := (mem_filter.mp hf).2
    have hcard_coll : #(injColl f) = i := by omega
    exact mem_biUnion.mpr ⟨injColl f, mem_powersetCard.mpr ⟨subset_univ _, hcard_coll⟩,
      mem_filter.mpr ⟨mem_univ f, subset_rfl⟩⟩
  have hcard_le :
      (#{f : Fin K → Inj | #(univ.biUnion fun r => univ.image (f r).1) = m * K - i} : ℝ) ≤
        ∑ I ∈ powersetCard i (univ : Finset (Fin K × Fin m)),
          (#{f : Fin K → Inj | I ⊆ injColl f} : ℝ) := by
    exact_mod_cast (card_le_card hsub_union).trans card_biUnion_le
  calc (#{f : Fin K → Inj | #(univ.biUnion fun r => univ.image (f r).1) = m * K - i} : ℝ) /
        (n.descFactorial m : ℝ) ^ K
      ≤ (∑ I ∈ powersetCard i (univ : Finset (Fin K × Fin m)),
          (#{f : Fin K → Inj | I ⊆ injColl f} : ℝ)) / (n.descFactorial m : ℝ) ^ K := by
        gcongr
    _ = ∑ I ∈ powersetCard i (univ : Finset (Fin K × Fin m)),
          (#{f : Fin K → Inj | I ⊆ injColl f} : ℝ) / (n.descFactorial m : ℝ) ^ K := sum_div _ _ _
    _ ≤ ∑ I ∈ powersetCard i (univ : Finset (Fin K × Fin m)),
          ((m * K : ℝ) / (n : ℝ)) ^ i := by
        refine sum_le_sum fun I hI => ?_
        have hIcard : #I = i := (mem_powersetCard.mp hI).2
        simpa [hIcard] using hfixed_I K I
    _ = ((m * K).choose i : ℝ) * ((m * K : ℝ) / (n : ℝ)) ^ i := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, mul_comm K m, nsmul_eq_mul]

/-! ### Multiparty pattern functions and Theorem 5.2 -/

/-- The `(k + 1)`-party function `H_α(x, y₁, ..., y_k) = h(x|_{α(y₁, ..., y_k)})`, where player `0`
holds `x ∈ {0, 1}^n` and players `1, ..., k` hold `y₁, ..., y_k ∈ {0, 1}^n`. -/
@[expose] def multipartyPatternFun {k m n : ℕ}
    (α : (Fin k → BitString n) → SizedSubset n m) (h : BitString m → Bool) :
    (Fin (k + 1) → BitString n) → Bool :=
  fun input => h (restrictSubset (input 0) (α fun j => input j.succ))

theorem multipartyPatternFun_apply {k m n : ℕ}
    (α : (Fin k → BitString n) → SizedSubset n m) (h : BitString m → Bool)
    (input : Fin (k + 1) → BitString n) :
    multipartyPatternFun α h input = h (restrictSubset (input 0) (α fun j => input j.succ)) := rfl

/-- The `(k + 1)`-party distribution
`P_α(x, y₁, ..., y_k) = 2 ^ (-(k + 1) n + m) * μ(x|_{α(y)})`. -/
noncomputable def multipartyPatternDist {k m n : ℕ}
    (α : (Fin k → BitString n) → SizedSubset n m) (μ : PMF (BitString m)) (hm : m ≤ n) :
    PMF (Fin (k + 1) → BitString n) := by
  have hsum : ∑ input : Fin (k + 1) → BitString n,
      ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
        (μ (restrictSubset (input 0) (α fun j => input j.succ))).toReal) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    have hreal : ∑ input : Fin (k + 1) → BitString n,
        (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
          (μ (restrictSubset (input 0) (α fun j => input j.succ))).toReal = 1 := by
      let e := Fin.consEquiv (fun _ : Fin (k + 1) => BitString n)
      have hrew : (∑ input : Fin (k + 1) → BitString n,
            (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
              (μ (restrictSubset (input 0) (α fun j => input j.succ))).toReal) =
          ∑ p : BitString n × (Fin k → BitString n),
            (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) * (μ (restrictSubset p.1 (α p.2))).toReal :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      rw [hrew, Fintype.sum_prod_type_right]
      have hinner (y : Fin k → BitString n) :
          ∑ x : BitString n, (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
              (μ (restrictSubset x (α y))).toReal = (2 : ℝ) ^ (-(k * n : ℤ)) := by
        rw [← Finset.mul_sum, sum_restrictSubset (α y) (fun z => (μ z).toReal),
          Cslib.Probability.PMF.sum_toReal μ, mul_one, ← zpow_natCast (2 : ℝ),
          ← zpow_add₀ two_ne_zero]
        congr 1
        push_cast [Nat.cast_sub hm]
        ring
      simp_rw [hinner]
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_bitString, ← pow_mul,
        mul_comm n k, nsmul_eq_mul]
      push_cast
      rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
      simp
    rw [hreal, ENNReal.ofReal_one]
  exact PMF.ofFintype _ hsum

/-- Pointwise probability mass of `multipartyPatternDist` as a real number. -/
theorem multipartyPatternDist_toReal {k m n : ℕ}
    (α : (Fin k → BitString n) → SizedSubset n m) (μ : PMF (BitString m)) (hm : m ≤ n)
    (input : Fin (k + 1) → BitString n) :
    (multipartyPatternDist α μ hm input).toReal =
      (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
        (μ (restrictSubset (input 0) (α fun j => input j.succ))).toReal := by
  unfold multipartyPatternDist
  rw [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Joint probability `P_α(F_α⁻¹(bF) ∩ H_α⁻¹(bH))` equals the base probability
`μ(f⁻¹(bF) ∩ h⁻¹(bH))`. -/
theorem jointProb_multipartyPattern {k m n : ℕ}
    (α : (Fin k → BitString n) → SizedSubset n m) (f h : BitString m → Bool)
    (μ : PMF (BitString m)) (hm : m ≤ n) (bF bH : Bool) :
    jointProb (multipartyPatternDist α μ hm)
        (multipartyPatternFun α f) (multipartyPatternFun α h) bF bH =
      ∑ z : BitString m with f z = bF ∧ h z = bH, (μ z).toReal := by
  classical
  rw [jointProb_eq_sum, sum_filter]
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => BitString n)
  rw [Fintype.sum_equiv e.symm _ (fun p : BitString n × (Fin k → BitString n) =>
    if f (restrictSubset p.1 (α p.2)) = bF ∧ h (restrictSubset p.1 (α p.2)) = bH then
      (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) * (μ (restrictSubset p.1 (α p.2))).toReal
    else 0) (fun input => by
      simp only [e, Fin.consEquiv_symm_apply, multipartyPatternFun, multipartyPatternDist_toReal]
      rfl)]
  rw [Fintype.sum_prod_type_right]
  have hinner (y : Fin k → BitString n) :
      ∑ x : BitString n,
          (if f (restrictSubset x (α y)) = bF ∧ h (restrictSubset x (α y)) = bH then
            (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) * (μ (restrictSubset x (α y))).toReal
          else 0) =
        (2 : ℝ) ^ (-(k * n : ℤ)) * ∑ z : BitString m with f z = bF ∧ h z = bH, (μ z).toReal := by
    have hrew : ∑ x : BitString n,
        (if f (restrictSubset x (α y)) = bF ∧ h (restrictSubset x (α y)) = bH then
          (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) * (μ (restrictSubset x (α y))).toReal
        else 0) =
      (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
        ∑ x : BitString n,
          (if f (restrictSubset x (α y)) = bF ∧ h (restrictSubset x (α y)) = bH then
            (μ (restrictSubset x (α y))).toReal else 0) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew, sum_restrictSubset (α y)
      (fun z => if f z = bF ∧ h z = bH then (μ z).toReal else 0), ← sum_filter, ← mul_assoc,
      ← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [Nat.cast_sub hm]
    ring
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_bitString, ← pow_mul,
    mul_comm n k, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
  simp

/-- **Theorem 5.2** (David–Pitassi; `paper.md:408-448`): assuming `m < n` and
`n ≥ 16 e m² 2^k`, for a uniformly random `α : ({0, 1}^n)^k → binom([n], m)`,
`𝔼_α [disc_{P_α}(H_α) ^ (2^k)] ≤ 2 ^ (-n / 2) + 2 ^ (-d * 2^k + 1)`. -/
theorem theorem_5_2 {k m n d : ℕ} (hm : m < n)
    (hcond : 16 * Real.exp 1 * (m : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ (n : ℝ))
    (ψ : BitString m → ℝ) (h : BitString m → Bool) (μ : PMF (BitString m))
    (hψ_norm : ∑ z : BitString m, |ψ z| = 1)
    (hψ_eq : ∀ z, ψ z = signVal (h z) * (μ z).toReal)
    (hfour : ∀ S : Finset (Fin m), #S < d → fourierCoeff ψ S = 0) :
    𝔼 α : (Fin k → BitString n) → SizedSubset n m,
        NOF.discrepancy (multipartyPatternDist α μ hm.le) (multipartyPatternFun α h) ^ (2 ^ k) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
  classical
  have : Nonempty (SizedSubset n m) :=
    let ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (n := m) (s := (univ : Finset (Fin n)))
      (by simpa using hm.le)
    ⟨⟨S, hS⟩⟩
  -- Handle `d = 0` immediately since `disc ≤ 1 < 2 = 2^1`.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (Finset.expect_le univ_nonempty fun α _ =>
      pow_le_one₀ NOF.discrepancy_nonneg NOF.discrepancy_le_one).trans ?_
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
    norm_num
    linarith
  -- From `1 ≤ d` and `∑ |ψ| = 1`, we have `1 ≤ m`.
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    have h0 := hfour ∅ (by simp; omega)
    rw [fourierCoeff_eq_sum, Fintype.sum_unique, chi_empty, mul_one,
      Fintype.card_fin, pow_zero, div_one] at h0
    rw [Fintype.sum_unique, h0, abs_zero] at hψ_norm
    norm_num at hψ_norm
  -- Step 1: For every `α`, Theorem 3.1 gives `disc_{P_α}(H_α)^(2^k) ≤ 2^(m * 2^k) * 𝔼_{y0, y1}
  -- |Γ(α, y0, y1)|`.
  let combY (y0 y1 : Fin k → BitString n) (z : BitString k) : Fin k → BitString n :=
    fun j => if z j then y1 j else y0 j
  let Γ (α : (Fin k → BitString n) → SizedSubset n m) (y0 y1 : Fin k → BitString n) : ℝ :=
    𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (α (combY y0 y1 z)))
  have hdisc_le (α : (Fin k → BitString n) → SizedSubset n m) :
      NOF.discrepancy (multipartyPatternDist α μ hm.le) (multipartyPatternFun α h) ^ (2 ^ k) ≤
        (2 : ℝ) ^ (m * 2 ^ k) * 𝔼 y0 : Fin k → BitString n, 𝔼 y1 : Fin k → BitString n,
          |Γ α y0 y1| := by
    have h31 := theorem_3_1 (0 : Fin (k + 1)) (multipartyPatternFun α h)
      (multipartyPatternDist α μ hm.le)
    rw [Fintype.card_fin, Nat.add_sub_cancel] at h31
    have hcard_tot : (Fintype.card (Fin (k + 1) → BitString n) : ℝ) =
        (2 : ℝ) ^ ((k + 1) * n) := by
      rw [Fintype.card_fun, Fintype.card_fin, card_bitString, ← pow_mul, mul_comm]
      push_cast; rfl
    rw [hcard_tot, div_pow, div_le_iff₀ (by positivity)] at h31
    -- Identify the subset family `(univ.erase 0).powerset` with `BitString k`.
    let ePow : BitString k ≃ ((univ : Finset (Fin (k + 1))).erase 0).powerset :=
      { toFun := fun z => ⟨(univ.filter fun j : Fin k => z j = true).map
            ⟨Fin.succ, Fin.succ_injective k⟩,
          mem_powerset.mpr fun a ha => by
            obtain ⟨j, _, rfl⟩ := mem_map.mp ha
            exact mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_univ _⟩⟩
        invFun := fun S j => decide (j.succ ∈ S.1)
        left_inv := fun z => by
          funext j
          simp
        right_inv := fun S => by
          apply Subtype.ext
          ext a
          simp only [mem_map, mem_filter, mem_univ, true_and, decide_eq_true_eq,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro ha
            have ha0 : a ≠ 0 := (mem_erase.mp (mem_powerset.mp S.2 ha)).1
            refine ⟨a.pred ha0, ?_, Fin.succ_pred a ha0⟩
            simpa [Fin.succ_pred] using ha }
    have hfactor (a b : Fin (k + 1) → BitString n) :
        |𝔼 x : BitString n, ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
            (signVal (multipartyPatternFun α h (Function.update (S.piecewise b a) 0 x)) *
              (multipartyPatternDist α μ hm.le (Function.update (S.piecewise b a) 0 x)).toReal)| *
          ((2 : ℝ) ^ ((k + 1) * n)) ^ (2 ^ k) =
        (2 : ℝ) ^ (m * 2 ^ k) * |Γ α (fun j => a j.succ) (fun j => b j.succ)| := by
      have hprod (x : BitString n) :
          ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
              (signVal (multipartyPatternFun α h (Function.update (S.piecewise b a) 0 x)) *
                (multipartyPatternDist α μ hm.le (Function.update (S.piecewise b a) 0 x)).toReal) =
            ((2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ))) ^ (2 ^ k) *
              ∏ z : BitString k, ψ (restrictSubset x (α (combY (fun j => a j.succ)
                (fun j => b j.succ) z))) := by
        rw [← Finset.prod_coe_sort, ← Fintype.prod_equiv ePow
          (fun z : BitString k =>
            signVal (multipartyPatternFun α h (Function.update ((ePow z).1.piecewise b a) 0 x)) *
              (multipartyPatternDist α μ hm.le
                (Function.update ((ePow z).1.piecewise b a) 0 x)).toReal)
          _ (fun _ => rfl)]
        have hterm (z : BitString k) :
            signVal (multipartyPatternFun α h (Function.update ((ePow z).1.piecewise b a) 0 x)) *
                (multipartyPatternDist α μ hm.le
                  (Function.update ((ePow z).1.piecewise b a) 0 x)).toReal =
              (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) *
                ψ (restrictSubset x (α (combY (fun j => a j.succ) (fun j => b j.succ) z))) := by
          have hy : (fun j : Fin k => Function.update ((ePow z).1.piecewise b a) 0 x j.succ) =
              combY (fun j => a j.succ) (fun j => b j.succ) z := by
            funext j
            rw [Function.update_of_ne (Fin.succ_ne_zero j)]
            by_cases hzj : z j = true
            · have hmem : j.succ ∈ (ePow z).1 := by simp [ePow, hzj]
              simp [Finset.piecewise_eq_of_mem _ _ _ hmem, combY, hzj]
            · have hnot : j.succ ∉ (ePow z).1 := by simp [ePow, hzj]
              simp [Finset.piecewise_eq_of_notMem _ _ _ hnot, combY, hzj]
          rw [multipartyPatternFun, multipartyPatternDist_toReal, Function.update_self, hy, hψ_eq]
          ring
        simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, card_bitString]
      have hpow0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ))) ^ (2 ^ k) := by positivity
      simp_rw [hprod, ← Finset.mul_expect, abs_mul, abs_of_nonneg hpow0]
      rw [mul_right_comm, ← mul_pow]
      have hbase : (2 : ℝ) ^ (-((k + 1) * n : ℤ) + (m : ℤ)) * (2 : ℝ) ^ ((k + 1) * n) =
          (2 : ℝ) ^ m := by
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]; simp
      rw [hbase, ← pow_mul]
    have heq : (𝔼 a : Fin (k + 1) → BitString n, 𝔼 b : Fin (k + 1) → BitString n,
          |𝔼 x : BitString n, ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
            (signVal (multipartyPatternFun α h (Function.update (S.piecewise b a) 0 x)) *
              (multipartyPatternDist α μ hm.le (Function.update (S.piecewise b a) 0 x)).toReal)|) *
          ((2 : ℝ) ^ ((k + 1) * n)) ^ (2 ^ k) =
        (2 : ℝ) ^ (m * 2 ^ k) * 𝔼 y0 : Fin k → BitString n, 𝔼 y1 : Fin k → BitString n,
          |Γ α y0 y1| := by
      rw [Finset.expect_mul]
      simp_rw [Finset.expect_mul, hfactor, ← Finset.mul_expect]
      congr 1
      let e := Fin.consEquiv (fun _ : Fin (k + 1) => BitString n)
      have hrew1 : (𝔼 a : Fin (k + 1) → BitString n, 𝔼 b : Fin (k + 1) → BitString n,
            |Γ α (fun j => a j.succ) (fun j => b j.succ)|) =
          𝔼 p : BitString n × (Fin k → BitString n), 𝔼 b : Fin (k + 1) → BitString n,
            |Γ α p.2 (fun j => b j.succ)| :=
        Fintype.expect_equiv e.symm _ _ (fun _ => rfl)
      rw [hrew1, Fintype.expect_prod_type]
      dsimp only
      rw [Finset.expect_const univ_nonempty]
      refine Finset.expect_congr rfl fun y0 _ => ?_
      have hrew2 : (𝔼 b : Fin (k + 1) → BitString n, |Γ α y0 (fun j => b j.succ)|) =
          𝔼 q : BitString n × (Fin k → BitString n), |Γ α y0 q.2| :=
        Fintype.expect_equiv e.symm _ _ (fun _ => rfl)
      rw [hrew2, Fintype.expect_prod_type]
      dsimp only
      rw [Finset.expect_const univ_nonempty]
    exact h31.trans_eq heq
  -- Step 2: Average over `α`, swap expectations, and split into good vs bad pairs `(y0, y1)`.
  let isGood (p : (Fin k → BitString n) × (Fin k → BitString n)) : Prop :=
    ∀ j : Fin k, p.1 j ≠ p.2 j
  have hbad_prob : (#{p : (Fin k → BitString n) × (Fin k → BitString n) | ¬isGood p} : ℝ) /
      (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
    have hsub : (univ.filter fun p : (Fin k → BitString n) × (Fin k → BitString n) => ¬isGood p) ⊆
        univ.biUnion fun j : Fin k =>
          univ.filter fun p : (Fin k → BitString n) × (Fin k → BitString n) => p.1 j = p.2 j := by
      intro p hp
      have hne := (mem_filter.mp hp).2
      simp only [isGood, not_forall, not_not] at hne
      obtain ⟨j, hj⟩ := hne
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ p, hj⟩⟩
    have hcard_j (j : Fin k) :
        #{p : (Fin k → BitString n) × (Fin k → BitString n) | p.1 j = p.2 j} * 2 ^ n =
          Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) := by
      let e : {p : (Fin k → BitString n) × (Fin k → BitString n) // p.1 j = p.2 j} × BitString n ≃
          (Fin k → BitString n) × (Fin k → BitString n) :=
        { toFun := fun q => (q.1.1.1, Function.update q.1.1.2 j (q.1.1.2 j + q.2))
          invFun := fun p => (⟨(p.1, Function.update p.2 j (p.1 j)), by simp⟩, p.1 j + p.2 j)
          left_inv := fun ⟨⟨⟨y0, y1⟩, hEq⟩, d⟩ => by
            refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
            · funext i
              by_cases hi : i = j
              · subst hi; simp only [Function.update_self]; exact hEq
              · simp [hi]
            · dsimp only
              rw [Function.update_self, show y0 j = y1 j from hEq]
              funext t; simp only [Pi.add_apply]; cases y1 j t <;> cases d t <;> rfl
          right_inv := fun ⟨y0, y1⟩ => by
            refine Prod.ext rfl ?_
            funext i
            by_cases hi : i = j
            · subst hi
              simp only [Function.update_self]
              funext t; simp only [Pi.add_apply]; cases y0 i t <;> cases y1 i t <;> rfl
            · simp [hi] }
      have := Fintype.card_congr e
      simpa [Fintype.card_prod, Fintype.card_subtype] using this
    have hcard_le :
        (#{p : (Fin k → BitString n) × (Fin k → BitString n) | ¬isGood p} : ℝ) ≤
          (k : ℝ) * (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) /
            (2 : ℝ) ^ n := by
      calc (#{p : (Fin k → BitString n) × (Fin k → BitString n) | ¬isGood p} : ℝ)
          ≤ ∑ j : Fin k, (#{p : (Fin k → BitString n) × (Fin k →
            BitString n) | p.1 j = p.2 j} : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        _ = ∑ _j : Fin k, (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) /
              (2 : ℝ) ^ n := sum_congr rfl fun j _ => by
            rw [eq_div_iff (by positivity)]
            exact_mod_cast hcard_j j
        _ = (k : ℝ) * (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) /
              (2 : ℝ) ^ n := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    have htot_pos : (0 : ℝ) < Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) := by
      positivity
    rw [div_le_iff₀ htot_pos, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    calc (#{p : (Fin k → BitString n) × (Fin k → BitString n) | ¬isGood p} : ℝ)
        ≤ (k : ℝ) * (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) /
            (2 : ℝ) ^ n := hcard_le
      _ = (k : ℝ) / (2 : ℝ) ^ n *
            (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) := by ring
  -- Bound on every bad pair: `2^(m * 2^k) * |Γ α y0 y1| ≤ 2^(m * 2^k - m)`.
  have hbad_val (α : (Fin k → BitString n) → SizedSubset n m) (y0 y1 : Fin k → BitString n) :
      (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1| ≤ (2 : ℝ) ^ (m * 2 ^ k - m) := by
    have h54 := claim_5_4 (fun z => α (combY y0 y1 z)) hψ_norm
    have hcard_ge_m : m ≤ #(univ.biUnion fun z : BitString k => (α (combY y0 y1 z)).1) := by
      have h0 : (α (combY y0 y1 (0 : BitString k))).1 ⊆
          univ.biUnion fun z : BitString k => (α (combY y0 y1 z)).1 :=
        subset_biUnion_of_mem (fun z : BitString k => (α (combY y0 y1 z)).1)
          (mem_univ (0 : BitString k))
      calc m = #(α (combY y0 y1 (0 : BitString k))).1 := (α (combY y0 y1 (0 : BitString k))).2.symm
        _ ≤ _ := card_le_card h0
    have hm_le : m ≤ m * 2 ^ k := Nat.le_mul_of_pos_right m (Nat.two_pow_pos k)
    calc (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1|
        ≤ (2 : ℝ) ^ (m * 2 ^ k) *
            (2 : ℝ) ^ (-(#(univ.biUnion fun z : BitString k => (α (combY y0 y1 z)).1) : ℤ)) :=
          mul_le_mul_of_nonneg_left h54 (by positivity)
      _ ≤ (2 : ℝ) ^ (m * 2 ^ k) * (2 : ℝ) ^ (-(m : ℤ)) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity)
      _ = (2 : ℝ) ^ (m * 2 ^ k - m) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ)]
          congr 1; omega
  -- Bound on bad contribution: `k * 2^(-n) * 2^(m * 2^k - m) ≤ 2^(-n / 2)`.
  have hbad_contrib : (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (m * 2 ^ k - m) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [CharP.cast_eq_zero, zero_mul]
      positivity
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h32 : 32 * ((m : ℝ) * (2 : ℝ) ^ k) ≤ (n : ℝ) := by
      have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h1 : 32 * ((m : ℝ) * (2 : ℝ) ^ k) ≤ 16 * Real.exp 1 * (m : ℝ) ^ 2 * (2 : ℝ) ^ k := by
        have hstep1 : 32 * (m : ℝ) ≤ 16 * Real.exp 1 * (m : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact h1.trans hcond
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have hpow_le_n : (2 : ℝ) ^ k ≤ (n : ℝ) / 32 := by nlinarith
    have hk_le_rpow : (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 8) := by
      calc (k : ℝ) ≤ (2 : ℝ) ^ k := hk_le_pow
        _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by have : (k : ℝ) ≤ (n : ℝ) / 32 := hk_le_pow.trans hpow_le_n; linarith)
    have hm2k_le : ((m * 2 ^ k - m : ℕ) : ℝ) ≤ (n : ℝ) / 8 := by
      have h1 : ((m * 2 ^ k - m : ℕ) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sub_le (m * 2 ^ k) m
      linarith
    calc (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (m * 2 ^ k - m)
        = (k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((m * 2 ^ k - m : ℕ) : ℝ) := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_natCast, zpow_neg,
            zpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 8) * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk_le_rpow (by positivity))
            (Real.rpow_le_rpow_of_exponent_le one_le_two hm2k_le) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) / 8 + -(n : ℝ) + (n : ℝ) / 8) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          linarith [Nat.cast_nonneg (α := ℝ) n]
  -- Step 3: On every good pair `(y0, y1)`, the `2^k` tuples `combY y0 y1 z` are distinct, so
  -- `z ↦ α(combY y0 y1 z)` is uniform on `BitString k → SizedSubset n m`.
  have hgood_bound (y0 y1 : Fin k → BitString n) (hgood : isGood (y0, y1)) :
      𝔼 α : (Fin k → BitString n) → SizedSubset n m, (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1| ≤
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
    have hinj : Function.Injective (combY y0 y1) := by
      intro z₁ z₂ hEq
      funext j
      have hj := congrFun hEq j
      simp only [combY] at hj
      cases hz₁ : z₁ j <;> cases hz₂ : z₂ j <;> simp_all [hgood j, (hgood j).symm]
    -- Use `isKWiseIndependentHash_id` to replace `𝔼_α` by `𝔼_{S : BitString k → SizedSubset n m}`.
    set T : Finset (Fin k → BitString n) := univ.image (combY y0 y1)
    have hT_card : #T = 2 ^ k := by
      rw [card_image_of_injective _ hinj, card_univ, card_bitString]
    let eT : BitString k ≃ T := Equiv.ofBijective
      (fun z => ⟨combY y0 y1 z, mem_image_of_mem _ (mem_univ z)⟩)
      ⟨fun z₁ z₂ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨z, -, rfl⟩ := mem_image.mp hy; exact ⟨z, rfl⟩⟩
    have hexp_unif :
        𝔼 α : (Fin k → BitString n) → SizedSubset n m, (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1| =
          𝔼 S : BitString k → SizedSubset n m,
            (2 : ℝ) ^ (m * 2 ^ k) * |𝔼 x : BitString n, ∏ z : BitString k,
              ψ (restrictSubset x (S z))| := by
      have hid := (isKWiseIndependentHash_id (X := Fin k → BitString n)
        (Y := SizedSubset n m) (2 ^ k)).expect_restrict (𝕜 := ℝ) (T := T) hT_card.le
        (fun g : T → SizedSubset n m =>
          (2 : ℝ) ^ (m * 2 ^ k) * |𝔼 x : BitString n, ∏ z : BitString k,
            ψ (restrictSubset x (g (eT z)))|)
      have hlhs : (𝔼 α : (Fin k → BitString n) → SizedSubset n m,
          (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1|) =
          𝔼 α : (Fin k → BitString n) → SizedSubset n m,
            (2 : ℝ) ^ (m * 2 ^ k) *
              |𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (T.restrict α (eT z)))| :=
                rfl
      simp only [id_eq] at hid
      rw [hlhs, hid]
      exact Fintype.expect_equiv (Equiv.arrowCongr eT.symm (Equiv.refl (SizedSubset n m))) _ _
        fun g => by simp [Equiv.arrowCongr]
    rw [hexp_unif]
    -- Special case `k = 0`: `2^0 = 1`, `d ≥ 1`, so Claim 5.3 kills every term (`|⋃| = m`, `2m > 2m
    -- - d`).
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 (S : BitString 0 → SizedSubset n m) :
          𝔼 x : BitString n, ∏ z : BitString 0, ψ (restrictSubset x (S z)) = 0 := by
        apply claim_5_3 S hfour
        have hunion : (univ.biUnion fun z : BitString 0 => (S z).1) = (S Fin.elim0).1 := by
          ext a; simp [Subsingleton.elim _ Fin.elim0]
        rw [hunion, (S Fin.elim0).2]; omega
      simp_rw [h0, abs_zero, mul_zero, Finset.expect_const univ_nonempty]
      positivity
    -- General case `k ≥ 1`: let `K = 2^k`, `i₀ = d * 2^(k-1)`, sum over `i ∈ Icc i₀ (m * K)`.
    set K : ℕ := 2 ^ k
    have hK_even : 2 * 2 ^ (k - 1) = K := by
      rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    set i₀ : ℕ := d * 2 ^ (k - 1)
    have hi₀_pos : 1 ≤ i₀ := Nat.mul_pos hd (Nat.two_pow_pos (k - 1))
    have h2i₀ : 2 * i₀ = d * K := by
      calc 2 * i₀ = d * (2 * 2 ^ (k - 1)) := by ring
        _ = d * K := by rw [hK_even]
    -- Pointwise bound via Claim 5.3 and Claim 5.4.
    have hpt_S (S : BitString k → SizedSubset n m) :
        (2 : ℝ) ^ (m * K) * |𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (S z))| ≤
          if i₀ ≤ m * K - #(univ.biUnion fun z => (S z).1) then
            (2 : ℝ) ^ (m * K - #(univ.biUnion fun z => (S z).1))
          else 0 := by
      have hunion_le : #(univ.biUnion fun z : BitString k => (S z).1) ≤ m * K := by
        calc #(univ.biUnion fun z : BitString k => (S z).1)
            ≤ ∑ z : BitString k, #(S z).1 := card_biUnion_le
          _ = ∑ _z : BitString k, m := sum_congr rfl fun z _ => (S z).2
          _ = m * K := by rw [sum_const, card_univ, card_bitString, smul_eq_mul, mul_comm]
      split_ifs with hi
      · have h54 := claim_5_4 S hψ_norm
        calc (2 : ℝ) ^ (m * K) * |𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (S z))|
            ≤ (2 : ℝ) ^ (m * K) * (2 : ℝ) ^ (-(#(univ.biUnion fun z => (S z).1) : ℤ)) :=
              mul_le_mul_of_nonneg_left h54 (by positivity)
          _ = (2 : ℝ) ^ (m * K - #(univ.biUnion fun z => (S z).1)) := by
              rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ)]
              congr 1; omega
      · push Not at hi
        have h2mK : 2 * m * 2 ^ k = 2 * (m * K) := by simp only [K]; ring
        have hdK : d * 2 ^ k = 2 * i₀ := h2i₀.symm
        have hpos : 1 ≤ #(univ.biUnion fun z : BitString k => (S z).1) := by
          have hsub0 : (S (0 : BitString k)).1 ⊆ univ.biUnion fun z : BitString k => (S z).1 :=
            subset_biUnion_of_mem (fun z : BitString k => (S z).1) (mem_univ (0 : BitString k))
          have hge : m ≤ #(univ.biUnion fun z : BitString k => (S z).1) :=
            (S (0 : BitString k)).2.symm.trans_le (card_le_card hsub0)
          omega
        have hlt : 2 * m * 2 ^ k - d * 2 ^ k < 2 * #(univ.biUnion fun z => (S z).1) := by
          rw [h2mK, hdK]
          omega
        have h0 := claim_5_3 S hfour hlt
        rw [h0, abs_zero, mul_zero]
    -- Re-index `BitString k` as `Fin K` and apply `prob_card_biUnion_sizedSubset_eq_le`.
    let eK : BitString k ≃ Fin K :=
      (Fintype.equivFin (BitString k)).trans (finCongr (card_bitString k))
    have hreidx :
        𝔼 S : BitString k → SizedSubset n m,
            (if i₀ ≤ m * K - #(univ.biUnion fun z => (S z).1) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun z => (S z).1)) else 0) =
          𝔼 S : Fin K → SizedSubset n m,
            (if i₀ ≤ m * K - #(univ.biUnion fun r => (S r).1) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun r => (S r).1)) else 0) := by
      refine Fintype.expect_equiv (Equiv.arrowCongr eK (Equiv.refl (SizedSubset n m))) _ _
        fun S => ?_
      have hbi : (univ.biUnion fun z : BitString k => (S z).1) =
          univ.biUnion fun r : Fin K => (S (eK.symm r)).1 := by
        ext a
        simp only [mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨z, hz⟩ => ⟨eK z, by simpa using hz⟩, fun ⟨r, hr⟩ => ⟨eK.symm r, hr⟩⟩
      change (if i₀ ≤ m * K - #(univ.biUnion fun z => (S z).1) then
          (2 : ℝ) ^ (m * K - #(univ.biUnion fun z => (S z).1)) else 0) =
        (if i₀ ≤ m * K - #(univ.biUnion fun r => (S (eK.symm r)).1) then
          (2 : ℝ) ^ (m * K - #(univ.biUnion fun r => (S (eK.symm r)).1)) else 0)
      rw [hbi]
    have hfib_sum :
        𝔼 S : Fin K → SizedSubset n m,
            (if i₀ ≤ m * K - #(univ.biUnion fun r => (S r).1) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun r => (S r).1)) else 0) =
          ∑ i ∈ Icc i₀ (m * K),
            (2 : ℝ) ^ i *
              ((#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
                (Fintype.card (Fin K → SizedSubset n m) : ℝ)) := by
      rw [Fintype.expect_eq_sum_div_card,
        ← Finset.sum_fiberwise_of_maps_to
          (g := fun S : Fin K → SizedSubset n m => m * K - #(univ.biUnion fun r => (S r).1))
          (t := range (m * K + 1)) (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))]
      rw [sum_div]
      have hfilt : ∑ i ∈ range (m * K + 1),
            (∑ S ∈ univ.filter (fun S : Fin K → SizedSubset n m =>
              m * K - #(univ.biUnion fun r => (S r).1) = i),
              if i₀ ≤ m * K - #(univ.biUnion fun r => (S r).1) then
                (2 : ℝ) ^ (m * K - #(univ.biUnion fun r => (S r).1)) else 0) /
              (Fintype.card (Fin K → SizedSubset n m) : ℝ) =
          ∑ i ∈ (range (m * K + 1)).filter (fun i => i₀ ≤ i),
            (2 : ℝ) ^ i *
              ((#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
                (Fintype.card (Fin K → SizedSubset n m) : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun i hi_r => ?_
        have hi_le : i ≤ m * K := Nat.lt_succ_iff.mp (mem_range.mp hi_r)
        by_cases hdi : i₀ ≤ i
        · simp only [hdi, ↓reduceIte]
          have hset_eq : (univ.filter fun S : Fin K → SizedSubset n m =>
                m * K - #(univ.biUnion fun r => (S r).1) = i) =
              univ.filter fun S : Fin K → SizedSubset n m =>
                #(univ.biUnion fun r => (S r).1) = m * K - i := by
            ext S
            simp only [mem_filter, mem_univ, true_and]
            have hle : #(univ.biUnion fun r : Fin K => (S r).1) ≤ m * K := by
              calc #(univ.biUnion fun r : Fin K => (S r).1)
                  ≤ ∑ r : Fin K, #(S r).1 := card_biUnion_le
                _ = ∑ _r : Fin K, m := sum_congr rfl fun r _ => (S r).2
                _ = m * K := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
            omega
          have hcongr : ∑ S ∈ univ.filter (fun S : Fin K → SizedSubset n m =>
              m * K - #(univ.biUnion fun r => (S r).1) = i),
              (if i₀ ≤ m * K - #(univ.biUnion fun r => (S r).1) then
                (2 : ℝ) ^ (m * K - #(univ.biUnion fun r => (S r).1)) else 0) =
              (#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) *
                (2 : ℝ) ^ i := by
            calc _ = ∑ _S ∈ univ.filter (fun S : Fin K → SizedSubset n m =>
                  m * K - #(univ.biUnion fun r => (S r).1) = i), (2 : ℝ) ^ i :=
                  sum_congr rfl fun S hS => by simp [(mem_filter.mp hS).2, hdi]
              _ = _ := by rw [sum_const, hset_eq, nsmul_eq_mul]
          rw [hcongr]
          ring
        · simp only [hdi, ↓reduceIte]
          have h0 : ∑ S ∈ univ.filter (fun S : Fin K → SizedSubset n m =>
              m * K - #(univ.biUnion fun r => (S r).1) = i),
              (if i₀ ≤ m * K - #(univ.biUnion fun r => (S r).1) then
                (2 : ℝ) ^ (m * K - #(univ.biUnion fun r => (S r).1)) else 0) = 0 :=
            sum_eq_zero fun S hS => by rw [(mem_filter.mp hS).2]; simp [hdi]
          rw [h0, zero_div]
      have hIcc : (range (m * K + 1)).filter (fun i => i₀ ≤ i) = Icc i₀ (m * K) := by
        ext i; simp [and_comm]
      rw [hfilt, hIcc]
    have hterm_le (i : ℕ) (hi : i ∈ Icc i₀ (m * K)) :
        (2 : ℝ) ^ i *
            ((#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
              (Fintype.card (Fin K → SizedSubset n m) : ℝ)) ≤
          (1 / 4 : ℝ) ^ i := by
      obtain ⟨hi_ge, hi_le⟩ := mem_Icc.mp hi
      have hi1 : 1 ≤ i := hi₀_pos.trans hi_ge
      have hprob := prob_card_biUnion_sizedSubset_eq_le (K := K) hm.le hi_le
      have hcho := choose_le_exp_mul_div_pow (m * K) hi1
      have hratio : 2 * (Real.exp 1 * (m * K : ℝ) / (i : ℝ)) * ((m * K : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
        have h2i_ge : (K : ℝ) ≤ 2 * (i : ℝ) := by
          have : K ≤ d * K := Nat.le_mul_of_pos_left K hd
          have : K ≤ 2 * i := by omega
          exact_mod_cast this
        rw [show 2 * (Real.exp 1 * (m * K : ℝ) / (i : ℝ)) * ((m * K : ℝ) / (n : ℝ)) =
          (4 * Real.exp 1 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2) / ((2 * (i : ℝ)) * (n : ℝ)) by ring]
        rw [div_le_iff₀ (by positivity)]
        have hcond' : 16 * Real.exp 1 * (m : ℝ) ^ 2 * (K : ℝ) ≤ (n : ℝ) := by
          simpa [K] using hcond
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hmul : (16 * Real.exp 1 * (m : ℝ) ^ 2 * (K : ℝ)) * (K : ℝ) ≤ (n : ℝ) * (2 * (i : ℝ)) :=
          mul_le_mul hcond' h2i_ge hK0 hn_pos.le
        linarith
      calc (2 : ℝ) ^ i *
            ((#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
              (Fintype.card (Fin K → SizedSubset n m) : ℝ))
          ≤ (2 : ℝ) ^ i * (((m * K).choose i : ℝ) * ((m * K : ℝ) / (n : ℝ)) ^ i) :=
            mul_le_mul_of_nonneg_left hprob (by positivity)
        _ ≤ (2 : ℝ) ^ i *
            ((Real.exp 1 * ((m * K : ℕ) : ℝ) / (i : ℝ)) ^ i * ((m * K : ℝ) / (n : ℝ)) ^ i) := by
            gcongr
        _ = (2 * (Real.exp 1 * (m * K : ℝ) / (i : ℝ)) * ((m * K : ℝ) / (n : ℝ))) ^ i := by
            push_cast; rw [mul_pow, mul_pow]; ring
        _ ≤ (1 / 4 : ℝ) ^ i := pow_le_pow_left₀ (by positivity) hratio i
    have hgeom : ∑ i ∈ Icc i₀ (m * K), (1 / 4 : ℝ) ^ i ≤
      (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
      by_cases hle : i₀ ≤ m * K
      · have hshift : ∑ i ∈ Icc i₀ (m * K), (1 / 4 : ℝ) ^ i =
            (1 / 4 : ℝ) ^ i₀ * ∑ j ∈ range (m * K - i₀ + 1), (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun i => i - i₀) (fun j => j + i₀) ?_ ?_ ?_ ?_ ?_
          · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
          · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
          · intro i hi; simp only [mem_Icc] at hi; omega
          · intro j _; omega
          · intro i hi; simp only [mem_Icc] at hi
            rw [← pow_add, add_tsub_cancel_of_le hi.1]
        rw [hshift]
        have hgeo : ∑ j ∈ range (m * K - i₀ + 1), (1 / 4 : ℝ) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have h0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (m * K - i₀ + 1) := by positivity
          have hdiv : ((1 / 4 : ℝ) ^ (m * K - i₀ + 1) - 1) / (1 / 4 - 1) =
              (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m * K - i₀ + 1)) := by ring
          rw [hdiv]
          linarith
        have hpow_eq : (1 / 4 : ℝ) ^ i₀ * 2 = (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
          have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
          rw [h4, ← zpow_natCast ((2 : ℝ) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add_one₀ two_ne_zero]
          congr 1
          have : (-2 : ℤ) * (i₀ : ℤ) = -(d : ℤ) * (2 : ℤ) ^ k := by
            have h2i' : (2 * i₀ : ℤ) = (d * 2 ^ k : ℤ) := by exact_mod_cast h2i₀
            linarith
          linarith
        calc (1 / 4 : ℝ) ^ i₀ * ∑ j ∈ range (m * K - i₀ + 1), (1 / 4 : ℝ) ^ j
            ≤ (1 / 4 : ℝ) ^ i₀ * 2 := mul_le_mul_of_nonneg_left hgeo (by positivity)
          _ = (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := hpow_eq
      · rw [Icc_eq_empty hle, sum_empty]; positivity
    calc 𝔼 S : BitString k → SizedSubset n m,
          (2 : ℝ) ^ (m * K) * |𝔼 x : BitString n, ∏ z : BitString k, ψ (restrictSubset x (S z))|
        ≤ 𝔼 S : BitString k → SizedSubset n m,
          (if i₀ ≤ m * K - #(univ.biUnion fun z => (S z).1) then
            (2 : ℝ) ^ (m * K - #(univ.biUnion fun z => (S z).1)) else 0) :=
          Finset.expect_le_expect fun S _ => hpt_S S
      _ = ∑ i ∈ Icc i₀ (m * K),
          (2 : ℝ) ^ i *
            ((#{S : Fin K → SizedSubset n m | #(univ.biUnion fun r => (S r).1) = m * K - i} : ℝ) /
              (Fintype.card (Fin K → SizedSubset n m) : ℝ)) := hreidx.trans hfib_sum
      _ ≤ ∑ i ∈ Icc i₀ (m * K), (1 / 4 : ℝ) ^ i := sum_le_sum hterm_le
      _ ≤ (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := hgeom
  -- Step 4: Combine bad and good pairs over `(y0, y1)`.
  calc 𝔼 α : (Fin k → BitString n) → SizedSubset n m,
        NOF.discrepancy (multipartyPatternDist α μ hm.le) (multipartyPatternFun α h) ^ (2 ^ k)
      ≤ 𝔼 α : (Fin k → BitString n) → SizedSubset n m,
          ((2 : ℝ) ^ (m * 2 ^ k) * 𝔼 y0 : Fin k → BitString n, 𝔼 y1 : Fin k → BitString n,
            |Γ α y0 y1|) := Finset.expect_le_expect fun α _ => hdisc_le α
    _ = 𝔼 p : (Fin k → BitString n) × (Fin k → BitString n),
          𝔼 α : (Fin k → BitString n) → SizedSubset n m, (2 : ℝ) ^ (m * 2 ^ k) * |Γ α p.1 p.2| := by
        simp_rw [Finset.mul_expect]
        rw [Finset.expect_comm]
        have hswap : (𝔼 y0 : Fin k → BitString n, 𝔼 α : (Fin k → BitString n) → SizedSubset n m,
              𝔼 y1 : Fin k → BitString n, (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1|) =
            𝔼 y0 : Fin k → BitString n, 𝔼 y1 : Fin k → BitString n,
              𝔼 α : (Fin k → BitString n) → SizedSubset n m, (2 : ℝ) ^ (m * 2 ^ k) * |Γ α y0 y1| :=
          Finset.expect_congr rfl fun y0 _ => Finset.expect_comm _ _ _
        rw [hswap]
        exact (Fintype.expect_prod_type (f := fun p : (Fin k → BitString n) ×
          (Fin k → BitString n) =>
            𝔼 α : (Fin k → BitString n) → SizedSubset n m,
              (2 : ℝ) ^ (m * 2 ^ k) * |Γ α p.1 p.2|)).symm
    _ = (∑ p : (Fin k → BitString n) × (Fin k → BitString n),
          𝔼 α : (Fin k → BitString n) → SizedSubset n m, (2 : ℝ) ^ (m * 2 ^ k) * |Γ α p.1 p.2|) /
          (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) :=
        Fintype.expect_eq_sum_div_card _
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
        rw [← sum_filter_add_sum_filter_not univ isGood, add_div]
        have hgood_part :
            (∑ p ∈ univ.filter isGood,
              𝔼 α : (Fin k → BitString n) → SizedSubset n m,
                (2 : ℝ) ^ (m * 2 ^ k) * |Γ α p.1 p.2|) /
              (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) ≤
            (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
          calc _ ≤ (∑ _p ∈ univ.filter isGood, (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1)) /
                (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) := by
                gcongr with p hp
                exact hgood_bound p.1 p.2 (mem_filter.mp hp).2
            _ = (#(univ.filter isGood) : ℝ) /
                  (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) *
                  (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
                rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
            _ ≤ 1 * (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
                gcongr
                rw [div_le_one (by positivity)]
                exact_mod_cast card_le_univ _
            _ = (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := one_mul _
        have hbad_part :
            (∑ p ∈ univ.filter (fun p => ¬isGood p),
              𝔼 α : (Fin k → BitString n) → SizedSubset n m,
                (2 : ℝ) ^ (m * 2 ^ k) * |Γ α p.1 p.2|) /
              (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) ≤
            (2 : ℝ) ^ (-(n : ℝ) / 2) := by
          calc _ ≤ (∑ _p ∈ univ.filter (fun p => ¬isGood p), (2 : ℝ) ^ (m * 2 ^ k - m)) /
                (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) := by
                gcongr with p _
                exact Finset.expect_le univ_nonempty fun α _ => hbad_val α p.1 p.2
            _ = (#(univ.filter (fun p => ¬isGood p)) : ℝ) /
                  (Fintype.card ((Fin k → BitString n) × (Fin k → BitString n)) : ℝ) *
                  (2 : ℝ) ^ (m * 2 ^ k - m) := by
                rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
            _ ≤ ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ (m * 2 ^ k - m) :=
                mul_le_mul_of_nonneg_right hbad_prob (by positivity)
            _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := hbad_contrib
        linarith

end Papers.toc_v006a010
