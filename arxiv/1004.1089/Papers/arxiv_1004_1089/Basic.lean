module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catalin Barbu, "Smarandache's Cevian
   Triangle Theorem in The Einstein Relativistic Velocity Model of Hyperbolic Geometry",
   arXiv:1004.1089 (v1), https://arxiv.org/abs/1004.1089v1. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.EinsteinGyrovector

/-!
# Cevian Gyrotriangles in the Einstein Relativistic Velocity Model (`arXiv:1004.1089v1`)

Basic definitions and incidence lemmas for Cătălin Barbu, *Smarandache's Cevian Triangle Theorem
in The Einstein Relativistic Velocity Model of Hyperbolic Geometry* (`arXiv:1004.1089v1`, 2010):
the Lorentzian gyrolength product $\gamma_{(-X)\oplus_s Y}\|(-X)\oplus_s Y\|$ and the cevian
gyrotriangle configuration $A_1 B_1 C_1$ of a gyropoint $P$ with respect to a gyrotriangle $ABC$
in the Einstein ball $B_V(0, s)$.

## Main declarations

- `Papers.arxiv_1004_1089.gyroLength`: the gamma-scaled Einstein gyrolength
  $\gamma_{(-X)\oplus_s Y}\|(-X)\oplus_s Y\|$.
- `Papers.arxiv_1004_1089.IsCevianGyrotriangle`: predicate expressing that $A_1 B_1 C_1$ is the
  cevian gyrotriangle of $P$ with respect to $ABC$ in $B_V(0, s)$.
- `Papers.arxiv_1004_1089.gyroLength_comm`, `Papers.arxiv_1004_1089.gyroLength_pos`:
  symmetry and positivity of `gyroLength` on distinct points of $B_V(0, s)$.
- `Papers.arxiv_1004_1089.IsCevianGyrotriangle.rotate`: cyclic symmetry under
  $(A, B, C, A_1, B_1, C_1) \mapsto (B, C, A, B_1, C_1, A_1)$.

## Source correspondence

Read against `main.tex` (`arXiv:1004.1089v1`):
- Section 1 (lines 202–255) & Section 2 (lines 266–283): `gyroLength`, `IsCevianGyrotriangle`.

## Formalization notes

- Section 2 (lines 270–402) typesets the gamma-times-gyrolength product with a nested subscript
  `\gamma_{_{\left\vert PA\right\vert }\left\vert PA\right\vert }` for
  $\gamma_{(-P)\oplus_s A}\|(-P)\oplus_s A\|$.
- Section 2 (lines 267–268) leaves implicit the standard non-degeneracy conditions that
  $A, B, C$ are non-gyrocollinear points in $B_V(0, s)$, $P \in B_V(0, s)$ lies in their
  gyroplane off the three side gyrolines, and the cevian feet $A_1, B_1, C_1$ lie in $B_V(0, s)$.
-/

@[expose] public section

open PaperLib Set
open scoped Affine

namespace Papers.arxiv_1004_1089

section GyroLength

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The gamma-scaled Einstein gyrolength
$\gamma_{(-X)\oplus_s Y} \|(-X)\oplus_s Y\|$ between two points $X, Y$ in the Einstein
relativistic velocity model of radius $s > 0$. -/
noncomputable def gyroLength (s : ℝ) (X Y : V) : ℝ :=
  EinsteinBall.gammaFactor s (EinsteinBall.einsteinAdd s (-X) Y) *
    ‖EinsteinBall.einsteinAdd s (-X) Y‖

lemma gyroLength_def (s : ℝ) (X Y : V) :
    gyroLength s X Y =
      EinsteinBall.gammaFactor s (EinsteinBall.einsteinAdd s (-X) Y) *
        ‖EinsteinBall.einsteinAdd s (-X) Y‖ := rfl

/-- Symmetry of the gamma-scaled Einstein gyrolength on $B_V(0, s)$. -/
theorem gyroLength_comm {s : ℝ} (hs : 0 < s) {X Y : V} (hX : ‖X‖ < s) (hY : ‖Y‖ < s) :
    gyroLength s X Y = gyroLength s Y X :=
  EinsteinBall.gammaFactor_mul_norm_neg_einsteinAdd_comm hs hX hY

/-- Strict positivity of the gamma-scaled Einstein gyrolength between distinct points of
$B_V(0, s)$. -/
theorem gyroLength_pos {s : ℝ} (hs : 0 < s) {X Y : V} (hX : ‖X‖ < s) (hY : ‖Y‖ < s)
    (hXY : X ≠ Y) : 0 < gyroLength s X Y :=
  EinsteinBall.gammaFactor_mul_norm_neg_einsteinAdd_pos hs hX hY hXY

end GyroLength

section CevianGyrotriangle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Predicate stating that $A_1 B_1 C_1$ is the cevian gyrotriangle of a gyropoint $P$ with
respect to a non-degenerate gyrotriangle $ABC$ in the Einstein ball $B_V(0, s)$ ($s > 0$):
- $A, B, C, P, A_1, B_1, C_1 \in B_V(0, s)$;
- $A, B, C$ are non-gyrocollinear;
- $P$ lies in the gyroplane $\mathrm{aff}\{A, B, C\}$ off the side gyrolines $AB, BC, CA$;
- $A_1$ lies on both $AP$ and $BC$, $B_1$ lies on both $BP$ and $CA$, and $C_1$ lies on both
  $CP$ and $AB$. -/
def IsCevianGyrotriangle (s : ℝ) (A B C P A₁ B₁ C₁ : V) : Prop :=
  0 < s ∧
    ‖A‖ < s ∧ ‖B‖ < s ∧ ‖C‖ < s ∧
    ‖P‖ < s ∧
    ‖A₁‖ < s ∧ ‖B₁‖ < s ∧ ‖C₁‖ < s ∧
    ¬ EinsteinBall.Gyrocollinear s ({A, B, C} : Set V) ∧
    P ∈ affineSpan ℝ ({A, B, C} : Set V) ∧
    ¬ EinsteinBall.Gyrocollinear s ({A, B, P} : Set V) ∧
    ¬ EinsteinBall.Gyrocollinear s ({B, C, P} : Set V) ∧
    ¬ EinsteinBall.Gyrocollinear s ({C, A, P} : Set V) ∧
    EinsteinBall.Gyrocollinear s ({A, P, A₁} : Set V) ∧
    EinsteinBall.Gyrocollinear s ({B, C, A₁} : Set V) ∧
    EinsteinBall.Gyrocollinear s ({B, P, B₁} : Set V) ∧
    EinsteinBall.Gyrocollinear s ({C, A, B₁} : Set V) ∧
    EinsteinBall.Gyrocollinear s ({C, P, C₁} : Set V) ∧
    EinsteinBall.Gyrocollinear s ({A, B, C₁} : Set V)

private lemma set3_perm_231 {α : Type*} (x y z : α) :
    ({y, z, x} : Set α) = {x, y, z} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set3_swap_23 {α : Type*} (x y z : α) :
    ({x, z, y} : Set α) = {x, y, z} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set3_swap_12 {α : Type*} (x y z : α) :
    ({y, x, z} : Set α) = {x, y, z} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set3_cycle_312 {α : Type*} (x y z : α) :
    ({z, x, y} : Set α) = {x, y, z} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Cyclic invariance of `IsCevianGyrotriangle` under
$(A, B, C, A_1, B_1, C_1) \mapsto (B, C, A, B_1, C_1, A_1)$. -/
theorem IsCevianGyrotriangle.rotate {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    IsCevianGyrotriangle s B C A P B₁ C₁ A₁ := by
  rcases h with ⟨hs, hA, hB, hC, hP, hA₁, hB₁, hC₁, hABC, hplane,
    hoffAB, hoffBC, hoffCA, hAPA₁, hBCA₁, hBPB₁, hCAB₁, hCPC₁, hABC₁⟩
  refine ⟨hs, hB, hC, hA, hP, hB₁, hC₁, hA₁, ?_, ?_,
    hoffBC, hoffCA, hoffAB, hBPB₁, hCAB₁, hCPC₁, hABC₁, hAPA₁, hBCA₁⟩
  · rwa [set3_perm_231]
  · rwa [set3_perm_231]

namespace IsCevianGyrotriangle

variable {s : ℝ} {A B C P A₁ B₁ C₁ : V}

lemma pos_s (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : 0 < s := h.1
lemma norm_A_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖A‖ < s := h.2.1
lemma norm_B_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖B‖ < s := h.2.2.1
lemma norm_C_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖C‖ < s := h.2.2.2.1
lemma norm_P_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖P‖ < s := h.2.2.2.2.1
lemma norm_A₁_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖A₁‖ < s := h.2.2.2.2.2.1
lemma norm_B₁_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖B₁‖ < s := h.2.2.2.2.2.2.1
lemma norm_C₁_lt (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : ‖C₁‖ < s := h.2.2.2.2.2.2.2.1

lemma mem_affineSpan_ABC (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    P ∈ affineSpan ℝ ({A, B, C} : Set V) :=
  h.2.2.2.2.2.2.2.2.2.1

lemma not_collinear_ABC (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    ¬ Collinear ℝ ({A, B, C} : Set V) := by
  intro hcol
  apply h.2.2.2.2.2.2.2.2.1
  refine (EinsteinBall.gyrocollinear_iff_collinear h.pos_s ?_).mpr hcol
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact h.norm_A_lt
  · exact h.norm_B_lt
  · exact h.norm_C_lt

lemma not_collinear_ABP (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    ¬ Collinear ℝ ({A, B, P} : Set V) := by
  intro hcol
  apply h.2.2.2.2.2.2.2.2.2.2.1
  refine (EinsteinBall.gyrocollinear_iff_collinear h.pos_s ?_).mpr hcol
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact h.norm_A_lt
  · exact h.norm_B_lt
  · exact h.norm_P_lt

lemma not_collinear_BCP (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    ¬ Collinear ℝ ({B, C, P} : Set V) :=
  h.rotate.not_collinear_ABP

lemma not_collinear_CAP (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    ¬ Collinear ℝ ({C, A, P} : Set V) :=
  h.rotate.rotate.not_collinear_ABP

lemma collinear_APA₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({A, P, A₁} : Set V) :=
  (EinsteinBall.gyrocollinear_iff_collinear h.pos_s (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.norm_A_lt
    · exact h.norm_P_lt
    · exact h.norm_A₁_lt)).mp h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma collinear_BCA₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({B, C, A₁} : Set V) :=
  (EinsteinBall.gyrocollinear_iff_collinear h.pos_s (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.norm_B_lt
    · exact h.norm_C_lt
    · exact h.norm_A₁_lt)).mp h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma collinear_BPB₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({B, P, B₁} : Set V) :=
  h.rotate.collinear_APA₁

lemma collinear_CAB₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({C, A, B₁} : Set V) :=
  h.rotate.collinear_BCA₁

lemma collinear_CPC₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({C, P, C₁} : Set V) :=
  h.rotate.rotate.collinear_APA₁

lemma collinear_ABC₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({A, B, C₁} : Set V) :=
  h.rotate.rotate.collinear_BCA₁

lemma ne_AB (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : A ≠ B := fun heq ↦
  h.not_collinear_ABC (by
    subst heq
    have hset : ({A, A, C} : Set V) = {A, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair ℝ A C)

lemma ne_BC (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : B ≠ C := h.rotate.ne_AB
lemma ne_CA (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : C ≠ A := h.rotate.rotate.ne_AB

lemma ne_AP (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : A ≠ P := fun heq ↦
  h.not_collinear_ABP (by
    subst heq
    have hset : ({A, B, A} : Set V) = {A, B} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair ℝ A B)

lemma ne_BP (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : B ≠ P := h.rotate.ne_AP
lemma ne_CP (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : C ≠ P := h.rotate.rotate.ne_AP

lemma A₁_ne_B (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : A₁ ≠ B := fun heq ↦
  h.not_collinear_ABP (by
    have hcol := h.collinear_APA₁
    rw [heq, set3_swap_23] at hcol
    exact hcol)

lemma A₁_ne_C (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : A₁ ≠ C := fun heq ↦
  h.not_collinear_CAP (by
    have hcol := h.collinear_APA₁
    rw [heq, set3_perm_231 C A P] at hcol
    exact hcol)

lemma B₁_ne_C (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : B₁ ≠ C := h.rotate.A₁_ne_B
lemma B₁_ne_A (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : B₁ ≠ A := h.rotate.A₁_ne_C
lemma C₁_ne_A (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : C₁ ≠ A := h.rotate.rotate.A₁_ne_B
lemma C₁_ne_B (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : C₁ ≠ B := h.rotate.rotate.A₁_ne_C

lemma A₁_ne_A (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : A₁ ≠ A := fun heq ↦
  h.not_collinear_ABC (by
    have hcol := h.collinear_BCA₁
    rw [heq, set3_perm_231 A B C] at hcol
    exact hcol)

lemma P_ne_A₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : P ≠ A₁ := fun heq ↦
  h.not_collinear_BCP (by
    have hcol := h.collinear_BCA₁
    rw [← heq] at hcol
    exact hcol)

lemma P_ne_B₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : P ≠ B₁ := h.rotate.P_ne_A₁
lemma P_ne_C₁ (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) : P ≠ C₁ := h.rotate.rotate.P_ne_A₁

private lemma exists_affine_param {a b c : V} (hab : a ≠ b)
    (h : Collinear ℝ ({a, b, c} : Set V)) :
    ∃ t : ℝ, c = (1 - t) • a + t • b := by
  have hmem : c ∈ line[ℝ, a, b] :=
    h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  refine ⟨t, ?_⟩
  rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module

/-- The sub-gyrotriangle $A A_1 B$ is non-degenerate (its vertices are non-collinear). -/
lemma not_collinear_AA1B (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    ¬ Collinear ℝ ({A, A₁, B} : Set V) := by
  intro hcol
  have hcolA : Collinear ℝ ({B, A₁, A} : Set V) := hcol.subset (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  have hcolC : Collinear ℝ ({B, A₁, C} : Set V) := h.collinear_BCA₁.subset (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  obtain ⟨t, ht⟩ := exists_affine_param h.A₁_ne_B.symm hcolA
  obtain ⟨u, hu⟩ := exists_affine_param h.A₁_ne_B.symm hcolC
  have hu0 : u ≠ 0 := fun h0 ↦ h.ne_BC (by rw [hu, h0]; simp)
  have hA_comb : A = (1 - t / u) • B + (t / u) • C := by
    have huA₁ : u • A₁ = C - (1 - u) • B := by rw [hu]; module
    calc A = (1 - t) • B + (t / u) • (u • A₁) := by
            rw [ht, smul_smul, div_mul_cancel₀ _ hu0]
      _ = (1 - t) • B + (t / u) • (C - (1 - u) • B) := by rw [huA₁]
      _ = (1 - t / u) • B + (t / u) • C := by
            rw [smul_sub, smul_smul]
            have hcoeff : (1 - t) - (t / u) * (1 - u) = 1 - t / u := by field_simp [hu0]; ring
            calc (1 - t) • B + ((t / u) • C - ((t / u) * (1 - u)) • B)
                = ((1 - t) - (t / u) * (1 - u)) • B + (t / u) • C := by module
              _ = (1 - t / u) • B + (t / u) • C := by rw [hcoeff]
  have hmemA : A ∈ line[ℝ, B, C] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t / u, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hA_comb]; module
  exact h.not_collinear_ABC (collinear_insert_of_mem_affineSpan_pair hmemA)

lemma collinear_AA1_P (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({A, A₁, P} : Set V) :=
  h.collinear_APA₁.subset (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

lemma collinear_A1B_C (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({A₁, B, C} : Set V) :=
  h.collinear_BCA₁.subset (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

lemma collinear_AB_C1 (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({A, B, C₁} : Set V) :=
  h.collinear_ABC₁

lemma collinear_P_C_C1 (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    Collinear ℝ ({P, C, C₁} : Set V) :=
  h.collinear_CPC₁.subset (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

end IsCevianGyrotriangle

end CevianGyrotriangle

end Papers.arxiv_1004_1089
