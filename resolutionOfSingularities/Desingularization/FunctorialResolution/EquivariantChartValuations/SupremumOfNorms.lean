import Desingularization.FunctorialResolution.EquivariantChartValuations.ChartEvaluation
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantChartValuations

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ] {r L : ℕ}

theorem bddAbove_norm_image {B : Subalgebra k K} (p : B →ₐ[k] HahnRing κ) (S : Set B) : BddAbove ((fun a => hahnNorm (p a)) '' S) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_le_one _

theorem sSup_norm_image_nonneg {B : Subalgebra k K} (p : B →ₐ[k] HahnRing κ) (S : Set B) : 0 ≤ sSup ((fun a => hahnNorm (p a)) '' S) := by
  apply Real.sSup_nonneg
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_nonneg _

theorem norm_le_sSup_image {B : Subalgebra k K} (p : B →ₐ[k] HahnRing κ) {S : Set B} {a : B} (ha : a ∈ S) :
    hahnNorm (p a) ≤ sSup ((fun a => hahnNorm (p a)) '' S) := by
  exact le_csSup (bddAbove_norm_image p S) ⟨a, ha, rfl⟩

theorem sSup_norm_image_le {B : Subalgebra k K} (p : B →ₐ[k] HahnRing κ) {S : Set B} (hne : S.Nonempty) {M : ℝ}
    (h : ∀ a ∈ S, hahnNorm (p a) ≤ M) : sSup ((fun a => hahnNorm (p a)) '' S) ≤ M := by
  apply csSup_le (hne.image _)
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem zero_mem_sections {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {A : Subalgebra k K} (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A)
    (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X) : (0 : K) ∈ globalSections J A := by
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAX
  rw [globalSections.eq_1]
  refine ⟨A.zero_mem, fun R hR => ?_⟩
  rw [hS R hR]
  exact (Submodule.span (↥R) S).zero_mem

section
variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {ι Λ : Type} [Fintype Λ] {A : ι → Subalgebra k K}
  {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem norm_le_sSup_sections_of_chart_transition (hch : IsChartCover α A ci cj h)
    (hstab : ∀ w, ∀ f ∈ globalSections J (A (cj w)),
      α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w))))
    (w : Λ) (y : A (ci w) →ₐ[k] HahnRing κ) (ev : localizedCoordinateRing r L (A (ci w)) (h w) →ₐ[k] HahnRing κ) (z : A (cj w) →ₐ[k] HahnRing κ)
    (hev : ∀ (a : A (ci w)) (ha : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a ∈ localizedCoordinateRing r L (A (ci w)) (h w)), ev ⟨_, ha⟩ = y a)
    (hz : ∀ (f : A (cj w)) (hf : α f ∈ localizedCoordinateRing r L (A (ci w)) (h w)), z f = ev ⟨_, hf⟩) (f : A (cj w))
    (hf : (f : K) ∈ globalSections J (A (cj w))) :
    hahnNorm (z f) ≤ sSup ((fun a => hahnNorm (y a)) '' {a : A (ci w) | (a : K) ∈ globalSections J (A (ci w))}) := by
  have hsub : ∀ a : A (ci w),
      algebraMap K _ (a : K) ∈ localizedCoordinateRing r L (A (ci w)) (h w) := by
    intro a
    rw [localizedCoordinateRing.eq_1]
    apply Algebra.subset_adjoin
    apply Set.mem_union_left
    rw [coordinateRing.eq_1]
    apply Algebra.subset_adjoin
    apply Set.mem_union_left
    apply Set.mem_union_left
    exact ⟨a, a.2, rfl⟩
  have key : ∀ x ∈ Submodule.span (localizedCoordinateRing r L (A (ci w)) (h w))
      (algebraMap K _ '' globalSections J (A (ci w))),
      ∃ hx : x ∈ localizedCoordinateRing r L (A (ci w)) (h w),
        hahnNorm (ev ⟨x, hx⟩) ≤ sSup ((fun a => hahnNorm (y a)) '' {a : A (ci w) | (a : K) ∈ globalSections J (A (ci w))}) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have haA : a ∈ A (ci w) := by
        rw [globalSections.eq_1] at ha
        exact ha.1
      refine ⟨hsub ⟨a, haA⟩, ?_⟩
      have e := hev ⟨a, haA⟩ (hsub ⟨a, haA⟩)
      exact (congrArg hahnNorm e).trans_le (norm_le_sSup_image y (a := ⟨a, haA⟩) ha)
    | zero =>
      refine ⟨Subalgebra.zero_mem _, ?_⟩
      have e : ev ⟨0, Subalgebra.zero_mem _⟩ = 0 := map_zero ev
      rw [e, hahnNorm_zero]
      exact sSup_norm_image_nonneg y _
    | add x z' _ _ hx hz' =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hz1, hz2⟩ := hz'
      refine ⟨add_mem hx1 hz1, ?_⟩
      have e : ev ⟨x + z', add_mem hx1 hz1⟩ = ev ⟨x, hx1⟩ + ev ⟨z', hz1⟩ := by
        rw [← map_add]
        rfl
      rw [e]
      exact (hahnNorm_add_le_max _ _).trans (max_le hx2 hz2)
    | smul c x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      have hmem : c • x ∈ localizedCoordinateRing r L (A (ci w)) (h w) := by
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact mul_mem c.2 hx1
      refine ⟨hmem, ?_⟩
      have e : ev ⟨c • x, hmem⟩ = ev c * ev ⟨x, hx1⟩ := by
        rw [← map_mul]
        congr 1
      rw [e, hahnNorm_mul]
      exact (mul_le_mul (hahnNorm_le_one _) hx2 (hahnNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hmem : α f ∈ Submodule.span (localizedCoordinateRing r L (A (ci w)) (h w))
      (algebraMap K _ '' globalSections J (A (ci w))) := hstab w f hf
  obtain ⟨hx, hle⟩ := key _ hmem
  rw [hz f hx]
  exact hle

end

end Desingularization.FunctorialResolution.EquivariantChartValuations
