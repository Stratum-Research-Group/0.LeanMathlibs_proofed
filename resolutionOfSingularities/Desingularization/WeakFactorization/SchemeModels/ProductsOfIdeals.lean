import Desingularization.WeakFactorization.SchemeModels.SncOnModels
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization.SchemeModels

universe u

namespace SncBoundaryDivisors
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_image_mul {A : Type u} [CommRing A] (ψ : A →+* K) (R : Subalgebra k K)
    (I J : Ideal A) : _root_.Desingularization.LogRegularModels.spanIn R (ψ '' ((I * J : Ideal A) : Set A)) =
      _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.spanIn R (ψ '' (I : Set A)), ∃ b ∈ _root_.Desingularization.LogRegularModels.spanIn R (ψ '' (J : Set A)), f = a * b} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  refine SetLike.coe_set_eq.mpr (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mul_induction_on (C := fun y => ψ y ∈ Submodule.span R
      {f | ∃ a ∈ (Submodule.span R (ψ '' (I : Set A)) : Set K),
        ∃ b ∈ (Submodule.span R (ψ '' (J : Set A)) : Set K), f = a * b}) hx ?_ ?_
    · intro i hi j hj
      exact Submodule.subset_span ⟨ψ i, Submodule.subset_span ⟨i, hi, rfl⟩,
        ψ j, Submodule.subset_span ⟨j, hj, rfl⟩, map_mul ψ i j⟩
    · intro y z hy hz
      simp only [map_add]
      exact add_mem hy hz
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem a ha' =>
      obtain ⟨i, hi, rfl⟩ := ha'
      induction hb using Submodule.span_induction with
      | mem b hb' =>
        obtain ⟨j, hj, rfl⟩ := hb'
        exact Submodule.subset_span ⟨i * j, Ideal.mul_mem_mul hi hj, map_mul ψ i j⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

end SncBoundaryDivisors

private noncomputable def germImage {k K : Type u} [Field k] [Field K] [Algebra k K]
    {Y : Scheme.{u}} [IsIntegral Y] (M : FunctionFieldModel Y k K) (I : Y.IdealSheafData) (x : Y) :
    Set K :=
  ⋃ U : Y.affineOpens, ⋃ h : x ∈ (U : Y.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((Y.presheaf.germ (U : Y.Opens) x h).hom a))) ''
      (I.ideal U : Set Γ(Y, U))

private theorem idealOfIdealSheaf_stalkSubalgebra {k K : Type u} [Field k] [Field K] [Algebra k K]
    {Y : Scheme.{u}} [IsIntegral Y] (M : FunctionFieldModel Y k K) (I : Y.IdealSheafData) (x₀ : Y) :
    M.idealOfIdealSheaf I (M.stalkSubalgebra x₀) =
      _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x₀) (germImage M I x₀) := by
  unfold FunctionFieldModel.idealOfIdealSheaf
  ext f
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain rfl := stalkSubalgebra_injective M hx
    exact hf
  · intro hf
    exact ⟨x₀, rfl, hf⟩

open SncBoundaryDivisors in
theorem ideal_mul : IdealOfMul.{u} := by
  intro k _ _ K _ _ Y _ _ M A A' R hR
  obtain ⟨x₀, rfl⟩ := hR
  show M.idealOfIdealSheaf (A * A') (M.stalkSubalgebra x₀) =
    _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x₀)
      {f | ∃ a ∈ M.idealOfIdealSheaf A (M.stalkSubalgebra x₀),
        ∃ b ∈ M.idealOfIdealSheaf A' (M.stalkSubalgebra x₀), f = a * b}
  rw [idealOfIdealSheaf_stalkSubalgebra, idealOfIdealSheaf_stalkSubalgebra,
    idealOfIdealSheaf_stalkSubalgebra]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  refine SetLike.coe_set_eq.mpr (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    intro f hf
    simp only [germImage, Set.mem_iUnion, Set.mem_image] at hf
    obtain ⟨U, hU, c, hc, rfl⟩ := hf
    have hsub := SncBoundaryDivisors.span_image_mul
      (M.φ.comp ((stalkToFunctionField x₀).hom.comp (Y.presheaf.germ (U : Y.Opens) x₀ hU).hom))
      (M.stalkSubalgebra x₀) (A.ideal U) (A'.ideal U)
    unfold _root_.Desingularization.LogRegularModels.spanIn at hsub
    have h1 : (M.φ.comp ((stalkToFunctionField x₀).hom.comp
        (Y.presheaf.germ (U : Y.Opens) x₀ hU).hom)) c ∈
        Submodule.span (M.stalkSubalgebra x₀)
          ((M.φ.comp ((stalkToFunctionField x₀).hom.comp (Y.presheaf.germ (U : Y.Opens) x₀ hU).hom)) ''
            ((A.ideal U * A'.ideal U : Ideal Γ(Y, U)) : Set Γ(Y, U))) :=
      Submodule.subset_span ⟨c, hc, rfl⟩
    rw [← SetLike.mem_coe, hsub, SetLike.mem_coe] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, Submodule.span_mono ?_ ha, b, Submodule.span_mono ?_ hb, rfl⟩
    · rintro _ ⟨c', hc', rfl⟩
      simp only [germImage, Set.mem_iUnion, Set.mem_image]
      exact ⟨U, hU, c', hc', rfl⟩
    · rintro _ ⟨c', hc', rfl⟩
      simp only [germImage, Set.mem_iUnion, Set.mem_image]
      exact ⟨U, hU, c', hc', rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem a ha' =>
      simp only [germImage, Set.mem_iUnion, Set.mem_image] at ha'
      obtain ⟨U, hU, c, hc, rfl⟩ := ha'
      induction hb using Submodule.span_induction with
      | mem b hb' =>
        simp only [germImage, Set.mem_iUnion, Set.mem_image] at hb'
        obtain ⟨V, hV, d, hd, rfl⟩ := hb'
        obtain ⟨W, hWaff, hxW, hWle⟩ :=
          (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
            (show x₀ ∈ (U : Y.Opens) ⊓ (V : Y.Opens) from ⟨hU, hV⟩)
        have hWU : (⟨W, hWaff⟩ : Y.affineOpens) ≤ U := hWle.trans inf_le_left
        have hWV : (⟨W, hWaff⟩ : Y.affineOpens) ≤ V := hWle.trans inf_le_right
        have hWU' : W ≤ (U : Y.Opens) := hWle.trans inf_le_left
        have hWV' : W ≤ (V : Y.Opens) := hWle.trans inf_le_right
        apply Submodule.subset_span
        simp only [germImage, Set.mem_iUnion, Set.mem_image]
        refine ⟨⟨W, hWaff⟩, hxW, (Y.presheaf.map (homOfLE hWU').op).hom c *
          (Y.presheaf.map (homOfLE hWV').op).hom d, Ideal.mul_mem_mul
          (Ideal.mem_comap.mp (A.ideal_le_comap_ideal hWU hc))
          (Ideal.mem_comap.mp (A'.ideal_le_comap_ideal hWV hd)), ?_⟩
        have e₁ : (Y.presheaf.germ W x₀ hxW).hom ((Y.presheaf.map (homOfLE hWU').op).hom c) =
            (Y.presheaf.germ (U : Y.Opens) x₀ hU).hom c := by
          rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
        have e₂ : (Y.presheaf.germ W x₀ hxW).hom ((Y.presheaf.map (homOfLE hWV').op).hom d) =
            (Y.presheaf.germ (V : Y.Opens) x₀ hV).hom d := by
          rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
        rw [map_mul, map_mul, map_mul, e₁, e₂]
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

end Desingularization.WeakFactorization.SchemeModels
