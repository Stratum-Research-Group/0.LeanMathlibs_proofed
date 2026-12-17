import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularSncBlowupProperties
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.RadicalsOfParameterProducts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.LocalGeneratorsOnNormalVarieties
import Desingularization.SemistableReduction.SchemeModels.OpennessOfRegularLocus
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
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
namespace Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

private lemma spanIn_image_ringEquiv {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A]
    (R : Subalgebra k K) (e : A ≃+* R) (s : Set A) :
    Desingularization.LogRegularModels.spanIn R ((fun a => ((e a : R) : K)) '' s) =
      (fun a => ((e a : R) : K)) '' (Ideal.span s : Set A) := by
  have h1 : ∀ t : Set A, (fun a => ((e a : R) : K)) '' t = (Algebra.linearMap R K) '' (e '' t) := by
    intro t; rw [Set.image_image]; rfl
  unfold Desingularization.LogRegularModels.spanIn
  rw [h1, h1, Submodule.span_image, Submodule.map_coe]
  congr 1
  ext y
  change y ∈ Ideal.span (e '' s) ↔ _
  rw [← Ideal.map_span, Ideal.mem_map_of_equiv]
  simp only [Set.mem_image, SetLike.mem_coe]

theorem isRegularWithNormalCrossings_of_support_eq_union_nonRegular {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] {X : Scheme.{u}} [IsIntegral X]
    [QuasiSeparatedSpace X] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (D : Set X) (I₀ : X.IdealSheafData)
    (hsupp : ∀ y, y ∈ I₀.support ↔ y ∈ D ∨ ¬ IsRegularLocalRing (X.presheaf.stalk y))
    (hrad : I₀ = Scheme.IdealSheafData.vanishingIdeal I₀.support) (x : X) (hx : Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution.IsSimpleNormalCrossingsAt X D x) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra x) ∧ _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra x) := by
  obtain ⟨hreg, m, z, S, hz, hdim, hD⟩ := hx
  haveI : PerfectField k := Desingularization.PerfectBaseField.perfect
  have hopen : IsOpen {y : X | IsRegularLocalRing (X.presheaf.stalk y)} :=
    Desingularization.SemistableReduction.SchemeModels.regularLocusIsOpen k
      (LogCharts.LogChartProperties.dimensionFormula k) K X M₀
  have hkey : ∀ (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)),
      Ideal.map (X.presheaf.germ U x hxU).hom (I₀.ideal U) = Ideal.span {∏ i ∈ S, z i} := by
    intro U hxU
    apply Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.stalk_mem_ideal_map_of_forall_specializes U.2 hxU
    · have h0 : I₀.ideal U = I₀.radical.ideal U := by
        rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← hrad]
      rw [h0, Scheme.IdealSheafData.radical_ideal, Ideal.radical_idem]
    · intro y h hy
      have hyreg : IsRegularLocalRing (X.presheaf.stalk y) := h.mem_open hopen hreg
      have h1 : (∀ b ∈ I₀.ideal U, ¬IsUnit ((X.presheaf.germ U y hy).hom b)) ↔ y ∈ I₀.support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hy, Scheme.mem_zeroLocus_iff]
        refine forall₂_congr fun b _ => ?_
        rw [Scheme.mem_basicOpen _ _ _ hy]
      rw [h1, hsupp]
      have hDy := hD y h
      constructor
      · rintro (hyD | hn)
        · intro hu; exact (hDy.mpr hu) hyD
        · exact absurd hyreg hn
      · intro hnu; left; by_contra hyD; exact hnu (hDy.mp hyD)
    · exact Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.radical_span_prod_eq z hz hdim S
  have hI : ∀ f, f ∈ M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) ↔
      f ∈ Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x)
        (⋃ U : X.affineOpens, ⋃ h : x ∈ (U : X.Opens),
          (fun a => ((AffineCharts.stalkEquivStalkSubalgebra M₀ x ((X.presheaf.germ U x h).hom a) :
            M₀.stalkSubalgebra x) : K)) '' (I₀.ideal U : Set Γ(X, U))) := by
    intro f
    constructor
    · rintro ⟨x', hx', hf⟩
      obtain rfl := stalkSubalgebra_injective M₀ hx'
      exact hf
    · intro hf
      exact ⟨x, rfl, hf⟩
  set R := M₀.stalkSubalgebra x with hR
  set e := AffineCharts.stalkEquivStalkSubalgebra M₀ x with he
  have hspan_eq : (⨆ U : X.affineOpens, ⨆ h : x ∈ (U : X.Opens),
      Ideal.span ((X.presheaf.germ U x h).hom '' (I₀.ideal U : Set Γ(X, U)))) = Ideal.span {∏ i ∈ S, z i} := by
    apply le_antisymm
    · exact iSup₂_le fun U h => (hkey U h).le
    · obtain ⟨_, ⟨U', hU', rfl⟩, hxU', -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact le_iSup₂_of_le (⟨U', hU'⟩ : X.affineOpens) hxU' (hkey ⟨U', hU'⟩ hxU').ge
  have hunion : Desingularization.LogRegularModels.spanIn R
      (⋃ U : X.affineOpens, ⋃ h : x ∈ (U : X.Opens),
        (fun a => ((e ((X.presheaf.germ U x h).hom a) : R) : K)) '' (I₀.ideal U : Set Γ(X, U))) =
      Desingularization.LogRegularModels.spanIn R {((e (∏ i ∈ S, z i) : R) : K)} := by
    have h1 : (⋃ U : X.affineOpens, ⋃ h : x ∈ (U : X.Opens),
        (fun a => ((e ((X.presheaf.germ U x h).hom a) : R) : K)) '' (I₀.ideal U : Set Γ(X, U))) =
        (fun a => ((e a : R) : K)) '' (⋃ U : X.affineOpens, ⋃ h : x ∈ (U : X.Opens),
          (X.presheaf.germ U x h).hom '' (I₀.ideal U : Set Γ(X, U))) := by
      simp only [Set.image_iUnion, Set.image_image]
    rw [h1, spanIn_image_ringEquiv, Ideal.span_iUnion]
    simp only [Ideal.span_iUnion]
    rw [hspan_eq, ← spanIn_image_ringEquiv, Set.image_singleton]
  have hIdeal : M₀.idealOfIdealSheaf I₀ R =
      Desingularization.LogRegularModels.spanIn R {((e (∏ i ∈ S, z i) : R) : K)} :=
    Set.ext fun f => (hI f).trans (by rw [hunion])
  refine ⟨hreg, ⟨((e (∏ i ∈ S, z i) : R) : K), hIdeal⟩, ?_⟩
  apply LogCharts.SncRegularity.snc_of_span_eq_maximalIdeal (subalgebraSpectrumProperties k)
    (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) _ R
    (Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.isPoint_stalkSubalgebra_of_isRegularLocalRing M₀ x hreg)
    (fun i => e (z i)) S
  · have hr : Set.range (fun i => e (z i)) = ⇑e '' Set.range z := Set.range_comp _ _
    rw [hr, ← Ideal.map_span, hz]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [← ringKrullDim_eq_of_ringEquiv e, hdim]
  · have hprod : ((∏ i ∈ S, e (z i) : R) : K) = ((e (∏ i ∈ S, z i) : R) : K) := by
      rw [map_prod]
    rw [hIdeal, hprod]
    simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn,
      Submodule.span_span]

end Desingularization.LogResolution.LocallyPrincipalBlowup
