import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SchemeModels.Normalization.IsoOverNormalLocus
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.CoherenceOfIdealSheaves
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open AlgebraicGeometry
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem embeddedResolutionOfModel_of_space (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hEm : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfSpace k n) : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel k n := by
  intro K _ _ X₀ _ _ M₀ hNF ISg h ξ c htr hreg hgen hξ hc hanti hone htc hsep
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hregS : ∀ x : X₀, IsRegularLocalRing (M₀.stalkSubalgebra x) := fun x =>
    ((Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k) K X₀ M₀ x).1.1 (hreg x)
  have hIC : ∀ x : X₀, IsIntegrallyClosed (M₀.stalkSubalgebra x) := fun x =>
    (Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k) K X₀ M₀ x (hregS x)
  have hWnv : Desingularization.LogRegularModels.IsNormalVariety M₀.spaceOfStalks :=
    Desingularization.SemistableReduction.SchemeModels.isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties
      k hSSP K X₀ M₀ hIC
  have hbot : ISg ≠ ⊥ := by
    rintro rfl
    exact hgen (by rw [AlgebraicGeometry.Scheme.IdealSheafData.support_bot]; trivial)
  have hπc : Desingularization.LogRegularModels.IsCoherentIdeal M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg) :=
    Desingularization.SemistableReduction.SchemeModels.idealOfIdealSheafCoherent k hSSP K X₀ M₀ ISg hbot hWnv
  have hN : (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks
      = M₀.spaceOfStalks := by
    ext R
    constructor
    · rintro ⟨x', rfl⟩
      exact ⟨_, (Desingularization.SemistableReduction.SchemeModels.Normalization.stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed
        M₀ hNF x' (hIC _)).symm⟩
    · rintro ⟨x, rfl⟩
      have := Desingularization.SemistableReduction.SchemeModels.Normalization.isIso_fromNormalization_restrict
        M₀ hNF ⊤ (fun x _ => hIC x)
      obtain ⟨y, hy⟩ := (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀ ∣_ ⊤).surjective
        ⟨x, trivial⟩
      have hyx : Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀ y.1 = x := by
        have := congrArg Subtype.val hy
        rwa [AlgebraicGeometry.morphismRestrict_base_coe] at this
      refine ⟨y.1, ?_⟩
      rw [Desingularization.SemistableReduction.SchemeModels.Normalization.stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed
        M₀ hNF y.1 (hIC _), hyx]
  rw [hN]
  have hgood : ∀ R ∈ M₀.spaceOfStalks, 1 ∈ M₀.idealOfIdealSheaf ISg R →
      Desingularization.LogRegularModels.IsLogRegular (M₀.idealOfIdealSheaf ISg) R := by
    rintro R ⟨x, rfl⟩ h1
    exact Desingularization.SemistableReduction.SchemeModels.goodOfRegularUnitIdeal_of_sncIffRegularParameters k
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k)
      K M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg) hWnv _ ⟨x, rfl⟩ (hregS x) h1
  obtain ⟨J, hJc, hJone, hJrnc, hJtc, hJsep⟩ := hEm K M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg) h ξ c htr hWnv hπc
    hgood (fun i => ⟨hξ i, hone i, fun R hR hle h1 => htc i R hR hle h1⟩) hc hanti hsep
  have hnbv := (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.var
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    hWnv hJc).1
  refine ⟨J, hWnv, hJc, ?_, fun R' hR' => (hJrnc R' hR').1, fun R' hR' => (hJrnc R' hR').2, ?_, hJtc,
    fun i j R' hR' hi hj => hJsep R' hR' i j hi hj⟩
  · intro R' hR'
    have := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hnbv hR'
    exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc
      hSSP (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
      _ R' (Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hnbv hR')
      (hJrnc R' hR').1).1
  · intro R hR h1
    rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem hWnv hπc hR] at h1
    exact hJone R hR h1

end Desingularization.LogResolution.RegularSystemMonomials
