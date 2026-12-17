import Foliation.CodimOne.CurvesInputs.RingHypothesesOfIntegralSetting
import Foliation.CodimOne.CurvesInputs.StrictHenselizationIsHenselization
import Foliation.CodimOne.CurvesInputs.BoundedEvaluationHenselian
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingStatement
import Foliation.CodimOne.CurvesInputs.PassingDown
import Foliation.CodimOne.CurvesInputs.MaximalIdealGeneratedByParameters
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.LocalToGlobal StrictHenselianSetting Statement Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem isStdRg_of_isStandardLocalSetting (S : StrictHenselianSetting k Ω E) : LocalSettingIsStandard S → S.IsStandardRings := fun h => IsStandardLocalSetting.isStdRg h

theorem coefficientFieldLifts_of_isStandardLocalSetting' : HenselizationCoefficientField (k := k) (Ω := Ω) (E := E) := fun _ hS =>
  coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS.isStdRg regularSystemOfParametersAlgebraicIndependent (isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS.isStdRg)

theorem essentiallyEtale_locAt_adjoin_liftField_param_O_of_isStandardLocalSetting : ResidueLiftsEssentiallyEtale (k := k) (Ω := Ω) (E := E) := by
  intro S hS
  have key : ∀ B : Subalgebra k E, B = S.localRing → ∀ hle : paramPolyLocalization S ≤ B,
      @Algebra.EssentiallyEtale (paramPolyLocalization S) B _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra →
      ∃ h : localizationAt (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) S.residueEvalKernel ≤ S.localRing,
        @Algebra.EssentiallyEtale (localizationAt (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) S.residueEvalKernel) S.localRing _ _
          (Subalgebra.inclusion h).toRingHom.toAlgebra := by
    rintro B rfl hle hE
    exact ⟨hle, hE⟩
  exact key S.kummerNormalization hS.kummerNormalization_eq_localRing _ (Osharp_essentiallyEtale_over_paramPolyLocalization hS.isStdRg)

theorem valuationRingPreimageHenselian_of_isStandardLocalSetting : ScaledRingsLocalHenselian (k := k) (Ω := Ω) (E := E) := fun _ hS =>
  valuationRingPreimageHenselian_of_isStandardRings hS.isStdRg

theorem memScaledHenselizationForLargeExponents_of_isStandardLocalSetting : HenselianElementsInScaledRings (k := k) (Ω := Ω) (E := E) := fun S hS =>
  memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS.isStdRg (coefficientFieldLifts_of_isStandardLocalSetting' S hS)

theorem scaledHenselizationPassesDown_of_isStandardLocalSetting : ScaledRingsPassDown (k := k) (Ω := Ω) (E := E) := fun S hS =>
  scaledHenselizationPassesDown_of_coefficientFieldLifts hS.isStdRg (coefficientFieldLifts_of_isStandardLocalSetting' S hS)

theorem towerDerivationsBoundedOnCharts_of_isStandardLocalSetting : Statement.TowerDerivationsBoundedOnCharts (k := k) (Ω := Ω) (E := E) := fun S hS h10 =>
  towerDerivationsBoundedOnCharts_of_chartDerivationLatticeBasis S hS.isStdRg h10

theorem chartScaledHenselizationIsRegular_of_isStandardLocalSetting : TowerChartRegular (k := k) (Ω := Ω) (E := E) := fun S hS h1 h7 h10 =>
  chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS.isStdRg (coefficientFieldLifts_of_isStandardLocalSetting' S hS) h1 h7 h10

end Foliation.CodimOne.CurvesInputs
