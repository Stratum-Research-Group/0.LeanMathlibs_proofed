import Foliation.CodimOne.CurvesInputs.HenselizedChartRingRegular
import Foliation.CodimOne.CurvesInputs.LogDerivationsFreeOnDualBasis
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LiftAndMonomialDerivations
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
import Foliation.CodimOne.CurvesInputs.DerivationsOfLiftedField
import Foliation.CodimOne.CurvesInputs.EvaluationOnSharpRing
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale
import Foliation.CodimOne.CurvesInputs.EvaluationImageHenselian
import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.DimensionFormulaAtResiduePrime
import Foliation.CodimOne.CurvesInputs.ResidueFieldTranscendenceDegree
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LiftedDerivationsAndOmegaPartials
import Foliation.CodimOne.CurvesInputs.LiftedResidueAlgebra
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.LiftDerivationsKillingOmega
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem chartScaledHenselizationIsRegular_of_regularOfLocalIndEtaleOverRegular {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (hL1 : MonomialExpansionFacts S.residueField S.frame)
    (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h10 : ChartDerivationLatticeBasis S.residueField S.frame) (hIR : Curves.LocalToGlobal.RegularOfLocalIndEtaleOverRegular.{u}) : Curves.LocalToGlobal.ChartScaledHenselizationIsRegular S :=
  Curves.LocalToGlobal.StrictHenselianSetting.chartScaledHenselizationIsRegular_of_regular_of_isStdRg hS Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds h7
    (fun c hc M hM =>
      ⟨henselizedChartRing_isRegularLocalRing hS hL1 h7 Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds hIR c hc M
          (fun i => (hM i).1),
        exists_dual_basis_chartLogDerivations hS h1 hL1 h7 h10 Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent c hc M (fun i => (hM i).1)⟩)

end Foliation.CodimOne.CurvesInputs
