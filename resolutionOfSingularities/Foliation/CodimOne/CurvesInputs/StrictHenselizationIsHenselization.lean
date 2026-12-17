import Foliation.CodimOne.CurvesInputs.ResidueExtensionFinite
import Foliation.Curves.LocalToGlobal.EssEtaleOfRegularSameDimension
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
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
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
import Foliation.CodimOne.CurvesInputs.NormalizationEssFiniteType
import Foliation.CodimOne.CurvesInputs.LocalMapIntoNormalization
import Foliation.CodimOne.CurvesInputs.ParamPolyLocalizationRegular
import Foliation.CodimOne.CurvesInputs.StrictHenselizationOfEssEtale
import Foliation.CodimOne.CurvesInputs.StrictHenselizationAsNormalHenselization
import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.Osharp_essentiallyEtale_over_paramPolyLocalization (hS : S.IsStandardRings) :
    @Algebra.EssentiallyEtale (paramPolyLocalization S) S.kummerNormalization _ _ (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra := by
  haveI := hS.charZero
  haveI hC0 := paramPolyLocalization_isRegularLocalRing hS
  obtain ⟨hreg, -, hdim⟩ := hS.kummerNormalization_regular
  haveI := hreg
  letI : Algebra (paramPolyLocalization S) S.kummerNormalization := (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap (paramPolyLocalization S) S.kummerNormalization) := paramPolyLocalization_isLocalHom hS
  haveI := Osharp_essFiniteType_over_paramPolyLocalization hS
  haveI hfin : Module.Finite (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization) := residueField_finite_over_paramPolyLocalization hS
  haveI : CharZero (ResidueField (paramPolyLocalization S)) :=
    (RingHom.charZero_iff ((residue (paramPolyLocalization S)).comp (algebraMap k (paramPolyLocalization S))).injective).1 inferInstance
  haveI : Algebra.IsAlgebraic (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization) := Algebra.IsAlgebraic.of_finite _ _
  have hsep : Algebra.IsSeparable (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization) := inferInstance
  have hd : ringKrullDim (paramPolyLocalization S) = ringKrullDim S.kummerNormalization := by rw [ringKrullDim_paramPolyLocalization hS, hdim]
  exact essEtaleOfUnramifiedRegularSameDim_holds (paramPolyLocalization S) S.kummerNormalization hd (map_maximalIdeal_paramPolyLocalization hS) hfin hsep

theorem _root_.Foliation.CodimOne.CurvesInputs.isHenselizationAt_Osh_adjoin_coefficientFieldAndParams (hS : S.IsStandardRings) : IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel :=
  isHenselizationAt_Osh_of_essentiallyEtale hS (Osharp_essentiallyEtale_over_paramPolyLocalization hS)

end Foliation.Curves.LocalToGlobal
