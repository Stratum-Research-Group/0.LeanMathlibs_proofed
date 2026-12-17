import Foliation.Curves.LocalToGlobal.ChartHenselizationRegularParameters
import Foliation.Curves.LocalToGlobal.DerivationsDualBasis
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.Curves.LocalToGlobal.HenselianChartRings
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem _root_.Foliation.Curves.LocalToGlobal.chartScaledHenselizationIsRegular_of_regularOfLocalIndEtaleOverRegular {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (hL1 : MonomialExpansionFacts S.residueField S.frame)
    (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h10 : ChartDerivationLatticeBasis S.residueField S.frame) (hIR : Curves.LocalToGlobal.RegularOfLocalIndEtaleOverRegular.{u}) : Curves.LocalToGlobal.ChartScaledHenselizationIsRegular S :=
  Curves.LocalToGlobal.StrictHenselianSetting.chartScaledHenselizationIsRegular_of_regular_and_free hS Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds h7
    (fun c hc M hM =>
      ⟨Curves.LocalToGlobal.isRegularLocalRing_R_with_parameters hS hL1 h7 Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds hIR c hc M
          (fun i => (hM i).1),
        Curves.LocalToGlobal.exists_derivations_dualBasis_chartCoordinates hS h1 hL1 h7 h10 Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent c hc M (fun i => (hM i).1)⟩)

end Foliation.CodimOne.CurvesInputs
