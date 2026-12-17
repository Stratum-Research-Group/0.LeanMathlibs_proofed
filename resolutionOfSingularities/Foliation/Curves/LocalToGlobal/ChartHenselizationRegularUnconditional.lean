import Foliation.Curves.LocalToGlobal.ChartHenselizationRegular
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem _root_.Foliation.Curves.LocalToGlobal.chartScaledHenselizationIsRegular_of_coefficientFieldLifts {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (hL1 : MonomialExpansionFacts S.residueField S.frame)
    (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h10 : ChartDerivationLatticeBasis S.residueField S.frame) : Curves.LocalToGlobal.ChartScaledHenselizationIsRegular S :=
  Curves.LocalToGlobal.chartScaledHenselizationIsRegular_of_regularOfLocalIndEtaleOverRegular hS h1 hL1 h7 h10 Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular

end Foliation.CodimOne.CurvesInputs
