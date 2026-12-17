import Foliation.Curves.LocalToGlobal.HenselizationLocalIndEtaleOverCoordinateLocalization
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem _root_.Foliation.Curves.LocalToGlobal.valuationRingPreimageHenselian_of_existsHenselizationOfNormalLocalDomain {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} (hS : S.IsStandard) (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) : Curves.LocalToGlobal.ValuationRingPreimageHenselian S :=
  Curves.LocalToGlobal.StrictHenselianSetting.valuationRingPreimageHenselian_of_localIndEtale hS Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent hEx
    (Curves.LocalToGlobal.localIndEtale_localizationAt_valuationRingScaledHenselization_over_localizationAt_adjoin_coefficientFieldAndParams hS Curves.LocalToGlobal.regularSystemOfParametersAlgebraicIndependent hEx)

theorem _root_.Foliation.Curves.LocalToGlobal.valuationRingPreimageHenselian_of_isStandard {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} (hS : S.IsStandard) : Curves.LocalToGlobal.ValuationRingPreimageHenselian S :=
  Curves.LocalToGlobal.valuationRingPreimageHenselian_of_existsHenselizationOfNormalLocalDomain hS Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds

end Foliation.CodimOne.CurvesInputs
