import Foliation.Curves.LocalToGlobal.DimensionEquality
import Foliation.Curves.LocalToGlobal.ChartRingIndEtaleInput
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem chartRingIndEtaleOverRegularLocal (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) : ChartRingIndEtaleOverRegularLocal S Ch := by
  intro Cq hCq c s0 M γT hCM hMB hμ
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hReg := regularSystemOfParametersAlgebraicIndependent.{u}
  exact ⟨isRegularLocalRing_chartPolynomialLocalization_and_ringKrullDim hS hL1 h7 hReg hc (fun i => (hM i).1), chartPolynomialLocalization_le_R_and_isIntegrallyClosed_and_localIndEtale hS hL1 h7 hReg hEx hD5 hc hM,
    adjoin_chartPolynomialLocalization_subset_Ktil_and_isAlgebraic hS hL1 h1 h7 hReg hc hM, ringKrullDim_Stil_eq_ringKrullDim_chartPolynomialLocalization hS hOK hL1 h1 hL2 hL4 hD5 h7 hReg hEx hCq hCM hMB hμ⟩

theorem chartRingIndEtaleOverRegularLocal_of_setting (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) : ChartRingIndEtaleOverRegularLocal S Ch := by
  have hall := allStatements_of_std S.residueField S.frame hS.frame_standard
  exact chartRingIndEtaleOverRegularLocal hS hOK h1 hL2 hL4 hD5 hall.2.2.2.2.2.2.2.2.2.2.1 hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hEx

end Foliation.Curves.LocalToGlobal
