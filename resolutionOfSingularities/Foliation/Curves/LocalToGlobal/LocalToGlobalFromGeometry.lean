import Foliation.Curves.LocalToGlobal.VeryGoodCentreInputProof
import Foliation.Curves.LocalToGlobal.VarietyNoetherianFractions

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

theorem existsGoodModel_of_chartRingIndEtaleOverRegularLocal_of_noetherianWithIntegralFractions (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame)
    (hin : ChartRingIndEtaleOverRegularLocal S Ch) (hB3 : ScaledDerivationIsGood S Ch) (hG : NoetherianWithIntegralFractions S Ch) : ExistsGoodModel S Ch := by
  refine existsGoodModel_holds S Ch hS hOK h1 hL2 hL4 hD5 h7 h5 hin hB3 ?_
  intro Cq hCq c s0 M γT hCM hMB hC4 hμ
  obtain ⟨⟨Co, α, s, -, hH⟩, -⟩ := kummerCover_hypotheses_and_inertiaSet hS hOK h1 hL2 hL4 hD5 h7 h5 hin Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale
    Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField
    hCq hCM hMB hμ
  obtain ⟨hNo, hDag⟩ := hG c (S.scaleExponent s0 M) Co α s hH
  exact veryGoodCentreInputOfNoetherian_holds S Ch hS hOK h1 hL2 hL4 hD5 h7 h5 hin hB3 Cq hCq c s0 M γT hCM hMB hC4 hμ hNo hDag

end

end Foliation.Curves.LocalToGlobal
