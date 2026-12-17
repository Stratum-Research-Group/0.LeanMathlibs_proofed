import Foliation.Curves.LocalToGlobal.VeryGoodCentre
import Foliation.Algebra.InertiaFieldCriterion
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleRegular

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

theorem galoisClosureChartEtale_holds (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hin : ChartRingIndEtaleOverRegularLocal S Ch) : GaloisClosureChartEtale S Ch :=
  galoisClosureChartEtale_of_extensionFacts S Ch hS hOK h1 hL2 hL4 hD5 h7 hin Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale Algebra.essentiallyEtaleOverNormalIsNormal
    Algebra.essentiallyEtaleOverRegularIsRegular Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField

theorem existsGoodModel_holds (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame)
    (hin : ChartRingIndEtaleOverRegularLocal S Ch) (hB3 : ScaledDerivationIsGood S Ch) (hVG : VeryGoodCentreInput S Ch) : ExistsGoodModel S Ch := by
  intro Cq hCq c s0 M γT hCM hMB hC4 hμ
  obtain ⟨hA, hI, hX, hW⟩ := kummerCover_hypotheses_and_inertiaSet hS hOK h1 hL2 hL4 hD5 h7 h5 hin Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale
    Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField
    hCq hCM hMB hμ
  exact ⟨hA, hI, hX, hW, hasGoodParametersAtCenter_holds hS hOK h1 hL2 hL4 hD5 h7 h5 hin hB3 hVG Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale
    Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField
    hCq hCM hMB hC4 hμ⟩

end

end Foliation.Curves.LocalToGlobal
