import Foliation.Curves.LocalToGlobal.KummerCoverEssentiallyEtale

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

theorem galoisClosureChartEtale_of_extensionFacts (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hin : ChartRingIndEtaleOverRegularLocal S Ch)
    (hE28 : Algebra.FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u}) (hE28n : Algebra.EssentiallyEtaleOverNormalIsNormal.{u}) (hE28r : Algebra.EssentiallyEtaleOverRegularIsRegular.{u})
    (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u}) :
    GaloisClosureChartEtale S Ch := by
  intro Cq hCq c s0 M γT hCM hMB hμ
  exact ⟨ktil_finite_galois_subset_fractionSet hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ,
    stil_essentiallyEtale_regular_of_input hS hOK h1 hL2 hL4 hD5 h7 hin hE28 hE28n hE28r hE29 hE30 hCq hCM hMB hμ,
    fun σ => galoisAction_on_chartCoordinates hS h1 h7 hCM hMB σ⟩

end

end Foliation.Curves.LocalToGlobal
