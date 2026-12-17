import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OverlapCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.IntegrallyClosedChartIdealsAgreeOnOverlaps (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (K₁ : (Spec (CommRingCat.of (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}))).IdealSheafData)
    (K₂ : (Spec (CommRingCat.of (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}))).IdealSheafData),
    χ₁.IsStrict π B → χ₂.IsStrict π B → IsOpenImmersion χ₁.c → IsOpenImmersion χ₂.c →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K₂ →
    ((K₁.support : Set (Spec (CommRingCat.of (χ₁.S ⧸ Ideal.span {χ₁.C.equation p})))) ⊆
      ((π.comap χ₁.c).support : Set (Spec (CommRingCat.of (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}))))) →
    ((K₂.support : Set (Spec (CommRingCat.of (χ₂.S ⧸ Ideal.span {χ₂.C.equation p})))) ⊆
      ((π.comap χ₂.c).support : Set (Spec (CommRingCat.of (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}))))) →
    (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁.asChartOfDomain j₁ K₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂.asChartOfDomain j₂ K₂) →
    K₁.comap (pullback.fst χ₁.c χ₂.c) = K₂.comap (pullback.snd χ₁.c χ₂.c)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OverlapCondition
