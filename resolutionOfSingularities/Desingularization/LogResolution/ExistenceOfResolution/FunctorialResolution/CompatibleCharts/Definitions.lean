import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartsOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.Definitions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.GeometricCompatibleCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (f : E₁.EE ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f → E₁.r0 = E.r0 →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p)
    (j₁ : χ₁.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j : χ.S →+* WittVector p O),
    χ₁.IsStrictForRootedSetup E₁ → χ.IsStrictForRootedSetup E →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ₁ j₁ E₁.boundaryFunction → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ j E.boundaryFunction → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage f χ₁ j₁ χ j →
    ∃ (χ₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p) (φ : χ.S →+* χ₁'.S) (ι : Fin χ.n ↪ Fin χ₁'.n)
      (hle : Ideal.span {χ.C.equation p} ≤ (Ideal.span {χ₁'.C.equation p}).comap φ) (k : ℕ)
      (ψ : MvPolynomial (Fin k) χ.S →+* χ₁'.S)
      (η : χ₁'.S →+* WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}),
      χ₁'.IsStrictForRootedSetup E₁ ∧ (∀ j₁' : χ₁'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ₁' j₁' E₁.boundaryFunction) ∧
      ψ.FormallyEtale ∧ ψ.comp MvPolynomial.C = φ ∧
      (∀ i, φ (χ.C.coord i) = χ₁'.C.coord (ι i)) ∧ χ₁'.C.xs = χ.C.xs.map ι ∧ (∀ i, χ₁'.C.α (ι i) = χ.C.α i) ∧
      φ (χ.C.equation p) = χ₁'.C.equation p ∧
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ hle)) ≫ χ.c = χ₁'.c ≫ f ∧
      η.comp φ = (Ideal.Quotient.mk _).comp j ∧
      ∀ j₁' : χ₁'.S →+* WittVector p O, (Ideal.Quotient.mk _).comp j₁' = η → j₁'.comp φ = j →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁' χ₁ j₁' j₁

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.Definitions
