import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
open NNReal

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod (p : ℕ) (A : Type u) [CommRing A] : Prop :=
  ∃ (N : ℕ) (φ : MvPolynomial (Fin N) (ZMod p) →+* A), Function.Surjective φ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm {A : Type u} [CommRing A] (w : Valuation A ℝ≥0) (I : Ideal A) : ℝ :=
  sSup ((fun a => (w a : ℝ)) '' (I : Set A))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalValuativeIntegralClosureTest (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [IsReduced A], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p A → ∀ I I' : Ideal A, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal I' →
  ∀ P : Ideal A, P.IsPrime →
    (∀ w : Valuation A ℝ≥0, (∀ a, w a ≤ 1) → w.supp ∈ minimalPrimes A → (∀ a, w a < 1 ↔ a ∈ P) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w I') →
    ∀ a ∈ I, ∃ s ∉ P, s * a ∈ I'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
