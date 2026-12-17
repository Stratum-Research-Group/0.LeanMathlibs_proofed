import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.LiftingConditions
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineValuationsHaveUntiltPoints (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (R : Type u) [CommRing R] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R), φ.FiniteType →
  ∀ w : Valuation R ℝ≥0, (∀ a, w a ≤ 1) → w (p : R) < 1 →
    ∃ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ ∧ ∃ η : R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ, ∀ r, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η r) = w r

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleMapsLiftUntiltPoints (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ →
  ∀ (V : Scheme.{u}) (T : Type u) [CommRing T] (c : Spec (CommRingCat.of T) ⟶ V), Etale c →
  ∀ (ψ : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) ⟶ V) (m : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)),
    (∀ x, x ∈ m.asIdeal ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x < 1) → ψ.base m ∈ Set.range c.base →
    ∃ η : T →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ, Spec.map (CommRingCat.ofHom η) ≫ c = ψ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.IdealNotInMinimalPrimes (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (U : V.affineOpens) (q : Ideal Γ(V, U)), q ∈ minimalPrimes Γ(V, U) → ¬ π.ideal U ≤ q

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.LiftingConditions
