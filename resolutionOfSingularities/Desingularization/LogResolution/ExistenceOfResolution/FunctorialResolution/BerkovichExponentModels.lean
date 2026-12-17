import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE) : Prop :=
  IsProper ρ ∧ Mono (ρ ∣_ E.EE.basicOpen E.boundaryFunction)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p), ∃ (L : Type u) (_ : TopologicalSpace L) (_ : CompactSpace L) (ev : ∀ P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E, P.IsAdmissible → L),
    (∀ ℓ : L, ∃ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) (hP : P.IsAdmissible), ev P hP = ℓ) ∧
    ∀ (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ → ∀ (K : W.IdealSheafData) (M : ℕ), 1 ≤ M →
      ∃ Λ : L → ℝ, Continuous Λ ∧ ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) (hP : P.IsAdmissible) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p P.Coefficients),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint P.valuation χ' j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' P.chart P.point →
        Λ (ev P hP) = Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χ' j' K) ((P.boundaryNorm : ℝ) ^ M)) / Real.log (P.boundaryNorm : ℝ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentFunctionRealizedByModel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr →
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (n : ℕ), (∀ x : E.EE, ringKrullDim (E.EE.presheaf.stalk x) ≤ n) → 2 * (n + 1) + 1 ≤ E.r0 →
    ∀ M : ℕ, 1 ≤ M → ∃ (W : Scheme.{u}) (ρ : W ⟶ E.EE) (K : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ ∧
      ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E), P.IsAdmissible → ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p P.Coefficients), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint P.valuation χ' j' ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' P.chart P.point ∧
        max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χ' j' K) ((P.boundaryNorm : ℝ) ^ M) = ((max P.topJetNorm (P.boundaryNorm ^ M) : NNReal) : ℝ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
