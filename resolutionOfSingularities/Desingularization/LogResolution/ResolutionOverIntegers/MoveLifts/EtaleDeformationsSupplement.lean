import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ValuedPointOfDvrLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformationsSupplement
section

open NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LiftsPoints (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w}
    [CommRing S₁] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → 1 ≤ N → ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O) (β : Fin nB → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) → (∀ b, V.v (β b) ≤ 1) →
    ∃ J : S₁ →+* WittVector p O, J.comp G.ι₁ = j ∧ (∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (J G.FFn) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N (j.comp B.L.Φ) β (J.comp G.ψ)

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformationsSupplement
