import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMapsSupplement
section

open NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

variable {p}

variable {nB r' : ℕ} {SB : Type w'} [CommRing SB]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {nB r' : ℕ} {SB : Type w'} [CommRing SB]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityModReduction (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (j : S →+* WittVector p O) (τ₀ ξ : Fin n → O) (ξe : Fin r' → O) (β β' : Fin nB → O)
    (ρ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}) (ρ₁ ρ₂ ρ₃ : Localization.Away τL.h →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ₀ ξ → (∀ e, V.v (ξe e) = 1) → (∀ b, V.v (β b) ≤ 1) → (∀ b, V.v (β' b) ≤ 1) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C j ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) ρ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL ρ β ρ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL (ρ₁.comp τL.tau) β' ρ₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL ρ (β + β') ρ₃ →
    ρ₂.comp τL.tau = ρ₃.comp τL.tau

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.InvolutionOfAdditivity (p : ℕ) [Fact p.Prime] (n nB r' : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB), _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsIdOnZeroSection τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityRing τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasInvolution τL

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMapsSupplement
