import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.WindowMaps
section

open NNReal

universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ExistsWindowMap : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ}
  (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstructionHyp k K K' p F₀ N X' V O Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsGradedFractionOfBaseIn k →
  ∀ R (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.c.C j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (D.c.C.equation p)) →
    ∃ (m : ℕ) (I : Ideal (MvPowerSeries (Fin m) (WittVector p O))) (κ : D.c.S →+* MvPowerSeries (Fin m) (WittVector p O) ⧸ I),
      κ (D.c.C.equation p) = 0 ∧
      (∀ s, ∃ g : MvPowerSeries (Fin m) (WittVector p O), Ideal.Quotient.mk I g = κ s ∧ MvPowerSeries.constantCoeff g = j₁ s) ∧
      (∀ i, ∃ g : MvPowerSeries (Fin m) (WittVector p O), Ideal.Quotient.mk I (MvPowerSeries.C (j₁ (D.c.C.coord i)) + MvPowerSeries.C (j₁ (D.c.C.logCoordOrOne i)) * g) =
        κ (D.c.C.coord i) ∧ MvPowerSeries.constantCoeff g = 0) ∧
      ∀ (j₂ : D.c.S →+* WittVector p O) (τ₂ : Fin D.c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.c.C j₂ τ₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (D.c.C.equation p)) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear Vp D.cB.C N (j₁.comp D.B.L.Φ) (j₂.comp D.B.L.Φ) (fun a => j₁ (D.B.v a)) (fun a => j₂ (D.B.v a))
          (Vp.v (∏ i, τ₁ i ^ D.c.C.α i)) →
        ∃ (ε : Fin m → O) (ψ : MvPowerSeries (Fin m) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ∧
          ∀ s (g : MvPowerSeries (Fin m) (WittVector p O)), Ideal.Quotient.mk I g = κ s → j₂ s - ψ g ∈ Ideal.span {j₂ (D.c.C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsNearOfWindowReading : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j₁ j₂ : S →+* WittVector p O)
  (τ₁ τ₂ : Fin n → O) (m : ℕ) (I : Ideal (MvPowerSeries (Fin m) (WittVector p O)))
  (κ : S →+* MvPowerSeries (Fin m) (WittVector p O) ⧸ I) (ε : Fin m → O)
  (ψ : MvPowerSeries (Fin m) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j₂ τ₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (C.equation p)) →
  (∀ s, ∃ g : MvPowerSeries (Fin m) (WittVector p O), Ideal.Quotient.mk I g = κ s ∧ MvPowerSeries.constantCoeff g = j₁ s) →
  (∀ i, ∃ g : MvPowerSeries (Fin m) (WittVector p O), Ideal.Quotient.mk I (MvPowerSeries.C (j₁ (C.coord i)) + MvPowerSeries.C (j₁ (C.logCoordOrOne i)) * g) = κ (C.coord i) ∧
    MvPowerSeries.constantCoeff g = 0) →
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τ₁ i ^ C.α i) →
  (∀ s (g : MvPowerSeries (Fin m) (WittVector p O)), Ideal.Quotient.mk I g = κ s → j₂ s - ψ g ∈ Ideal.span {j₂ (C.equation p)}) →
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₂ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C j₁ j₂ ≤ Vp.v (∏ i, τ₁ i ^ C.α i)

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.WindowMaps
