import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsWindowMap : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O),
    IsLift Vp D.c.C j₁ τ₁ → IsDistinguished Vp (j₁ (D.c.C.definingEquation p)) →
    ∃ (m : ℕ) (I : Ideal (MvPowerSeries (Fin m) (WittVector p O)))
      (κw : D.c.S →+* MvPowerSeries (Fin m) (WittVector p O) ⧸ I),
      κw (D.c.C.definingEquation p) = 0 ∧
      (∀ s, ∃ g : MvPowerSeries (Fin m) (WittVector p O), Ideal.Quotient.mk I g = κw s ∧
        MvPowerSeries.constantCoeff g = j₁ s) ∧
      (∀ i, ∃ g : MvPowerSeries (Fin m) (WittVector p O),
        Ideal.Quotient.mk I (MvPowerSeries.C (j₁ (D.c.C.coord i)) + MvPowerSeries.C (j₁ (D.c.C.logFactor i)) * g) =
          κw (D.c.C.coord i) ∧ MvPowerSeries.constantCoeff g = 0) ∧
      ∀ (j₂ : D.c.S →+* WittVector p O) (τ₂ : Fin D.c.n → O), IsLift Vp D.c.C j₂ τ₂ → IsDistinguished Vp (j₂ (D.c.C.definingEquation p)) →
        IsSimilar Vp D.cB.C N (j₁.comp D.B.L.Φ) (j₂.comp D.B.L.Φ) (fun a => j₁ (D.B.v a)) (fun a => j₂ (D.B.v a))
          (Vp.v (∏ i, τ₁ i ^ D.c.C.α i)) →
        ∃ (ε : Fin m → O) (ψ : MvPowerSeries (Fin m) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
          IsOpenUnitBallPoint Vp ε ψ ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ∧
          ∀ s (g : MvPowerSeries (Fin m) (WittVector p O)), Ideal.Quotient.mk I g = κw s →
            j₂ s - ψ g ∈ Ideal.span {j₂ (D.c.C.definingEquation p)}

end

def IsNearOfWindowReading : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (n : ℕ) (S : Type u) [CommRing S] (C : StrictLogChart p n S) (j₁ j₂ : S →+* WittVector p O)
  (τ₁ τ₂ : Fin n → O) (m : ℕ) (I : Ideal (MvPowerSeries (Fin m) (WittVector p O)))
  (κw : S →+* MvPowerSeries (Fin m) (WittVector p O) ⧸ I) (ε : Fin m → O)
  (ψ : MvPowerSeries (Fin m) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
  IsLift Vp C j₁ τ₁ → IsLift Vp C j₂ τ₂ → IsDistinguished Vp (j₁ (C.definingEquation p)) → IsDistinguished Vp (j₂ (C.definingEquation p)) →
  (∀ s, ∃ g : MvPowerSeries (Fin m) (WittVector p O), Ideal.Quotient.mk I g = κw s ∧
    MvPowerSeries.constantCoeff g = j₁ s) →
  (∀ i, ∃ g : MvPowerSeries (Fin m) (WittVector p O),
    Ideal.Quotient.mk I (MvPowerSeries.C (j₁ (C.coord i)) + MvPowerSeries.C (j₁ (C.logFactor i)) * g) = κw (C.coord i) ∧
    MvPowerSeries.constantCoeff g = 0) →
  IsOpenUnitBallPoint Vp ε ψ → Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τ₁ i ^ C.α i) →
  (∀ s (g : MvPowerSeries (Fin m) (WittVector p O)), Ideal.Quotient.mk I g = κw s →
    j₂ s - ψ g ∈ Ideal.span {j₂ (C.definingEquation p)}) →
  IsNear Vp C j₁ j₂ ∧ chartDistance Vp C j₁ j₂ ≤ Vp.v (∏ i, τ₁ i ^ C.α i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
