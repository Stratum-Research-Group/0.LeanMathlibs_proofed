import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {m : ℕ} {t : Fin m → Λ}

def IsRigidOnNaturalChartsOfMonomialBase (p : ℕ) [Fact p.Prime] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace Λ K') {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ R (D : NaturalChartAtPoint p F₀ N X' V R), IsMonomialBaseLift D.B → IsRigidAt Vp D.B N
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def BallPointIsOpenMoveOfMonomialBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), IsMonomialBaseLift D.B → ∀ (P₁ : UntiltPoint Vp Λ K' t) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O)
    (τB : Fin D.cB.n → O) (ρ : O) (ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)),
    P₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P₁ j₁ τ₁ → IsLift Vp D.cB.C (j₁.comp D.B.L.Φ) τB →
    Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) →
    Vp.v ρ = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ^ N →
    ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h → (∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s)) →
    (∀ i, ιB (D.cB.C.coord i) = MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.coord i))) +
        MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.logFactor i)) * WittVector.teichmuller p ρ) *
          MvPowerSeries.X (Fin.castAdd l i)) →
    ∀ (ε : Fin (D.cB.n + l) → O) (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint Vp ε ψ →
      ∃ Q : UntiltPoint Vp Λ K' t, Q.ξ = ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P₁ Q true ∧
        (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
          ∃ hs : algebraMap K K' (a : K) ∈ Q.R,
            Q.η ⟨_, hs⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (ψ (ιB sB)))) ∧
        ∀ a, ∃ ha : X'.v a ∈ Q.R, Q.η ⟨_, ha⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _
          (ψ (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a)))))

def ExistsWindowDataOfMonomialBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), IsMonomialBaseLift D.B → ∀ (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O),
    IsLift Vp D.c.C j₁ τ₁ → IsDistinguished Vp (j₁ (D.c.C.definingEquation p)) → Nonempty (WindowData D Vp N j₁ τ₁)

def ExistsWindowMapOfMonomialBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), IsMonomialBaseLift D.B → ∀ (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O),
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

def IsRigidAtChartsOfDenominatorsOfMonomialBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), IsMonomialBaseLift D.B → IsRigidAt Vp D.B N

def IsRigidOnNaturalChartsOfMonomialBaseOfRigidAt : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ → IsRigidAtChartsOfDenominatorsOfMonomialBase Λ p κ red s t φ → IsRigidOnNaturalChartsOfMonomialBase p F₀ N X' V Vp

def WindowMapOfWindowDataAndReading : Prop := ExistsWindowDataOfMonomialBase Λ p κ red s t φ → ExistsWindowMapOfWindowData Λ p t → (∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB], BaseLiftReadAtBallPoint Vp nB l SB) → ExistsWindowMapOfMonomialBase Λ p κ red s t φ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
