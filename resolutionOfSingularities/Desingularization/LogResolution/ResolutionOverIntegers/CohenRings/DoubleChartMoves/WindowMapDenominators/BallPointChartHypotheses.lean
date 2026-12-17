import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPointsOfMonomialBase
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallPointCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (normalizedBlowupChart)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ}

def baseChartAdjoinVariables (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : ZariskiChart p F₀.π F₀.X) : Subalgebra Λ K' :=
  Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v)
end

section
variable (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → Λ)

def ExistsRingHomFromAdjoinVariables : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (cB : ZariskiChart p F₀.π F₀.X) (Q : Type u) [CommRing Q] (ιB : cB.S →+* Q) (gv : Fin l → Q), ιB (cB.C.definingEquation p) = 0 →
  ∃ ι0 : baseChartAdjoinVariables X' cB →+* Q,
    (∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
      ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' cB, ι0 ⟨_, hs⟩ = ιB sB) ∧
    ∀ a, ∃ ha : X'.v a ∈ baseChartAdjoinVariables X' cB, ι0 ⟨_, ha⟩ = gv a
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsNormalizedBlowupChartAtCenter : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), IsMonomialBaseLift D.B → ∀ (P₁ : UntiltPoint Vp Λ K' t) (j₁ : D.c.S →+* WittVector p O)
    (τ₁ : Fin D.c.n → O), P₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P₁ j₁ τ₁ →
  ∃ (r : ℕ) (f w : Fin (r + 1) → K') (e : Fin (r + 1) → Fin D.cB.n → ℕ) (b : Fin (r + 1) → Fin l → ℕ) (u : K')
    (A : Subalgebra Λ K'),
    (∀ i, w i ∈ baseChartAdjoinVariables X' D.cB ∧ w i ∈ P₁.R ∧ P₁.seminorm (w i) = 1) ∧ (∀ i, ∀ j ∉ D.cB.C.xs, e i j = 0) ∧
    (∀ i, f i = w i * (algebraMap K K' ((∏ j, D.cB.xA j ^ e i j : D.cB.A) : K) * ∏ a, X'.v a ^ b i a)) ∧
    f 0 ≠ 0 ∧ P₁.seminorm (f 0) ≠ 0 ∧ (∀ i, P₁.seminorm (f i) ≤ P₁.seminorm (f 0)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f ≤ P₁.R ∧ (∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f, P₁.seminorm x ≤ 1) ∧
    u ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f ∧ P₁.seminorm u = 1 ∧
    baseChartAdjoinVariables X' D.cB ≤ A ∧ A ≤ Algebra.adjoin Λ ((Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f : Set K') ∪ {u⁻¹}) ∧
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ X'.F.X

def MonomialNormPreservedAtBallPoints : Prop := FrobeniusLiftBase Λ p κ red s t φ →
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
      ∀ ι0 : baseChartAdjoinVariables X' D.cB →+* (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h}),
        (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
          ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, hs⟩ = Ideal.Quotient.mk _ (ιB sB)) →
        (∀ a, ∃ ha : X'.v a ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, ha⟩ = Ideal.Quotient.mk _
          (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a)))) →
        ∀ (w : K') (e : Fin D.cB.n → ℕ) (b : Fin l → ℕ), w ∈ baseChartAdjoinVariables X' D.cB → w ∈ P₁.R → P₁.seminorm w = 1 →
          (∀ j ∉ D.cB.C.xs, e j = 0) → ∀ (ha : w * (algebraMap K K' ((∏ j, D.cB.xA j ^ e j : D.cB.A) : K) * ∏ a, X'.v a ^ b a) ∈ baseChartAdjoinVariables X' D.cB)
          (g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)), Ideal.Quotient.mk _ g = ι0 ⟨_, ha⟩ →
          (untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) : ℝ) = P₁.seminorm (w * (algebraMap K K' ((∏ j, D.cB.xA j ^ e j : D.cB.A) : K) * ∏ a, X'.v a ^ b a))

def UnitsPreservedAtBallPoints : Prop := FrobeniusLiftBase Λ p κ red s t φ →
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
      ∀ ι0 : baseChartAdjoinVariables X' D.cB →+* (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h}),
        (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
          ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, hs⟩ = Ideal.Quotient.mk _ (ιB sB)) →
        (∀ a, ∃ ha : X'.v a ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, ha⟩ = Ideal.Quotient.mk _
          (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a)))) →
        ∀ {r : ℕ} (f : Fin (r + 1) → K'), (∀ i, f i ∈ baseChartAdjoinVariables X' D.cB) → f 0 ≠ 0 → (f 0 ∈ P₁.R → P₁.seminorm (f 0) ≠ 0) →
        Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f ≤ P₁.R → (∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f, P₁.seminorm x ≤ 1) →
        ∀ κb : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f →+* (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h}),
        (∀ (y : K') (hy : y ∈ baseChartAdjoinVariables X' D.cB) (hy' : y ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f), κb ⟨y, hy'⟩ = ι0 ⟨y, hy⟩) →
        ∀ (x : K') (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f), P₁.seminorm x = 1 →
          ∀ g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O), Ideal.Quotient.mk _ g = κb ⟨x, hx⟩ →
          untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) = 1

def ChartReadingBallPointOfHypotheses : Prop := ExistsRingHomFromAdjoinVariables Λ p t → ExistsNormalizedBlowupChartAtCenter Λ p κ red s t φ → MonomialNormPreservedAtBallPoints Λ p κ red s t φ → UnitsPreservedAtBallPoints Λ p κ red s t φ → ExistsChartReadingBallPointOfMonomialBase Λ p κ red s t φ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
