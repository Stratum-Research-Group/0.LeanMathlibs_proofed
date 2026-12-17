import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def PointsOverDoubleChartAreCentred (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ {mt : ℕ} (t : Fin mt → Λ) {Kh kb Kb : Type u} [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh] [CommRing kb] [Field Kb]
    [Algebra kb Kb] {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair Vp Λ Kh kb Kb t jj) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb),
    D ∈ T.ch → ∀ P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t, P' ∈ boundaryPoints (Vp := Vp) (t := t) T.F (spec D.R) →
      (∀ x : D.R, (x : Kh) ∈ P'.R) ∧ (∀ x : D.R, P'.seminorm (x : Kh) ≤ 1) ∧
      0 < P'.seminorm ((D.πR : D.R) : Kh) ∧ P'.seminorm ((D.πR : D.R) : Kh) < 1

def ExistsCorrespondingTiltPointOverChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (red : Λ →+* kb) {e mt : ℕ} {s : Fin e → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ},
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ → Function.Surjective red →
  ∀ {Kh Kb : Type u} [Field Kh] [Algebra Λ Kh] [Field Kb] [Algebra kb Kb] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsReductionCompatible Vp red D → ∀ P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t, (∀ x : D.R, (x : Kh) ∈ P'.R) →
    (∀ x : D.R, P'.seminorm (x : Kh) ≤ 1) → 0 < P'.seminorm ((D.πR : D.R) : Kh) → P'.seminorm ((D.πR : D.R) : Kh) < 1 →
    ∃ τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb, D.Corresponds Vp P' τP ∧ τP.R ∈ spec D.Rb ∧ (∀ x : D.Rb, ∃ c : O, HasValue Vp τP x c) ∧
      ∃ c : O, HasValue Vp τP ((D.πRb : D.Rb) : Kb) c ∧ c ≠ 0 ∧ Vp.v c < 1

def ConstantCoeffValueEqOneOverChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (K : Type u) [Field K] [Algebra kb K]
    (E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductExtension CD K) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb), (∀ x : CD.D.Rb, ∃ c : O, HasValue Vp τP x c) →
    (∃ c : O, HasValue Vp τP (CD.D.πRb : TD.Kb) c ∧ Vp.v c < 1) →
    ∀ (P : MvPolynomial (Fin E.N1) TD.Kb) (Pc : MvPolynomial (Fin E.N1) O), (∀ d, P.coeff d ∈ CD.D.Rb) →
      MvPolynomial.aeval E.β (MvPolynomial.map E.ib.toRingHom P) = E.h → (∀ d, HasValue Vp τP (P.coeff d) (Pc.coeff d)) →
      Vp.v (MvPolynomial.eval (0 : Fin E.N1 → O) Pc) = 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
