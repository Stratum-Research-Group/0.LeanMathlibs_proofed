import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (toricChart FrameOverBase IsBase boundaryTube)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def chartElement {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (a : c.A) : K' :=
  algebraMap K K' ((a : c.A) : K)

noncomputable def chartBoundaryGenerator {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) : K' :=
  chartElement c (∏ i, c.xA i ^ c.C.α i)
end

variable (k : Type u) [CommRing k]

def ClosedMoveOfLiftInBall [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
    TubeCoveredByUntiltPoints V t X'.F →
  ∀ (c : ZariskiChart p F₀.π F₀.X) (P : UntiltPoint V k K' t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X → IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ →
    ∀ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j' τ' → IsDistinguished V (j' (c.C.definingEquation p)) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' ≤ Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) →
      ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false ∧ IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
