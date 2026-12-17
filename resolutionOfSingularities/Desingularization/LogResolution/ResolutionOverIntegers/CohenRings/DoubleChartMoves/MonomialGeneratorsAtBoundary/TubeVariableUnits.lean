import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ReadingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.PointReadingUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidue

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity (ZariskiChart untiltTube)

universe u

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}

theorem isUnit_var_of_mem_tube {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') {V : PointSpace Λ K'} (Q : UntiltPoint Vp Λ K' t)
    (hQ : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V) (i : Fin l) : IsUnitIn Q.R (X'.v i) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.PointSeminormEvaluation.isUnitIn_var_of_one_mem_boundaryIdeal X' Q hQ.1 hQ.2.1 i

theorem exists_eq_div_of_mem {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') {V : PointSpace Λ K'}
    (cB : ZariskiChart p F₀.π F₀.X) (Q : UntiltPoint Vp Λ K' t) (hQ : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V)
    (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ Q.R) (y : K) (hy : algebraMap K K' y ∈ Q.R) :
    ∃ a b : cB.A, IsUnitIn Q.R (algebraMap K K' (b : K)) ∧ y = (a : K) / (b : K) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.PointSeminormEvaluation.exists_eq_div_of_algebraMap_mem_support X' cB Q hQ.1 hQ.2.1 hcB y hy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidue
