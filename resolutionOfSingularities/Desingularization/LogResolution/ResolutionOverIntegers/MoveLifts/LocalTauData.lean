import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime]

structure LocalTauData (F₀ : EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (R : Subalgebra k K') where
  c : BoundaryZariskiChart p (pullback X'.F.X X'.F.π) V
  cB : BoundaryZariskiChart p F₀.π F₀.X
  B : BaseChartLift p cB.C l c.C
  r' : ℕ
  τL : LocalTorsorMap p c.C r' cB.n
  mem : R ∈ spec c.A
  hΦ : ∀ sB, ((c.σ (B.L.Φ sB) : c.A) : K') = algebraMap K K' ((cB.σ sB : cB.A) : K)
  hv : ∀ a, ((c.σ (B.v a) : c.A) : K') = X'.v a
  t0 : IsIdOnZeroSection τL
  fixesBase : FixesTorsorCoordsAndBase B τL
  inv : HasInvolution τL
  add : AdditivityRing τL
  pt : TransportsPoints Vp B N τL

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
