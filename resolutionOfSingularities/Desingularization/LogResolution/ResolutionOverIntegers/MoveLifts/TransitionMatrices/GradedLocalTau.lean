import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime]

structure GradedLocalTau (F₀ : EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (r' : ℕ) (R : Subalgebra k K')
    extends GradedDeformationAt p F₀ N X' V R where
  mono : IsMonomialBaseLift B
  xsR : ∀ i ∈ c.C.xs, ((c.σ (c.C.coord i) : c.A) : K') ∈ nonUnitsIn R
  τL : LocalTorsorMap p c.C r' cB.n
  isNat : IsTorsorMapOfDeformation G τL
  t0 : IsIdOnZeroSection τL
  fixes_base : FixesTorsorCoordsAndBase B τL
  fixu : FixesUnusedVars τL
  tinv : HasInvolution τL
  add : AdditivityRing τL
  pt : TransportsPoints Vp B N τL
  rigid : IsRigidOverBase Vp B N

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
