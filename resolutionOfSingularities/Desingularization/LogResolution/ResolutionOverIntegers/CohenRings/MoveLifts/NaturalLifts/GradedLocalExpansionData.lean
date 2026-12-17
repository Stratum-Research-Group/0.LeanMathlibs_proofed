import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

structure GradedLocalExpansionDataAt (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (r' : ℕ) (R : Subalgebra Λ K')
    extends NaturalChartAtPoint p F₀ N X' V R where
  mono : IsMonomialBaseLift B
  xsR : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K') ∈ nonUnitsIn R
  τL : LocalTranslation p c.C r' cB.n
  isNat : IsTauOfNaturalChart G τL
  t0 : IdentityOnZeroSection τL
  expansion_fixes_base : FixesTorsorCoords B τL
  fixu : FixesUnusedVars τL
  tinv : ExistsNegInvolution τL
  add : AdditivityRing τL
  pt : MoveIsPointWithReduction Vp B N τL
  rigid : IsRigidAt Vp B N

def HasGradedLocalExpansionDataOnBoundary (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (r' : ℕ), ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → Nonempty (GradedLocalExpansionDataAt p F₀ N X' V Vp r' R)

def NaturalChartsCoverBoundary (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') : Prop :=
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → ∃ D : NaturalChartAtPoint p F₀ N X' V R, IsMonomialBaseLift D.B ∧
    ∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn R
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
