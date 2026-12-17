import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u
section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ}
  {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

def LocalExpansionDataOnChartAt.toChartDatum {r' : ℕ} {R : Subalgebra Λ K'} (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R) : LocalExpansionDataAt p F₀ N X' V Vp R :=
  { c := D.c, cB := D.cB, B := D.B, r' := r', τL := D.τL, mem := D.mem, hΦ := D.hΦ, hv := D.hv, t0 := D.t0,
    fixes_baseLift := D.expansion_fixes_base, inv := D.tinv, add := D.add, pt := D.pt }

def GradedLocalExpansionDataAt.toWeakerDatum {r' : ℕ} {R : Subalgebra Λ K'} (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R) : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R :=
  ⟨D.toGradedChartAtPoint, D.mono, D.τL, D.t0, D.expansion_fixes_base, D.tinv, D.add, D.pt, D.rigid⟩

theorem HasChartLocalExpansionDataOnBoundary.hasLocalExpansionDataOnBoundary (h : HasChartLocalExpansionDataOnBoundary p F₀ N X' V Vp) : HasLocalExpansionDataOnBoundary p F₀ N X' V Vp := fun R hR h1 =>
  let ⟨_, ⟨D⟩⟩ := h R hR h1; ⟨D.toChartDatum⟩

theorem hasChartLocalExpansionDataOnBoundary_of_graded (h : HasGradedLocalExpansionDataOnBoundary p F₀ N X' V Vp) : HasChartLocalExpansionDataOnBoundary p F₀ N X' V Vp := fun R hR h1 =>
  let ⟨D⟩ := h 0 R hR h1; ⟨0, ⟨D.toWeakerDatum⟩⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
