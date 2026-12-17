import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ChartTransitions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.BaseMoveIdentityPrinciple
section

open NNReal

universe u w

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'}
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.BaseMovesClose {r₁ r₂ : ℕ} {R₁ R₂ : Subalgebra k K'} (D₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedLocalTau p F₀ N X' V Vp r₁ R₁) (D₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedLocalTau p F₀ N X' V Vp r₂ R₂)
    [Algebra k (WittVector p O)] (j₁ : D₁.c.S →+* WittVector p O) (j₂ : D₂.c.S →+* WittVector p O)
    (β : Fin D₁.cB.n → O) (β' : Fin D₂.cB.n → O) (ϖ : ℝ≥0) : Prop :=
  ∀ (jb : D₁.cB.S →+* WittVector p O) (jb' : D₂.cB.S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift Vp D₁.cB.C N (j₁.comp D₁.B.L.Φ) β jb → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift Vp D₂.cB.C N (j₂.comp D₂.B.L.Φ) β' jb' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jb (D₁.cB.C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jb' (D₂.cB.C.equation p)) →
    ∀ (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (τb : Fin D₁.cB.n → O) (j'' : D₂.cB.S →+* WittVector p O) (τ'' : Fin D₂.cB.n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift D₁.cB (AlgHom.id k K) Q jb τb → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift D₂.cB (AlgHom.id k K) Q j'' τ'' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp jb' j'' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D₂.cB.C jb' j'' ≤ ϖ ^ (N + 1)
end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.IsDVRLike {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {C : Type w} [CommRing C] (φ : C →+* O) (f : C) (M : ℕ) : Prop :=
  ∀ c : C, V.v (φ c) = 1 ∨ V.v (φ c) ^ M ≤ V.v (φ f)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.BaseMoveIdentityPrinciple
