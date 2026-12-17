import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoherentTiltPairs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncLogCoordinates
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR) : Prop := ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsMatchedSncLogCoordinates (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb),
    Function.Bijective D.ι → Function.Bijective D.ιb → D.algΛ.FiniteType →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ F.X → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb ⊆ Fb.X → Function.Surjective red →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D →
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πRb : D.Rb) : Kb)}) →
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R) → (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π) R) →
    D.IsMatchedWithPolyCondition V T Tb →
    ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb),
      D.Corresponds V P τP →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P R →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) τP Rb →
      (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R →
      ∃ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R)) (Cb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π Rb)) (h : C.r = Cb.r),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates C ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates Cb ∧
        ∀ (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R' : Subalgebra Λ K) (Rb' : Subalgebra kb Kb), D.Corresponds V P' τP' →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P' R' →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) τP' Rb' → R ≤ R' →
          ∀ i : Fin C.r, P'.seminorm ((C.e i : Kˣ) : K) = τP'.seminorm ((Cb.e (Fin.cast h i) : Kbˣ) : Kb)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncLogCoordinates
