import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

structure TiltPairWithGenerators (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (jj : ℕ) where
  F : EquivariantBoundaryVariety Λ K jj
  Fb : EquivariantBoundaryVariety kb Kb jj
  ch : Set (FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
  snc : ∀ R ∈ F.X, IsSncAt (pullback F.X F.π) R
  sncb : ∀ R ∈ Fb.X, IsSncAt (pullback Fb.X Fb.π) R
  chR : ∀ D ∈ ch, IsNormalAffineChart D.R ∧ spec D.R ⊆ F.X ∧
    ∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}
  chRb : ∀ D ∈ ch, IsNormalAffineChart D.Rb ∧ spec D.Rb ⊆ Fb.X ∧
    ∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}
  cov : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ D ∈ ch, R ∈ spec D.R
  covb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∃ D ∈ ch, R ∈ spec D.Rb
  indep : ∀ D ∈ ch, ∀ D' ∈ ch, ∀ (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb), D.Corresponds V P τP →
    (∃ j, D'.IsChartLiftOf V P j) → (∃ τ, D'.IsChartTiltOf V τP τ) → D'.Corresponds V P τP

def TiltPairWithGenerators.Corresponds {V : PerfectCompleteValuation p O} {jj : ℕ} (T : TiltPairWithGenerators V Λ K kb Kb jj) (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb) :
    Prop := ∃ D ∈ T.ch, D.Corresponds V P τP

end

def IsCenterOfUntiltPoint {V : PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]
    (W : PointSpace Λ K) (P : UntiltPoint V Λ K) (R : Subalgebra Λ K) : Prop :=
  R ∈ W ∧ ∃ w : LocalSeminorm Λ K, P.LiesOver w ∧ w.IsCentredAt R
def IsCenterOfTiltPoint {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
    (W : PointSpace kb Kb) (τP : TiltPoint V kb Kb) (R : Subalgebra kb Kb) : Prop :=
  R ∈ W ∧ ∃ w : LocalSeminorm kb Kb, τP.LiesOver w ∧ w.IsCentredAt R

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
