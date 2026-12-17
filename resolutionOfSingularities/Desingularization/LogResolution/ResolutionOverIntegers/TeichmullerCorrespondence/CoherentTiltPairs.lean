import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure CoherentTiltPair (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (jj : ℕ)
    extends TiltPairWithChartBasis V Λ K kb Kb jj where
  cohere : ∀ D ∈ ch, ∀ D' ∈ ch, ∀ (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb), D'.Corresponds V P τP →
    ((∃ j, D.IsChartLiftOf V P j) ↔ (∃ τ, D.IsChartTiltOf V τP τ))
  basis2 : ∀ D ∈ ch, ∀ (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb), D.Corresponds V P τP →
    ∀ (O' : PointSpace Λ K) (Ob : PointSpace kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb),
    IsOpenSubspace O' F.X → IsOpenSubspace Ob Fb.X → IsCenterOfUntiltPoint F.X P R → IsCenterOfTiltPoint Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
    ∃ D' ∈ ch, D'.Corresponds V P τP ∧ spec D'.R ⊆ O' ∧ spec D'.Rb ⊆ Ob

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
