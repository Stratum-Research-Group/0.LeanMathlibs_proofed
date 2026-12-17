import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def TiltPoint.IsLinearOverBase {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra kb O]
    (τP : TiltPoint V kb Kb) : Prop :=
  ∀ a : kb, ∀ h : algebraMap kb Kb a ∈ τP.R,
    τP.η ⟨algebraMap kb Kb a, h⟩ = algebraMap O (FractionRing O) (algebraMap kb O a)

structure TiltPairWithChartBasis (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (jj : ℕ)
    extends TiltPairWithReduction V Λ K kb Kb jj where
  basis : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∀ O' : PointSpace Λ K, IsOpenSubspace O' F.X → R ∈ O' →
    ∃ D ∈ ch, R ∈ spec D.R ∧ spec D.R ⊆ O'
  basisb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∀ Ob : PointSpace kb Kb, IsOpenSubspace Ob Fb.X → R ∈ Ob →
    ∃ D ∈ ch, R ∈ spec D.Rb ∧ spec D.Rb ⊆ Ob

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
