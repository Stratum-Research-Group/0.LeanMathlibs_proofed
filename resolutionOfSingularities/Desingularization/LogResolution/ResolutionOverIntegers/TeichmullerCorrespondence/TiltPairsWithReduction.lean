import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsReductionCompatible {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (_V : PerfectCompleteValuation p O) (red : Λ →+* kb) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) : Prop :=
  (∀ a : Λ, algebraMap kb O (red a) = WittVector.constantCoeff (algebraMap Λ (WittVector p O) a)) ∧
  (∀ a : Λ, D.algkb (red a) = Ideal.Quotient.mk _ (D.algΛ a)) ∧
  (∀ f g : Λ →+* (WittVector p O), WittVector.constantCoeff.comp f = WittVector.constantCoeff.comp g → f = g)

structure TiltPairWithReduction (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (jj : ℕ)
    extends TiltPairWithGenerators V Λ K kb Kb jj where
  red : Λ →+* kb
  red_onto : Function.Surjective red
  compat : ∀ D ∈ ch, IsReductionCompatible V red D

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
