import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.GradedTrdegHomogeneousBasis
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def GradedSurjectionTrdegFormula : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (G : TorusGrading k K j) (G' : TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K'),
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) →
  G'.effectiveDimension ≤ G.effectiveDimension ∧ Algebra.trdeg k K' = G'.effectiveDimension + G'.rank

variable {k}

theorem trdeg_eq_effectiveDimension_add_rank {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) :
    Algebra.trdeg k K = G.effectiveDimension + G.rank :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedTranscendenceDegree.trdeg_eq_effectiveDimension_add_rank G

theorem GradedTranscendenceDegree.effectiveDimension_le_of_lift {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
    (G : TorusGrading k K j) (G' : TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K')
    (hlift : ∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) : G'.effectiveDimension ≤ G.effectiveDimension := by
  classical
  rw [TorusGrading.effectiveDimension, TorusGrading.effectiveDimension, GradedTranscendenceDegree.adjoin_component_zero, GradedTranscendenceDegree.adjoin_component_zero]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (GradedTranscendenceDegree.degreeZeroField G')
  have hlift0 : ∀ x : s, ∃ f : R, (f : K) ∈ G.pc 0 ∧ ρ f = ((x : GradedTranscendenceDegree.degreeZeroField G') : K') :=
    fun x => hlift 0 _ (x : GradedTranscendenceDegree.degreeZeroField G').2
  choose f hf0 hf using hlift0
  have i1 : AlgebraicIndependent k (fun x : s => ((x : GradedTranscendenceDegree.degreeZeroField G') : K')) :=
    hs.1.map' (f := (GradedTranscendenceDegree.degreeZeroField G').val) Subtype.val_injective
  have i2 : AlgebraicIndependent k f := by
    apply AlgebraicIndependent.of_comp ρ
    have : (ρ ∘ f) = fun x : s => ((x : GradedTranscendenceDegree.degreeZeroField G') : K') := funext hf
    rw [this]; exact i1
  have i3 : AlgebraicIndependent k (fun x : s => ((f x : R) : K)) :=
    i2.map' (f := R.val) Subtype.val_injective
  let g : s → GradedTranscendenceDegree.degreeZeroField G := fun x => ⟨f x, hf0 x⟩
  have i4 : AlgebraicIndependent k g := AlgebraicIndependent.of_comp (GradedTranscendenceDegree.degreeZeroField G).val i3
  rw [← hs.cardinalMk_eq_trdeg]
  exact i4.cardinalMk_le_trdeg

variable (k)

theorem gradedSurjectionTrdegFormula : GradedSurjectionTrdegFormula k := by
  intro K K' _ _ _ _ j G G' R ρ _ hlift
  exact ⟨GradedTranscendenceDegree.effectiveDimension_le_of_lift G G' R ρ hlift, trdeg_eq_effectiveDimension_add_rank G'⟩

theorem residueGradingTrdeg : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ResidueGradingTrdeg k := by
  intro K K' _ _ _ _ j F G' R ρ _ hs hlift
  exact gradedSurjectionTrdegFormula k K K' j F.G G' R ρ hs hlift

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
