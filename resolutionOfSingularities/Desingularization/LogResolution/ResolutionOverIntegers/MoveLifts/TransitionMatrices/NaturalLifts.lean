import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.EssentialFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

structure InjectiveNaturalLift {C : LogChart n S} {CB : LogChart nB SB} (B : BaseChartLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    extends DeformationData p B N S₁ where
  c3inj : ∀ y : MvPolynomial (Fin nB) S,
    MvPolynomial.eval₂Hom ι₁ bv y ∈ Ideal.span (Set.range fun i => ι₁ (baseMonomialPow p B N) * bv i) →
    y ∈ Ideal.span (Set.range fun i => MvPolynomial.C (baseMonomialPow p B N) * (MvPolynomial.X i : MvPolynomial (Fin nB) S))
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n nB l r' : ℕ}

def IsMonomialBaseLift {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB] {C : LogChart n S} {CB : LogChart nB SB}
    (B : BaseChartLift p CB l C) : Prop :=
  ∀ a, ∀ i ∉ C.xs, B.av a i = 0

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
