import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedLiftUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.AdaptedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

def UnramifiedRigidityModT (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra k K) (T : A)
  (p : LocalPresentation k K), (∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f)) →
  ∀ (P' E' : Type u) [CommRing P'] [CommRing E'] [Algebra P' E'] [Algebra.FormallyUnramified P' E']
    (σ : E' →+* A ⧸ Ideal.span {T}), p.τ (T : K) = MvPowerSeries.C (T : K) →
  (∀ x : P', ∃ a : A, Ideal.Quotient.mk _ a = σ (algebraMap P' E' x) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A T (p.τ a) a) →
  ∀ a : A, Ideal.Quotient.mk _ a ∈ σ.range → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A T (p.τ a) a

def IsGeneratedModTUpToUnits {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (T : A) {E : ℕ} (ω : Fin E → K)
    (S : Set (A ⧸ Ideal.span {T})) : Prop :=
  ∀ f : A ⧸ Ideal.span {T}, ∃ v w, IsUnit w ∧ f * w = v ∧
    v ∈ Algebra.adjoin k (S ∪ {y | ∃ b, ∃ a : A, (a : K) = ω b ∧ y = Ideal.Quotient.mk (Ideal.span {T}) a}) ∧
    w ∈ Algebra.adjoin k (S ∪ {y | ∃ b, ∃ a : A, (a : K) = ω b ∧ y = Ideal.Quotient.mk (Ideal.span {T}) a})

def MixedOpenOfGeneratedModT (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra k K) {r : ℕ}
  (C : MixedCoordinates K r) (T : A) (p : LocalPresentation k K), (∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f)) →
  ∀ (P' E' : Type u) [CommRing P'] [CommRing E'] [Algebra P' E'] [Algebra.FormallyUnramified P' E'] [Algebra k E']
    (σ : E' →ₐ[k] A ⧸ Ideal.span {T}), p.τ (T : K) = MvPowerSeries.C (T : K) →
  (∀ x : P', ∃ a : A, Ideal.Quotient.mk _ a = σ (algebraMap P' E' x) ∧ CoeffsCongrMod A T (p.τ a) a) →
  IsGeneratedModTUpToUnits A T C.ω (Set.range σ) → TiltFrameReduction.IsGeneratedByInvariantModT A C (T : K) p

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
