import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

def IsGeneratedByInvariantModT {κ K : Type u} [Field κ] [Field K] [Algebra κ K] (A : Subalgebra κ K) {r : ℕ} (C : MixedCoordinates K r) (T : K)
    (p : LocalPresentation κ K) : Prop :=
  ∃ U : Set K, U ⊆ A ∧ (∀ c : κ, algebraMap κ K c ∈ U) ∧ (∀ x ∈ U, CoeffsCongrMod A T (p.τ x) x) ∧
    ∀ f ∈ A, ∃ v ∈ Subring.closure (U ∪ Set.range C.ω), ∃ w ∈ Subring.closure (U ∪ Set.range C.ω),
      (∃ w' ∈ A, w * w' - 1 ∈ spanIn A {T}) ∧ f * w - v ∈ spanIn A {T}

def AdaptedToChartOfInvariantModT (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] (A : Subalgebra κ K)
  {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : LocalPresentation κ K), IsAffineChart A → MixedCoordsIsPBasisOfChart A C → MixedCoordsIsPBasis κ C → T ∈ A → T ≠ 0 →
  IsMixedTaylorPresentation C T p → IsGeneratedByInvariantModT A C T p → p.IsAdaptedToChart A

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
