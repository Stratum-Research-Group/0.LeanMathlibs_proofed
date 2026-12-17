import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedToChartExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.OpenMoveSymmetry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace CoherentIdealSubset

theorem coe_subset_of_isCoherentIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] {V W : PointSpace k K} {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal V J) (hO : IsOpenSubspace V W) : ∀ R ∈ V, J R ⊆ (R : Set K) := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hO.2 R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAV
  rw [hJS R hRA]
  obtain ⟨q, -, rfl⟩ := hRA
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem s hs => exact Algebra.subset_adjoin (Or.inl (hSA hs))
  | zero => exact (localizationAt A q).zero_mem
  | add a b _ _ ha hb => exact (localizationAt A q).add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def]
    exact (localizationAt A q).mul_mem r.2 ha

end CoherentIdealSubset

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
