import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace RestrictionComap

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.isUnitIn_comap_iff (ι : K →ₐ[k] K') (R : Subalgebra k K') (x : K) :
    IsUnitIn (R.comap ι) x ↔ IsUnitIn R (ι x) := by
  have hz : ι x = 0 ↔ x = 0 :=
    ⟨fun h => ι.toRingHom.injective (h.trans (map_zero ι).symm), fun h => by
      rw [h, map_zero]⟩
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, hz]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict (ι : K →ₐ[k] K') (R : Subalgebra k K') : R.comap ι →ₐ[k] R :=
  (ι.comp (R.comap ι).val).codRestrict R (fun x => x.2)

end RestrictionComap

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsRestrictionPreservingLifts (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsRestrictionPreservingLifts k := by
  intro K K' _ _ _ _ p _ O _ _ _ Vp mt t ι P
  let PB : UntiltPoint Vp k K t :=
    { ξ := P.ξ, dist := P.dist, R := P.R.comap ι,
      η := P.η.comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict ι P.R).toRingHom,
      ker := fun x => by
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.isUnitIn_comap_iff]
        exact P.ker ⟨ι x, x.2⟩
      adm := fun i => by
        have := P.adm i
        rwa [← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict ι P.R).commutes] at this
      bdd := fun c => by
        have := P.bdd c
        rwa [← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict ι P.R).commutes] at this }
  have hv : ∀ a : K, PB.seminorm a = P.seminorm (ι a) := by
    intro a
    unfold UntiltPoint.seminorm
    by_cases h : ι a ∈ P.R
    · rw [dif_pos h, dif_pos (show a ∈ PB.R from h)]
      rfl
    · rw [dif_neg h, dif_neg (show a ∉ PB.R from h)]
  refine ⟨PB, ?_⟩
  intro π U c j τ ⟨h1, h2, h3⟩
  refine ⟨fun a ha => ⟨(h1 a ha).1, ?_⟩, h2, fun a s hs => ?_⟩
  · show PB.seminorm a ≤ 1
    rw [hv]
    exact (h1 a ha).2
  · obtain ⟨h, he⟩ := h3 a s hs
    exact ⟨h, he⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
