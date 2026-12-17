import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.RestrictionPreservingLifts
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

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsRestrictionLiftIff {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {mt : ℕ} (t : Fin mt → k) (K K' : Type u) [Field K] [Algebra k K]
    [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.ExistsRestrictionLiftIff Vp t K K' := by
  intro Q
  let ι : K →ₐ[k] K' := IsScalarTower.toAlgHom k K K'
  let Qr : UntiltPoint Vp k K t :=
    { ξ := Q.ξ, dist := Q.dist, R := Q.R.comap ι, η := Q.η.comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict ι Q.R).toRingHom,
      ker := fun x => by
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.isUnitIn_comap_iff]
        exact Q.ker ⟨ι x, x.2⟩
      adm := fun i => by
        have := Q.adm i
        rwa [← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict ι Q.R).commutes] at this
      bdd := fun c => by
        have := Q.bdd c
        rwa [← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.RestrictionComap.comapRestrict ι Q.R).commutes] at this }
  have hv : ∀ a : K, Qr.seminorm a = Q.seminorm (ι a) := by
    intro a
    unfold UntiltPoint.seminorm
    by_cases h : ι a ∈ Q.R
    · rw [dif_pos h, dif_pos (show a ∈ Qr.R from h)]
      rfl
    · rw [dif_neg h, dif_neg (show a ∉ Qr.R from h)]
  refine ⟨Qr, ?_⟩
  intro π U c j τ
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a ha => ⟨(h1 a ha).1, ?_⟩, h2, fun a s hs => ?_⟩
    · show Qr.seminorm a ≤ 1
      rw [hv]; exact (h1 a ha).2
    · obtain ⟨h, he⟩ := h3 a s hs
      exact ⟨h, he⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a ha => ⟨(h1 a ha).1, ?_⟩, h2, fun a s hs => ?_⟩
    · rw [← hv]; exact (h1 a ha).2
    · obtain ⟨h, he⟩ := h3 a s hs
      exact ⟨h, he⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
