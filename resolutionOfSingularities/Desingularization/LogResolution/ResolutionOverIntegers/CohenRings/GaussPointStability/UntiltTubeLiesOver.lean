import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableIdealGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.untiltIdealNorm_le_one {W : PointSpace k K'} (hW : IsNormalVariety W) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J) (P : UntiltPoint V k K' t) :
    untiltIdealNorm W J P ≤ 1 :=
  Real.sSup_le (fun _ ⟨R, hR, hc, f, hf, ht⟩ => ht ▸ (hc.2 f (apply_subset_of_isCoherentIdeal hW hJ hR hf)).1) zero_le_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.mem_untiltTube_of_liesOver {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {A : PointSpace k K'} {P : UntiltPoint V k K' t} {w : LocalSeminorm k K'} (h : P.LiesOver w)
    (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F A) : P ∈ untiltTube F A := by
  obtain ⟨⟨h1, h2, R, hR, c⟩, hlt⟩ := hw
  refine ⟨h.1 ▸ h1, h.1 ▸ h2, ⟨R, hR, h.1 ▸ c.1, fun f hf => ?_⟩, ?_⟩
  · rw [← h.2 f]
    exact c.2 f hf
  · rw [StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver h]
    exact hlt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
