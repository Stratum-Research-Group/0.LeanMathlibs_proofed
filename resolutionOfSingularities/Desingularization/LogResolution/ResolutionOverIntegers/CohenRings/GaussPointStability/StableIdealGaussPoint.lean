import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BumpFunctions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableBumpConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver {W : PointSpace k K'} {J : IdealSheaf k K'} {P : UntiltPoint V k K' t} {w : LocalSeminorm k K'} (h : P.LiesOver w) :
    untiltIdealNorm W J P = idealNorm W J w := by
  unfold untiltIdealNorm idealNorm
  congr 1; ext t
  simp only [IsCenter, LocalSeminorm.IsCentredAt, h.1, h.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.mem_boundaryTube_of_liesOver {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {A : PointSpace k K'} {P : UntiltPoint V k K' t} {w : LocalSeminorm k K'} (h : P.LiesOver w)
    (hP : P ∈ untiltTube F A) : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F A := by
  obtain ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩ := hP
  refine ⟨⟨h.1 ▸ h1, h.1 ▸ h2, R, hR, ?_⟩, (untiltIdealNorm_eq_idealNorm_of_liesOver h) ▸ h4⟩
  refine ⟨h.1 ▸ hc.1, fun f hf => ?_⟩
  rw [h.2 f]; exact hc.2 f hf
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.idealNorm_nonneg {k K : Type u} [CommRing k] [Field K] [Algebra k K] (W : PointSpace k K) (J : IdealSheaf k K)
    (w : LocalSeminorm k K) : 0 ≤ idealNorm W J w :=
  Real.sSup_nonneg fun _ ⟨_, _, _, f, _, ht⟩ => ht ▸ w.nonneg f

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump
