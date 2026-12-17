import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CenteredCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace CenteredChart
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.CenteredChart.exists_isCentredInChart_of_isCentredAt (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (w₀ : LocalSeminorm Λ S.K) (R : Subalgebra Λ S.K) (hR : R ∈ S.F.X)
    (hc : w₀.IsCentredAt R) : ∃ b, IsCentredInChart S w₀ b := by
  obtain ⟨RY, hRY, hle, rfl⟩ := (S.e.pts R).1 hR
  have hsub : S.FY.X ⊆ projectiveClosure (k := Λ) S.s := S.isOpenInProjectiveSpace.2.1.1
  obtain ⟨b, q, -, hq⟩ := Set.mem_iUnion.1 (hsub hRY)
  refine ⟨b, _, hR, hc, fun i => ?_⟩
  have h1 : S.s i / S.s b ∈ RY := by
    rw [hq]
    exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv.le_localizationAt _ q (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine ⟨⟨S.s i / S.s b, hle h1⟩, rfl, ?_⟩
  exact Subalgebra.mem_map.2 ⟨⟨S.s i / S.s b, hle h1⟩, h1, rfl⟩

end CenteredChart

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.existsCentredChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ExistsCentredChart Λ p κ red s t φ := by
  intro _ S w₀ hw
  obtain ⟨R, hR, hc⟩ := hw.1.2.2
  exact CenteredChart.exists_isCentredInChart_of_isCentredAt S w₀ R hR hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
