import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {j : ℕ}
  {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t j}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.s_ne_zero (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t) (a : Fin (S.N + 1)) : S.s a ≠ 0 := S.isOpenInProjectiveSpace.1 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.exists_standardChart_of_mem (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {R : Subalgebra Λ H.K} (hR : R ∈ H.F.X) :
    ∃ RY ∈ S.FY.X, ∃ _ : RY ≤ ym.η, (∀ x : ym.η, (x : S.KY) ∈ RY →
      ym.ρ x ∈ R ∧ (¬ IsUnitIn RY (x : S.KY) → ¬ IsUnitIn R (ym.ρ x))) ∧ ∃ c, ∀ i, S.s i / S.s c ∈ RY := by
  obtain ⟨RY, hRY, hle, hloc⟩ := ym.dom R hR
  refine ⟨RY, hRY, hle, hloc, ?_⟩
  have h1 : RY ∈ projectiveClosure (k := Λ) S.s := S.isOpenInProjectiveSpace.2.1.1 hRY
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 h1
  obtain ⟨q, _, rfl⟩ := hc
  exact ⟨c, fun i => Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ⟨i, rfl⟩))⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.exists_mem_chart_of_ratio_mem (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {R : Subalgebra Λ H.K} (hR : R ∈ H.F.X) {a : Fin (S.N + 1)}
    (hya : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) :
    ∃ RY ∈ S.FY.X, RY ≤ ym.η ∧ (∀ b, S.s b / S.s a ∈ RY) ∧ ∀ x : ym.η, (x : S.KY) ∈ RY → ym.ρ x ∈ R := by
  obtain ⟨RY, hRY, hle, hloc, c, hc⟩ := exists_standardChart_of_mem ym hR
  refine ⟨RY, hRY, hle, ?_, fun x hx => (hloc x hx).1⟩
  have hca : S.s c / S.s a ∈ RY := by
    by_cases hu : IsUnitIn RY (S.s a / S.s c)
    · have := hu.2.2; rwa [inv_div] at this
    · exfalso
      obtain ⟨y, hy, hyR⟩ := hya c
      have hxy : (⟨S.s a / S.s c, hle (hc a)⟩ : ym.η) * y = 1 := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, hy, Subalgebra.coe_one]
        field_simp [s_ne_zero S a, s_ne_zero S c]
      have hρ : ym.ρ ⟨S.s a / S.s c, hle (hc a)⟩ * ym.ρ y = 1 := by rw [← map_mul, hxy, map_one]
      apply (hloc ⟨S.s a / S.s c, hle (hc a)⟩ (hc a)).2 hu
      refine ⟨(hloc _ (hc a)).1, left_ne_zero_of_mul_eq_one hρ, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right hρ]; exact hyR
  intro b
  have : S.s b / S.s a = S.s b / S.s c * (S.s c / S.s a) := by field_simp [s_ne_zero S a, s_ne_zero S c]
  rw [this]; exact mul_mem (hc b) hca

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
