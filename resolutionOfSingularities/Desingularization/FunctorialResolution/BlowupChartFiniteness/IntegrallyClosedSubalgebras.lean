import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.PointExtension
import Desingularization.FunctorialResolution.ValuativeIdealBounds.UnitsOfLocalCharts
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartFiniteness

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds Desingularization.FunctorialResolution.ValuativeIdealOverlaps

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

lemma isFractionRing_subalgebra (R : Subalgebra A K) : IsFractionRing R K := by
  refine (isLocalization_iff (nonZeroDivisors R) K).2 ⟨fun y => ?_, fun z => ?_, fun {a b} h => ?_⟩
  · exact Desingularization.FunctorialResolution.ValuativeIdealBounds.isUnit_of_mem_nonZeroDivisors_of_isLocalization (A := A) (mem_nonZeroDivisors_fraction_of_subalgebra R y.2)
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
    refine ⟨(⟨algebraMap A K a, R.algebraMap_mem a⟩,
      ⟨⟨algebraMap A K s, R.algebraMap_mem s⟩, algebraMap_mem_nonZeroDivisors_subalgebra R s.2⟩), ?_⟩
    exact IsLocalization.mk'_spec K a s
  · exact ⟨1, by rw [Subtype.ext (h : (a : K) = b)]⟩

lemma localization_integrally_closed {Y : Subalgebra A K} (hY : ∀ z : K, IsIntegral Y z → z ∈ Y) {t : K} (ht : t ∈ Y)
    (htu : IsUnit t) (z : K) (hz : IsIntegral (adjoinInverse Y t) z) : z ∈ adjoinInverse Y t := by
  letI : Algebra Y (adjoinInverse Y t) := (Subalgebra.inclusion (le_localization Y t)).toAlgebra
  haveI := localization_isLocalization ht htu
  haveI : IsScalarTower Y (adjoinInverse Y t) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨t, ht⟩ : Y)) z hz
  have h1 : (⟨t, ht⟩ : Y) ^ N • z ∈ Y := hY _ hN
  have h2 : (⟨t, ht⟩ : Y) ^ N • z = t ^ N * z := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [h2] at h1
  have hinv : Ring.inverse t ^ N ∈ adjoinInverse Y t := pow_mem (inverse_mem_localization Y t) N
  have h3 : z = Ring.inverse t ^ N * (t ^ N * z) := by
    rw [← mul_assoc, ← mul_pow, mul_comm (Ring.inverse t), Ring.mul_inverse_cancel t htu,
      one_pow, one_mul]
  rw [h3]
  exact mul_mem hinv (mem_localization_of_mem h1)

lemma isIntegrallyClosed_of_closed {R : Subalgebra A K} (hR : ∀ z : K, IsIntegral R z → z ∈ R) :
    IsIntegrallyClosed R := by
  haveI := isFractionRing_subalgebra R
  exact (isIntegrallyClosed_iff K).2 fun {z} hz => ⟨⟨z, hR z hz⟩, rfl⟩

end

end Desingularization.FunctorialResolution.BlowupChartFiniteness
