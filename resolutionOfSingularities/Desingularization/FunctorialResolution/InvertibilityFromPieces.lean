import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.OrbitCongruences.GroupoidPoints
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.GroupInvariance
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

theorem invertible_of_pieces : JetCoverNormInvariant.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d hP
  obtain ⟨hact, hch, hcf, hcov, hco, hER, -, -, -, -, hcoh⟩ := hP
  intro κ _ _ hκ P P' t ε hG hG' hE hsrc htf hσ hw i₀ y i₁ y' hy hy'
  obtain ⟨g₀, v, t₁, tx, hφ⟩ := Desingularization.FunctorialResolution.OrbitCongruences.groupoid_point_mem_orbit S (κ := κ) P P' t ε hG hG' hE hsrc htf hσ hw
  have hT : S.basePointCoordinates P' t (Sum.inr (Sum.inl ())) = t := rfl
  exact ChartRegularity.supNorm_sections_invariant_under_action S hρ F Ach ci cj hh J hact hch hcf hcov hco hER (hcoh hco) hκ i₀ i₁ y y' (S.basePointCoordinates P' t)
    g₀ v t₁ tx (fun w => hy' w (hco i₁ w)) (fun w => by rw [hy w (hco i₀ w), hφ])
    (by rw [hT]; exact hG'.2.2.2.1) (by rw [hT]; exact hG'.2.2.2.2)

end Desingularization.FunctorialResolution
