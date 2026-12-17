import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.SaturationOfCoefficients
import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.HomogeneousCoefficients
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NoetherianBaseCharts
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

set_option maxHeartbeats 4000000 in
theorem base_ring_homogeneity (hρ : IsRepresentation S.ρ) (hL62 : S.SmoothChartsExist) (hD0 : S.FormalFiberIdealDescription) (h63 : S.FormalFiberInvariance) (hLift : S.LocalPointsLift) :
    S.ExistsHomogeneousPatchData hρ := by
  intro h hmem hh hhom
  classical
  obtain ⟨wh, hwh⟩ := TorusCoaction.exists_coactionPoly_rename_eq_single (S := S) (hρ := hρ) h hhom
  obtain ⟨𝔞, 𝔟, hpow, hchar⟩ := hD0 h hmem
  obtain ⟨φ₀, hφ₀C, hφ₀X, hφ₀sm, hφ₀surj⟩ := hL62.1 h hmem
  have hcompat₀ : S.IsCoordinateCompatible h φ₀ := ⟨hφ₀C, hφ₀X⟩
  have hchar₀ : S.BlowupChartCharacterizesFrameLocus h φ₀ 𝔞 𝔟 := hchar φ₀ hφ₀C hφ₀X
  have hinv := TorusCoaction.mapsToLocallyClosed_torusAction_iff S hρ h hwh hLift h63 hmem φ₀ hcompat₀
    hφ₀sm hφ₀surj hchar₀ hpow
  have : IsNoetherianRing (S.DilatationPolynomialRing h) := S.baseChartRing_isNoetherian h
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (TorusCoaction.boundaryRadical 𝔞 𝔟)
  set C := TorusCoaction.coactionChart S hρ h hwh with hC
  have hmemB : ∀ b ∈ G.biUnion (fun f => (C f).coeff.support.image (C f).coeff),
      ∃ f ∈ G, ∃ l, b = (C f).coeff l := by
    intro b hb
    simp only [Finset.mem_biUnion, Finset.mem_image] at hb
    obtain ⟨f, hf, l, -, rfl⟩ := hb
    exact ⟨f, hf, l, rfl⟩
  refine ⟨TorusCoaction.saturation 𝔞 𝔟, TorusCoaction.boundaryRadical 𝔞 𝔟,
    G.biUnion (fun f => (C f).coeff.support.image (C f).coeff), ?_, ?_, ?_, ?_, ?_⟩
  · exact TorusCoaction.le_saturation 𝔞 𝔟 hpow
  · intro φ' hφ'
    exact TorusCoaction.isCharacterization_saturation hφ' (hchar φ' hφ'.1 hφ'.2)
  · intro b hb
    obtain ⟨f, hf, l, rfl⟩ := hmemB b hb
    have hfB : f ∈ TorusCoaction.boundaryRadical 𝔞 𝔟 := hG ▸ Submodule.subset_span hf
    exact TorusCoaction.coeff_coactionChart_mem_boundaryRadical hinv f hfB l
  · intro b hb
    obtain ⟨f, hf, l, rfl⟩ := hmemB b hb
    exact TorusCoaction.isHomogeneous_coeff_coactionChart h hwh hh f l
  · rw [← hG]
    refine le_trans ?_ Ideal.le_radical
    rw [Submodule.span_le]
    intro f hf
    have hsum : f = ∑ l ∈ (C f).coeff.support, (C f).coeff l := by
      have h1 := TorusCoaction.counit_coactionChart S hρ h hwh f
      rw [← hC] at h1
      conv_lhs => rw [← h1, ← AddMonoidAlgebra.sum_coeff_single (C f)]
      rw [Finsupp.sum, map_sum]
      simp only [TorusCoaction.counit_single]
    rw [hsum]
    refine Ideal.sum_mem _ fun l hl => Ideal.subset_span ?_
    simp only [Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨f, hf, l, hl, rfl⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
