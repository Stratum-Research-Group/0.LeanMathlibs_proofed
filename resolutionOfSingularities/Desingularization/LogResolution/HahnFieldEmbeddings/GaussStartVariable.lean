import Desingularization.LogResolution.HahnFieldEmbeddings.InitialFamilyData
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization

universe u

theorem existsGaussStartVariable : PushedBall.ExistsGaussStartVariable.{u} := by
  intro k κ _ hP _ _ _ p _ _ hκ g K₀ jT T hK₀ hT hT0 hEa K hK hV _ hF hpc N a j₀ ha M hM hMs
  subst hK
  obtain ⟨hB, hc⟩ := hahnFieldIsLargeComplete k κ p hκ
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k (Desingularization.AbsorbingWords.RealHahnSeries κ)
  haveI := hP.perfect
  have hr : ∀ i, 0 < ‖T i‖₊ := fun i => nnnorm_pos.2 (hT0 i)
  have hF₀ : IsFull (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀ := (isFull_iff_isFull_adjoinTuple hK₀.1 hr hT).2 hF
  have hE₀ : HasLocalMonomialization g (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀ := by
    have h := hEa K₀.val (by rw [IntermediateField.fieldRange_val]; exact hF₀)
    rwa [IntermediateField.fieldRange_val,
      show Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround g K₀.val = g from movedGround_val hK₀.mem_of_mem_ground] at h
  obtain ⟨A, hA⟩ := hK₀.1
  obtain ⟨C, hC, -⟩ := hE₀ A hA ∅ (by simp)
  have hpos : 0 < C.c := by
    rw [← corank_eq_numParamCoords hC, ← corank_adjoinTuple_eq hC hr hT]
    exact hpc
  obtain ⟨u, r, h0, h1, hG, S, hu, hTi, -⟩ :=
    TranslationFamilies.exists_translationFamily q hk (StartingFamily.isCardinalSaturated_residueField_of_isLargeHahnField hB) g K₀ hE₀ hF₀ C hC ⟨0, hpos⟩ T _ hr hT a j₀ ha M hM
      (hB.isSmall_iff_card_lt_card_residueField.1 hMs)
  exact ⟨u, r, h0, h1, hG, StartingFamily.family S, ⟨StartingFamily.startData (hV.1.adjoinTuple hB.triv _) S⟩,
    StartingFamily.family_hasGroupLaw S, S.grTrivial, hu, hTi⟩

end Desingularization.LogResolution.AdditiveWords
