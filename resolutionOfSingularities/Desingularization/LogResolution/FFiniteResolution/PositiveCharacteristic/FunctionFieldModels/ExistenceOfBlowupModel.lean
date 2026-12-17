import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.BlowupModelSpace
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem existsBlowupModel (k : Type u) [Field k] (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) : ExistsBlowupModel k := by
  intro K _ _ S _ M I hI
  have := M.ft
  have hN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian M.s
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj I
  have hprop : IsProper (Desingularization.Blowup.blowup.proj I) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp : (I.support : Set S) ≠ Set.univ := fun h =>
    BlowupModels.genericPoint_not_mem_support hI (by rw [← SetLike.mem_coe, h]; trivial)
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict S (Desingularization.Blowup.blowup I) (Desingularization.Blowup.blowup.proj I) I hf hsupp
  have := hint
  have := hiso
  refine ⟨Desingularization.Blowup.blowup I, hint, BlowupModels.blowupModel M (Desingularization.Blowup.blowup.proj I) U0 hU0,
    Desingularization.Blowup.blowup.proj I, hprop, BlowupModels.isCompatible_blowupModel M _ U0 hU0, ?_, BlowupModels.dominates_blowupModel_stalkSubalgebra M _ U0 hU0,
    fun x' => ?_, fun x' h1 => BlowupModels.blowupModel_stalkSubalgebra_eq_of_one_mem M _ U0 hU0 hDU hPL I hf x' h1,
    fun V hV => BlowupModels.isIso_restrict_of_one_mem_idealOfSheaf M _ hDU hPL I hf V hV⟩
  · exact Set.Subset.antisymm (BlowupModels.blowupModel_space_subset_blowup M _ U0 hU0 hDU hPL I hf)
      (BlowupModels.blowup_subset_blowupModel_space M _ U0 hU0 hDU hPL I hf)
  · obtain ⟨t, -, -, hteq⟩ := BlowupModels.exists_spanIn_idealOfSheaf_eq_singleton M _ U0 hU0 hDU hPL I hf x'
    refine ⟨t, ?_⟩
    rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M hDU (hPL K _ _ x') (BlowupModels.dominates_blowupModel_stalkSubalgebra M _ U0 hU0 x')]
    exact hteq
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
