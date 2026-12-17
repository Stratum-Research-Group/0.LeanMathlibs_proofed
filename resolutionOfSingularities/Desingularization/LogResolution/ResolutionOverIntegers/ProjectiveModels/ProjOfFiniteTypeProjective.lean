import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjClosedImmersionIntoProjectiveSpace
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding

theorem projOfFiniteTypeIsProjective : ProjOfFiniteTypeIsProjective.{u} := by
  intro R A _ _ _ _ 𝒜 _ hA h0
  obtain ⟨d, N, g, hd, hg, hsurj⟩ := exists_le_map_aeval_homogeneousSubmodule hA h0
  refine ⟨N, projToProjectiveSpace hd hg hsurj, ?_, ?_⟩
  · exact isClosedImmersion_projToProjectiveSpace hd hg hsurj
  · exact projToProjectiveSpace_comp_toSpec hd hg hsurj

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
