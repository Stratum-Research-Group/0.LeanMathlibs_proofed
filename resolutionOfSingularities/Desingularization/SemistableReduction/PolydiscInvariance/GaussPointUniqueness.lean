import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussPointHypotheses
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace GaussPointSubspace
theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  refine ⟨le_rfl, fun R hR => ?_⟩
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA
end GaussPointSubspace

theorem RhoCriteria.gaussPointExists_of_gaussPointUnique (hGaussPointUnique : BallPresentations.GaussPointUnique k) (hIsModelSelf : GermFamilies.ResolutionHypotheses.IsModelSelf k) : RhoCriteria.GaussPointExists k := by
  intro A w hw
  exact (hGaussPointUnique A.K A.j A.F A.space A.space A.c (hIsModelSelf A.K A.j A.F) (GaussPointSubspace.isOpenSubspace_self k A.F.var) A.F.inv w hw).1.exists

theorem RhoCriteria.gaussPointMemTube_of_gaussPointUnique (hGaussPointUnique : BallPresentations.GaussPointUnique k) (hIsModelSelf : GermFamilies.ResolutionHypotheses.IsModelSelf k) : RhoCriteria.GaussPointMemTube k := by
  intro A w u hw hu
  exact ((hGaussPointUnique A.K A.j A.F A.space A.space A.c (hIsModelSelf A.K A.j A.F) (GaussPointSubspace.isOpenSubspace_self k A.F.var) A.F.inv w hw).2 u hu).1

end Desingularization.SemistableReduction.CubeTranslations
