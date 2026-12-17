import Desingularization.SemistableReduction.PolydiscInvariance.GaussPointUniqueness
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.GaussPointHypotheses
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace GaussPointSubspace
end GaussPointSubspace

namespace RhoCriteria
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.gaussPointExists_of_gaussPointUnique (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hIsModelSelf : GermFamilies.ResolutionHypotheses.IsModelSelf k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointExists k := by
  intro A w hw
  exact (hGaussPointUnique A.K A.j A.F A.space A.space A.c (hIsModelSelf A.K A.j A.F) (GaussPointSubspace.isOpenSubspace_self k A.F.var) A.F.inv w hw).1.exists
end RhoCriteria

namespace RhoCriteria
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.gaussPointMemTube_of_gaussPointUnique (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hIsModelSelf : GermFamilies.ResolutionHypotheses.IsModelSelf k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointMemTube k := by
  intro A w u hw hu
  exact ((hGaussPointUnique A.K A.j A.F A.space A.space A.c (hIsModelSelf A.K A.j A.F) (GaussPointSubspace.isOpenSubspace_self k A.F.var) A.F.inv w hw).2 u hu).1
end RhoCriteria

end Desingularization.SemistableReduction.CubeTranslations
