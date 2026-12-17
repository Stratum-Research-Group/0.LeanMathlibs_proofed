import Desingularization.SemistableReduction.SncBlowups.GaussPointClosure
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.gaussPointClosure_isStable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k)
    (hStableIdealClosure : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GaussPointMemClass k := by
  intro A w hw
  have hmod : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hOX : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := NormalizedBlowupModelProperties.isOpenSubspace_self A.F.var
  have hwt : w ∈ A.F.tube A.F.X := hw.1
  obtain ⟨⟨η, hη, -⟩, hall⟩ := hGaussPointUnique A.K A.j A.F A.F.X A.F.X A.c hmod hOX A.F.inv w hwt
  obtain ⟨hηt, hnorm, -⟩ := hall η hη
  refine ⟨η, hη, ⟨⟨hηt, hnorm.trans hw.2⟩, fun J hJ => ?_⟩, hηt.1, hηt.2.1, ?_⟩
  · exact (((hStableIdealClosure A.K A.j A.F A.F.X A.F.X A.c hmod hOX A.F.inv).2.2.2 J hJ.1).mp hJ w hwt η hη).symm
  · exact (hSt A).2.2.2.2.2.2.1 η.R hηt.1 (hGam.inv A.c hmod hOX A.F.inv w hwt η hη).1
end Desingularization.SemistableReduction.SingularLocusIdeals
