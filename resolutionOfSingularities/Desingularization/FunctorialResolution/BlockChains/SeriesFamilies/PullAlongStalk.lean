import Desingularization.SemistableReduction.SeriesFamilies.PullAlongStalk
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallValuationCenters
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.algHom_mem_pullAlong_of_dominates (hI : CoherentIdealProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i : A.K →ₐ[k] B.K) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {Rc Rx : Subalgebra k A.K} (hRc : Rc ∈ A.space) (hRx : Rx ∈ A.space) (hle : Rc ≤ Rx) {R'' : Subalgebra k B.K}
    (hd : Desingularization.LogRegularModels.Dominates R'' (Rx.map i)) {f : A.K} (hf : f ∈ J Rc) : i f ∈ pullAlong i A.space J R'' := by
  have hfx : f ∈ J Rx := by
    rw [hI.gen A.F.var hJ hRc hRx hle]; exact mem_spanIn_of_mem hf
  exact mem_spanIn_of_mem ⟨Rx, hRx, hd, f, hfx, rfl⟩

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.pullAlong_subset_spanIn_image_stalk (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i : A.K →ₐ[k] B.K) {J : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {Rc : Subalgebra k A.K} (hRc : Rc ∈ A.space) {R'' O : Subalgebra k B.K}
    (hdO : Desingularization.LogRegularModels.Dominates O R'') (hOl : IsLocalSubalgebra (O.comap i)) (hRcO : Rc ≤ O.comap i) :
    pullAlong i A.space J R'' ⊆ Desingularization.LogRegularModels.spanIn O (i '' J Rc) := by
  apply spanIn_subset_of_le_of_subset_spanIn hdO.1
  rintro _ ⟨R', hR', hdR', f, hf, rfl⟩
  have h1 : R' ≤ O.comap i := fun x hx =>
    hdO.1 (hdR'.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
  exact algHom_mem_spanIn_image_stalk hB hV hI i A.F.var hJ hRc hR' hOl hRcO h1 hf

end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
