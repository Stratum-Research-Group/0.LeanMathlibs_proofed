import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.ScaledMap
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mul_mem_spanIn_image_mul {R : Subalgebra k K} {S : Set K} (c : K) {y : K} (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) :
    c * y ∈ Desingularization.LogRegularModels.spanIn R ((fun z => c * z) '' S) := by
  unfold Desingularization.LogRegularModels.spanIn at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : c * (r • y) = r • (c * y) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]; ring
    rw [e]; exact Submodule.smul_mem _ _ hy

lemma spanIn_subset_of_le_of_subset_spanIn {R'' O : Subalgebra k K} (h : R'' ≤ O) {G T : Set K} (hG : G ⊆ Desingularization.LogRegularModels.spanIn O T) :
    Desingularization.LogRegularModels.spanIn R'' G ⊆ Desingularization.LogRegularModels.spanIn O T := fun _ hx => spanIn_subset_of_subset_spanIn hG (spanIn_subset_spanIn_of_le h hx)

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma algHom_mem_pullAlong_of_dominates (hI : CoherentIdealProperties k) {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {Rc Rx : Subalgebra k A.K} (hRc : Rc ∈ A.space) (hRx : Rx ∈ A.space) (hle : Rc ≤ Rx) {R'' : Subalgebra k B.K}
    (hd : Desingularization.LogRegularModels.Dominates R'' (Rx.map i)) {f : A.K} (hf : f ∈ J Rc) : i f ∈ pullAlong i A.space J R'' := by
  have hfx : f ∈ J Rx := by
    rw [hI.gen A.F.var hJ hRc hRx hle]; exact mem_spanIn_of_mem hf
  exact mem_spanIn_of_mem ⟨Rx, hRx, hd, f, hfx, rfl⟩

lemma pullAlong_subset_spanIn_image_stalk (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {J : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {Rc : Subalgebra k A.K} (hRc : Rc ∈ A.space) {R'' O : Subalgebra k B.K}
    (hdO : Desingularization.LogRegularModels.Dominates O R'') (hOl : IsLocalSubalgebra (O.comap i)) (hRcO : Rc ≤ O.comap i) :
    pullAlong i A.space J R'' ⊆ Desingularization.LogRegularModels.spanIn O (i '' J Rc) := by
  apply spanIn_subset_of_le_of_subset_spanIn hdO.1
  rintro _ ⟨R', hR', hdR', f, hf, rfl⟩
  have h1 : R' ≤ O.comap i := fun x hx =>
    hdO.1 (hdR'.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
  exact algHom_mem_spanIn_image_stalk hB hV hI i A.F.var hJ hRc hR' hOl hRcO h1 hf

end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
