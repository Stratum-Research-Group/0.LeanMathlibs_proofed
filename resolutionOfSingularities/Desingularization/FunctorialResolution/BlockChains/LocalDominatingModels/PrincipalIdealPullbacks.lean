import Desingularization.SemistableReduction.LocalDominatingModels.PrincipalIdealPullbacks
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormCalculus
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (i : K →ₐ[k] K')

end
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices

namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isLocalSubalgebra_of_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, h, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 h).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_eq_spanIn_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R₀ R' S : Subalgebra k K} (h0 : R₀ ∈ W)
    (hR' : BirationalAlgebra.IsLocalSubalgebra R') (hS : BirationalAlgebra.IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates R' R₀) (hd' : Desingularization.LogRegularModels.Dominates S R') (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback W J S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback W J R') := by
  rw [L.idls.pull_at hW h0 hS (dominates_trans hd' hd), L.idls.pull_at hW h0 hR' hd, spanIn_spanIn_of_le hd'.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_pullAlong (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {S R₀ : Subalgebra k B.K} (h0 : R₀ ∈ B.space) (hS : BirationalAlgebra.IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₀)
    (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) S = pullAlong i A.space J S ∧
      ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates S (R.map i) ∧ pullAlong i A.space J S = Desingularization.LogRegularModels.spanIn S (i '' J R) := by
  have h0' := h0
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.space, hc.X_eq] at h0'
  obtain ⟨R, hR, hdR, -⟩ := h0'
  have hl0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isLocalSubalgebra_of_mem L B.F.var h0
  have e1 := pullAlong_apply_of_dominates L.var i A.F.var J hR hS (dominates_trans hd hdR)
  refine ⟨?_, R, hR, dominates_trans hd hdR, e1⟩
  rw [L.idls.pull_at B.F.var h0 hS hd, pullAlong_apply_of_dominates L.var i A.F.var J hR hl0 hdR, spanIn_spanIn_of_le hd.1, e1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.spanIn_eq_singleton_of_integralClosureIdeal_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {S : Subalgebra k K} (hN : BirationalAlgebra.IsNormal S) {I : Set K} {h : K}
    (hI : Desingularization.LogRegularModels.integralClosureIdeal S I = Desingularization.LogRegularModels.spanIn S {h}) : Desingularization.LogRegularModels.spanIn S I = Desingularization.LogRegularModels.spanIn S {h} := by
  have hIh : I ⊆ Desingularization.LogRegularModels.spanIn S {h} := fun x hx => hI ▸ L.icl.span.2.2.1 (subset_span hx)
  have hle : Desingularization.LogRegularModels.spanIn S I ⊆ Desingularization.LogRegularModels.spanIn S {h} := by
    unfold Desingularization.LogRegularModels.spanIn
    intro x hx
    rw [SetLike.mem_coe] at *
    exact (span_le.2 hIh) hx
  by_cases h0 : h = 0
  · subst h0
    refine Set.Subset.antisymm hle ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    simp only [mul_zero]
    exact zero_mem (span S I)
  refine Set.Subset.antisymm hle ?_
  have hhI : h ∈ Desingularization.LogRegularModels.integralClosureIdeal S I := hI ▸ mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul h).symm⟩
  set I' := (fun y => h⁻¹ * y) '' I
  have hI'S : I' ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (hIh hy)
    show h⁻¹ * (r * h) ∈ S
    rwa [mul_comm r, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal S I' := by
    rw [L.icl.val]
    intro O hO hSO
    have := mul_mem_spanIn_image h⁻¹ ((L.icl.val.1 hhI) O hO hSO)
    rwa [inv_mul_cancel₀ h0] at this
  obtain ⟨-, n, hn⟩ := L.icl.sub hN hI'S h1
  rw [one_pow] at hn
  have := mul_mem_spanIn_image h hn
  rw [mul_one, Set.image_image] at this
  simp only [mul_inv_cancel_left₀ h0, Set.image_id'] at this
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  unfold Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.mem_coe] at *
  exact smul_mem _ ⟨r, hr⟩ this

end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
