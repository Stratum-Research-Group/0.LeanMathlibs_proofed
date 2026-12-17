import Desingularization.SemistableReduction.LocalDominatingModels.IdealOperationsSpan
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.TubeBallSup
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

end

section
variable [Desingularization.PerfectBaseField k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isPrincipalAt_pullback_pullAlong (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {y : Subalgebra k A.K} {y' : Subalgebra k B.K}
    (hly : BirationalAlgebra.IsLocalSubalgebra y) (hy : ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates y R) (hly' : BirationalAlgebra.IsLocalSubalgebra y') (hy' : ∃ R'' ∈ B.space, Desingularization.LogRegularModels.Dominates y' R'')
    (hd : Desingularization.LogRegularModels.Dominates y' (y.map i)) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) y) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J)) y' := by
  obtain ⟨R₀, h0, d0, hF⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_pullAlong_eq_spanIn_image_of_isOneVariableCube L hc hly' hy'
  obtain ⟨R₁, h1, d1⟩ := hy
  have e : R₁ = R₀ :=
    L.var.dom_eq A.F.var h1 h0 (isLocalSubalgebra_comap i hly') (dominates_trans (dominates_comap_of_dominates_map i hd) d1) (dominates_comap_of_dominates_map i d0)
  subst e
  obtain ⟨f, hf⟩ := hp
  rw [L.idls.pull_at A.F.var h1 hly d1] at hf
  refine ⟨i f, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullAlong_eq_of_isOneVariableCube L hc hly' hy', hF J]
  exact spanIn_image_eq_of_spanIn_eq_singleton i (fun x hx => hd.1 ⟨x, hx, rfl⟩) hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isPrincipalAt_pullback_principalIdeal_pow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {y' : Subalgebra k B.K} (hly' : BirationalAlgebra.IsLocalSubalgebra y') {R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space)
    (d : Desingularization.LogRegularModels.Dominates y' R'') (M : ℕ) : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (principalIdeal (T ^ M))) y' := by
  refine ⟨T ^ M, ?_⟩
  rw [L.idls.pull_at B.F.var h'' hly' d]
  unfold principalIdeal Desingularization.LogRegularModels.spanIn; rw [span_coe_span_of_le d.1]

end
end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
