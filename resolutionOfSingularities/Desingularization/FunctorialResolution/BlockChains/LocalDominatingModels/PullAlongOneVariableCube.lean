import Desingularization.SemistableReduction.LocalDominatingModels.PullAlongOneVariableCube
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FrameWithChain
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

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_dominates_map_of_mem_space (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {R'' : Subalgebra k B.K} (h : R'' ∈ B.space) :
    ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R'' (R₀.map i) := by
  have h' := h
  change R'' ∈ B.F.X at h'
  rw [hc.X_eq] at h'
  obtain ⟨R₀, h0, d, -⟩ := h'
  exact ⟨R₀, h0, d⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullAlong_eq_of_isOneVariableCube (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {R' : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Desingularization.LogRegularModels.Dominates R' R'') (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) R' = pullAlong i A.space J R' := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_dominates_map_of_mem_space hc h''
  exact pullback_pullAlong_eq_of_isNormalVariety i L.base L.idls L.var A.F.var B.F.var h0 h'' d'' hl d J

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_pullAlong_eq_spanIn_image_of_isOneVariableCube (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {R' : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Desingularization.LogRegularModels.Dominates R' R'') : ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R₀.map i) ∧
      ∀ J : Desingularization.LogRegularModels.IdealSheaf k A.K, pullAlong i A.space J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R₀) := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_dominates_map_of_mem_space hc h''
  exact ⟨R₀, h0, dominates_trans d d'', fun J => pullAlong_eq_spanIn_image i L.var A.F.var h0 hl (dominates_trans d d'') J⟩

end
end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
