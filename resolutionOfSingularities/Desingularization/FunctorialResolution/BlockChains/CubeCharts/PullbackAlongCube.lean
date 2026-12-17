import Desingularization.SemistableReduction.CubeCharts.PullbackAlongCube
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ProductCubeProperties
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IdealRadicals.pullback_pullbackAlong_eq_spanIn_image (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) {R₀ y : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space)
    (hy : IsLocalSubalgebra y) (hyR : Desingularization.LogRegularModels.Dominates y R₀) {R'₀ y' : Subalgebra k B.K} (hy' : IsLocalSubalgebra y') (hR'₀ : R'₀ ∈ B.space)
    (hy'R : Desingularization.LogRegularModels.Dominates y' R'₀) (hdom : Desingularization.LogRegularModels.Dominates y' (y.map i)) :
    Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) y' = Desingularization.LogRegularModels.spanIn y' (i '' Desingularization.LogRegularModels.pullback A.space J y) := by
  rw [hI.pull_at B.F.var hR'₀ hy' hy'R, hI.pull_at A.F.var hR₀ hy hyR, spanIn_image_spanIn i hdom.1]
  have huniq : ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates R'₀ (R.map i) → R = R₀ := fun R hR hd =>
    hV.dom_eq A.F.var hR hR₀ (isLocalRing_comap i y' hy') (dominates_comap_of_dominates_map i R y' (dominates_trans hy'R hd))
      (dominates_comap_of_dominates_map i R₀ y' (dominates_trans hdom (dominates_map i hyR)))
  have hmem : R'₀ ∈ cubeExtensionSpace i A.F.X A.F.π v N := hc.X_eq ▸ hR'₀
  obtain ⟨R, hR, hd, -⟩ := hmem
  have hset : {g | ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R'₀ (R.map i) ∧ ∃ f ∈ J R, g = i f} = i '' J R₀ := by
    ext g
    constructor
    · rintro ⟨R1, hR1, hd1, f, hf, rfl⟩
      rw [huniq R1 hR1 hd1] at hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      rw [← huniq R hR hd] at hf
      exact ⟨R, hR, hd, f, hf, rfl⟩
  unfold pullAlong
  rw [hset, spanIn_spanIn hy'R.1]

end Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
