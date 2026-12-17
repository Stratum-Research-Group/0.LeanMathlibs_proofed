import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.RadicalAndDomination
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

theorem pullback_pullbackAlong_eq_spanIn_image (hV : VarietyProperties k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (J : IdealSheaf k A.K) {R₀ y : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space)
    (hy : IsLocalSubalgebra y) (hyR : Dominates y R₀) {R'₀ y' : Subalgebra k B.K} (hy' : IsLocalSubalgebra y') (hR'₀ : R'₀ ∈ B.space)
    (hy'R : Dominates y' R'₀) (hdom : Dominates y' (y.map i)) :
    pullback B.space (pullbackIdeal i A.space J) y' = spanIn y' (i '' pullback A.space J y) := by
  rw [hI.pull_at B.F.var hR'₀ hy' hy'R, hI.pull_at A.F.var hR₀ hy hyR, spanIn_image_spanIn i hdom.1]
  have huniq : ∀ R ∈ A.space, Dominates R'₀ (R.map i) → R = R₀ := by
    intro R hR hd
    exact hV.dom_eq A.F.var hR hR₀ (isLocalSubalgebra_comap i y' hy') (dominates_comap_of_dominates_map i R y' (dominates_trans hy'R hd))
      (dominates_comap_of_dominates_map i R₀ y' (dominates_trans hdom (dominates_map i hyR)))
  have hmem : R'₀ ∈ monomialCube i A.F.X A.F.π v N := hc.X_eq ▸ hR'₀
  obtain ⟨R, hR, hd, -⟩ := hmem
  have hset : {g | ∃ R ∈ A.space, Dominates R'₀ (R.map i) ∧ ∃ f ∈ J R, g = i f} = i '' J R₀ := by
    ext g
    constructor
    · rintro ⟨R1, hR1, hd1, f, hf, rfl⟩
      rw [huniq R1 hR1 hd1] at hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      have hRR := huniq R hR hd
      rw [← hRR] at hf
      exact ⟨R, hR, hd, f, hf, rfl⟩
  unfold pullbackIdeal
  rw [hset, spanIn_spanIn hy'R.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
