import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.DominationUnderMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubePullbackMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem pullback_pullbackIdeal_eq_span_image_of_isCube (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (J : IdealSheaf vk A.K) {R₀ y : Subalgebra vk.integer A.K} (hR₀ : R₀ ∈ A.variety)
    (hy : IsLocalSubalgebra y) (hyR : Dominates y R₀) {R'₀ y' : Subalgebra vk.integer B.K} (hy' : IsLocalSubalgebra y') (hR'₀ : R'₀ ∈ B.variety)
    (hy'R : Dominates y' R'₀) (hdom : Dominates y' (y.map (i.restrictScalars vk.integer))) :
    pullback B.variety (pullbackIdeal i A.variety J) y' = span y' (i '' pullback A.variety J y) := by
  rw [hI.pull_at B.F.var hR'₀ hy' hy'R, hI.pull_at A.F.var hR₀ hy hyR, span_image_span_of_map_le i hdom.1]
  have huniq : ∀ R ∈ A.variety, Dominates R'₀ (R.map (i.restrictScalars vk.integer)) → R = R₀ := by
    intro R hR hd
    exact hV.dom_eq A.F.var hR hR₀ (isLocalSubalgebra_comap i y' hy') (dominates_comap_of_dominates_map i R y' (dominates_trans hy'R hd))
      (dominates_comap_of_dominates_map i R₀ y' (dominates_trans hdom (dominates_map i hyR)))
  have hmem : R'₀ ∈ cubeModelSpace i A.F.X A.F.π v N := hc.X_eq ▸ hR'₀
  obtain ⟨R, hR, hd, -⟩ := hmem
  have hset : {g | ∃ R ∈ A.variety, Dominates R'₀ (R.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ J R, g = i f} = i '' J R₀ := by
    ext g
    constructor
    · rintro ⟨R1, hR1, hd1, f, hf, rfl⟩
      rw [huniq R1 hR1 hd1] at hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      have := huniq R hR hd
      rw [← this] at hf
      exact ⟨R, hR, hd, f, hf, rfl⟩
  unfold pullbackIdeal
  rw [hset, span_span_of_le hy'R.1]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubePullbackMonomials
