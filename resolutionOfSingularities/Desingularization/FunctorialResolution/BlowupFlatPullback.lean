import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.FunctorialResolution.FlatPullbacks.IdealSheaves.EffectiveCartierPullbacks
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

theorem isBlowup_pullback_of_flat : Desingularization.FunctorialResolution.Ingredients.BlowupFlatBaseChange.{u} := by
  intro X X' Z π I f _ ⟨hEC, hU⟩
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, ← pullback.condition,
      Scheme.IdealSheafData.comap_comp]
    exact Desingularization.FunctorialResolution.FlatPullbacks.IdealSheaves.isEffectiveCartier_comap_of_flat _ _ hEC
  · rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨h', hh', huniq⟩ := hU T (g ≫ f) hg
    refine ⟨pullback.lift h' g hh', pullback.lift_snd _ _ _, fun k hk => ?_⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply huniq
      rw [Category.assoc, pullback.condition, ← Category.assoc, hk]
    · rw [pullback.lift_snd, hk]

end Desingularization.FunctorialResolution
