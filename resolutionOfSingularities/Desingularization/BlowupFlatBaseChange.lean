import Desingularization.SemistableReductionOfLogResolution
import Desingularization.FlatComapEffectiveCartier

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.ResidueCharZero

theorem blowupFlatBaseChange : BlowupFlatBaseChange.{u} := by
  intro S S' X W f q _ g J hJ
  set β := pullback.map (g ≫ f) q f q g (𝟙 S') (𝟙 S) (by simp) (by simp) with hβ
  have hβfst : β ≫ pullback.fst f q = pullback.fst (g ≫ f) q ≫ g := by
    rw [hβ, pullback.lift_fst]
  have hβsnd : β ≫ pullback.snd f q = pullback.snd (g ≫ f) q := by
    rw [hβ, pullback.lift_snd, Category.comp_id]
  refine ⟨?_, ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, hβfst, Scheme.IdealSheafData.comap_comp]
    exact isEffectiveCartier_comap_of_flat hJ.1 _
  · intro T h hT
    rw [← Scheme.IdealSheafData.comap_comp] at hT
    obtain ⟨k, hk, hkuniq⟩ := hJ.2 T (h ≫ pullback.fst f q) hT
    have hc : k ≫ g ≫ f = (h ≫ pullback.snd f q) ≫ q := by
      rw [← Category.assoc, hk, Category.assoc, pullback.condition, Category.assoc]
    refine ⟨pullback.lift k (h ≫ pullback.snd f q) hc, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, hβfst, ← Category.assoc, pullback.lift_fst, hk]
      · rw [Category.assoc, hβsnd, pullback.lift_snd]
    · intro m hm
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        apply hkuniq
        rw [Category.assoc, ← hβfst, ← Category.assoc, hm]
      · rw [pullback.lift_snd, ← hβsnd, ← Category.assoc, hm]

end Desingularization.ResidueCharZero
