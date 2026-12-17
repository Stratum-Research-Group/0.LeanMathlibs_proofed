import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

namespace SemistableAtGeneralizationOfFlatBaseChange

theorem exists_iso_comp_eq_of_isBlowupAlong {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X} {I : X.IdealSheafData}
    (h₁ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π₁ I) (h₂ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π₂ I) : ∃ e : X₁ ≅ X₂, e.hom ≫ π₂ = π₁ := by
  obtain ⟨f, hf, -⟩ := h₂.2 X₁ π₁ h₁.1
  obtain ⟨g, hg, -⟩ := h₁.2 X₂ π₂ h₂.1
  have hfg : f ≫ g = 𝟙 X₁ :=
    (h₁.2 X₁ π₁ h₁.1).unique (by rw [Category.assoc, hg, hf]) (Category.id_comp _)
  have hgf : g ≫ f = 𝟙 X₂ :=
    (h₂.2 X₂ π₂ h₂.1).unique (by rw [Category.assoc, hf, hg]) (Category.id_comp _)
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

end SemistableAtGeneralizationOfFlatBaseChange

theorem semistableAtGeneralizationOfFlatBaseChange : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtGeneralizationOfFlatBaseChange.{u} := by
  intro hFS hStalkMapBijective hCA hFB hT B Y W h π a t hπ at' Wt πt hπt hcomap hss w hw
  have : Flat (B.fromSpecStalk t) := hFS B t
  have hW' : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (Limits.pullback.snd π (Limits.pullback.fst h (B.fromSpecStalk t))) at' := by
    rw [← hcomap]
    exact hFB hCA Y W _ π a _ hπ
  obtain ⟨e, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtGeneralizationOfFlatBaseChange.exists_iso_comp_eq_of_isBlowupAlong hπt hW'
  have hwr : π w ∈ Set.range (Limits.pullback.fst h (B.fromSpecStalk t)) := by
    rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecStalk]
    exact hw
  have hw' : w ∈ Set.range (Limits.pullback.fst π (Limits.pullback.fst h (B.fromSpecStalk t))) := by
    rw [Scheme.Pullback.range_fst]
    exact hwr
  obtain ⟨w', rfl⟩ := hw'
  have hcomm : (e.hom ≫ Limits.pullback.fst π (Limits.pullback.fst h (B.fromSpecStalk t))) ≫ (π ≫ h) =
      (πt ≫ Limits.pullback.snd h (B.fromSpecStalk t)) ≫ B.fromSpecStalk t := by
    simp only [Category.assoc]
    rw [Limits.pullback.condition_assoc, reassoc_of% he, Limits.pullback.condition]
  have key := hT _ _ _ _ (e.hom ≫ Limits.pullback.fst π _) (B.fromSpecStalk t) _ (π ≫ h) hcomm (e.inv w')
    (hStalkMapBijective _ _ _ _) (hStalkMapBijective _ _ _ _) (hss _)
  have hpt : (e.hom ≫ Limits.pullback.fst π (Limits.pullback.fst h (B.fromSpecStalk t))) (e.inv w') =
      Limits.pullback.fst π (Limits.pullback.fst h (B.fromSpecStalk t)) w' := by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  rw [hpt] at key
  exact key

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
