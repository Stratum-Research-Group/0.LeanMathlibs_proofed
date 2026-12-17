import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.DiscreteSubfieldReduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.LocalToGlobalSemistability.ComponentwiseGluing
import Mathlib
open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def ExistsFormWithSemistableComponents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsRegularSemistableBlowupOverFracField g →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ L₀ : DiscreteSubfieldOverFracField g, ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        (j : O' →+* g.Eb), IsValuationRingOfDiscreteSubfield g ι L₀ O' j → Desingularization.SemistableReduction.LevelSubrings.ExistsComponentwiseSemistableBlowup O' f

theorem semistableReductionOfBlowup_of_formWithSemistableComponents (h1 : DiscreteSubfieldRingIsLocalizationOfIntegralClosure.{u}) (h2 : ExistsFormWithSemistableComponents.{u}) : SemistableReductionOfBlowupOverFracField.{u} := by
  intro p _ kk _ _ _ O _ _ _ g ι hg hR hK X₀ f _ _ _ _ hsm
  obtain ⟨L₀, hL⟩ := h2 p kk O g ι hg hR hK X₀ f hsm
  obtain ⟨E', i1, i2, i3, i4, i5, M, i6, i7, j, hj⟩ := h1 kk O g ι hg L₀
  exact ⟨E', i1, i2, i3, i4, i5, M, i6, i7,
    Desingularization.SemistableReduction.LevelSubrings.globalSemistableBlowup_of_componentwise O (Localization.AtPrime M) X₀ f (hL (Localization.AtPrime M) j hj)⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
