import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

def NormalizedBlowupIsLevelModelEverywhere (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    ∀ (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V' (levelModel A L 𝔰) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V' 𝔍 →
      ContainsUniformizerPow L V' 𝔍 → IsStrictlyStable A L V' 𝔍 →
      ∃ (𝔰' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (d : ℕ), DefinesLevelModel A L 𝔰' ∧ levelModel A L 𝔰' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (levelModel A L 𝔰) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍) ∧
        (∀ S ∈ V', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) 𝔰' S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) 𝔰) d) 𝔍 S) ∧
        (∀ z ∈ A.F.normalizedTube, ∀ S ∈ V', IsCenterInFunctionFieldForm L z S → A.idealNorm (extendedIdeal L 𝔰') z = A.idealNorm (extendedIdeal L 𝔰) z ^ d * idealNormAt L 𝔍 S z) ∧
        ∀ S ∈ levelModel A L 𝔰, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) 𝔰' S =
          Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) 𝔰) d) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍) S

theorem normalizedBlowupIsLevelModel_of_everywhere {g : RankOneBase kk} (h : NormalizedBlowupIsLevelModelEverywhere g) : NormalizedBlowupIsLevelModel g := fun A L 𝔰 hL hs V' 𝔍 hV hJ hp hst => by
  obtain ⟨𝔰', d, h1, h2, h3, h4, -⟩ := h A L 𝔰 hL hs V' 𝔍 hV hJ hp hst
  exact ⟨𝔰', d, h1, h2, h3, h4⟩

end Desingularization.SemistableReduction.LevelIdeals
