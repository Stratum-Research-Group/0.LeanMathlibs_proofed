import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

def HIdealPrincipalOfPhiEqTop (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ x ∈ monomialsAtPoint L ξ, ∀ R ∈ Y, R ≤ ξ → (1 : L.FormField) ∈ φ R →
    ∃ h₀ ∈ monomialMultipleIdeal L ξ x R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (h₀ / x) ∧ ∀ h ∈ monomialMultipleIdeal L ξ x R, h / h₀ ∈ R

def PreimageIdealIsCoherent [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X)
    (J' : Desingularization.LogRegularModels.IdealSheaf kk K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → Desingularization.LogRegularModels.IsCoherentIdeal F'.X J' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y (preimageIdeal Y ρ J')

end Desingularization.SemistableReduction.LevelIdeals
