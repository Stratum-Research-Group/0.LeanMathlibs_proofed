import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

structure LevelFormData {kk : Type u} [Field kk] {g : RankOneBase kk} [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedClosureFrame A ξ c)
    (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') (L : FunctionFieldForm g A.K) (Rd : LevelResidueField A ξ L) (Fm : ResidueFieldForm D L Rd) where
  sp : FormModel L A.variety
  sT : FormModel Fm.level D.F'.X
  s1 : FormModel Fm.level (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁)
  ptT : sT.VerticalPointsBijective
  pt1 : s1.VerticalPointsBijective
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs = Fm.level.formSpace D.F'.X

end Desingularization.SemistableReduction.LevelIdeals
