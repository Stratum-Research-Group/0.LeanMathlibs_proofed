import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.NormalizationSpreading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
open MvPowerSeries

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

universe u

theorem invariantLevel_of_torus {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hTor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TorusInvariantIdealOfLevel g := by
  intro A ξ c D L LT B ρs a t' hB htie hρs ha hInd R hR f hf d
  obtain ⟨x, rfl⟩ := hρs.1 f
  obtain ⟨e₁, -, -, H₁⟩ := hInd
  obtain ⟨e₂, -, -, H₂⟩ := hB.tor
  obtain ⟨e₃, -, -, H₃⟩ := D.res.tor
  obtain ⟨hf₁, E₁⟩ := H₁ x d
  obtain ⟨hf₃, E₃⟩ := H₃ (L.comapSubalgebraHom ξ x) (Finsupp.equivMapDomain (finCongr e₃.symm)
    (Finsupp.equivMapDomain (finCongr e₂) (Finsupp.equivMapDomain (finCongr e₁) d)))
  have hd : Finsupp.equivMapDomain (finCongr e₃) (Finsupp.equivMapDomain (finCongr e₃.symm)
      (Finsupp.equivMapDomain (finCongr e₂) (Finsupp.equivMapDomain (finCongr e₁) d))) =
      Finsupp.equivMapDomain (finCongr e₂) (Finsupp.equivMapDomain (finCongr e₁) d) := by
    rw [← Finsupp.equivMapDomain_trans]
    ext i
    simp [Finsupp.equivMapDomain_apply]
  have hk := (hTor.invIdl_iff D.c'.isTor D.F'.inv ha.1).1 ha.2.1 R hR (LT.incl (ρs x)) hf
    (Finsupp.equivMapDomain (finCongr e₃.symm)
      (Finsupp.equivMapDomain (finCongr e₂) (Finsupp.equivMapDomain (finCongr e₁) d)))
  rw [htie x, E₃] at hk
  rw [E₁, htie]
  have key : L.comapSubalgebraHom ξ ⟨_, hf₁⟩ = ⟨_, hf₃⟩ := Subtype.ext (by
    show L.incl _ = _
    rw [H₂]
    exact congrArg (fun dd => coeff dd (A.c.tor.τ (L.incl x))) hd.symm)
  rw [key]
  exact hk

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
