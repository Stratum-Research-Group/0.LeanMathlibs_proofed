import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ChangeOfParametersMapCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_finite_principal_pieces (hB : SpecLocalizationProperties vk) (A : LocalizedFrame vk) (m : PresentationFamily A.F.X) :
    ∃ (J : Type) (_ : Finite J) (lab : J → m.ι) (h g : J → A.K),
      (∀ s, h s ∈ m.A (lab s) ∧ h s ≠ 0 ∧ g s ∈ away (m.A (lab s)) (h s) ∧ g s ≠ 0 ∧
        ∀ R ∈ spec (away (m.A (lab s)) (h s)), A.F.π R = span R {g s}) ∧
      ∀ l, ∀ R ∈ spec (m.A l), ∃ s, lab s = l ∧ IsUnitIn R (h s) := by
  classical
  choose T hTf hTA hTcov hTg using fun l => exists_finite_away_cover_ideal_eq_span hB A.F.idl A.pp (m.chart l).1 (m.chart l).2.1
  choose n ef hef using fun l => (hTf l).fin_embedding
  have hH : ∀ s : (Σ l, Fin (n l)), ef s.1 s.2 ∈ T s.1 := fun s => hef s.1 ▸ ⟨s.2, rfl⟩
  have hfin : Finite m.ι := m.fin
  choose hT0 gg hgg using hTg
  refine ⟨Σ l, Fin (n l), inferInstance, Sigma.fst, fun s => ef s.1 s.2, fun s => gg s.1 _ (hH s),
    fun s => ⟨hTA s.1 (hH s), hT0 s.1 _ (hH s), (hgg s.1 _ (hH s)).1, (hgg s.1 _ (hH s)).2.1,
      (hgg s.1 _ (hH s)).2.2⟩, ?_⟩
  intro l R hR
  obtain ⟨h, hh, hU⟩ := hTcov l R hR
  rw [← hef l] at hh
  obtain ⟨j, rfl⟩ := hh
  exact ⟨⟨l, j⟩, rfl, hU⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
