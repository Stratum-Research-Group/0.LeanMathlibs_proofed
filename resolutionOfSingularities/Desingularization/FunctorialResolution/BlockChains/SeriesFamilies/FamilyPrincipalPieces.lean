import Desingularization.SemistableReduction.SeriesFamilies.FamilyPrincipalPieces
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeFamilyLifts.exists_principal_pieces_of_family (hB : SubalgebraSpectrumProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : PresentationFamily A.F.X) :
    ∃ (J : Type) (_ : Finite J) (lab : J → m.ι) (h g : J → A.K),
      (∀ s, h s ∈ m.A (lab s) ∧ h s ≠ 0 ∧ g s ∈ away (m.A (lab s)) (h s) ∧ g s ≠ 0 ∧
        ∀ R ∈ Desingularization.LogRegularModels.spec (away (m.A (lab s)) (h s)), A.F.π R = Desingularization.LogRegularModels.spanIn R {g s}) ∧
      ∀ l, ∀ R ∈ Desingularization.LogRegularModels.spec (m.A l), ∃ s, lab s = l ∧ Desingularization.LogRegularModels.IsUnitIn R (h s) := by
  classical
  choose T hTf hTA hTcov hTg using fun l => exists_finite_principal_cover hB A.F.idl A.pp (m.chart l).1 (m.chart l).2.1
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

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
