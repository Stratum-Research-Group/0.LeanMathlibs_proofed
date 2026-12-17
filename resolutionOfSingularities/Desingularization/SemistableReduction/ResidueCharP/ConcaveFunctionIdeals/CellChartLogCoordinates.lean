import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartConstruction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartExistence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelTerm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem polytopeMonoid_eq_of_valuation_eq {r m : ℕ} (t t₁ : Fin m → Fin r → g.Ebˣ) (h : ∀ s i, g.vE (t₁ s i : g.Eb) = g.vE (t s i : g.Eb)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t₁ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
  ext q
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_ofPred_eq]
  refine forall_congr' fun s => ?_
  rw [map_mul, map_mul, Units.coe_prod, Units.coe_prod, map_prod, map_prod]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, h]

def restrictLogCoordinates {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (t₁ : Fin C.m → Fin C.r → g.Ebˣ)
    (h : ∀ s i, g.vE (t₁ s i : g.Eb) = g.vE (C.t s i : g.Eb)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates.mk C.r C.c C.d C.m C.e t₁ C.y C.W C.hor
    (by rw [polytopeMonoid_eq_of_valuation_eq C.t t₁ h]; exact C.sharp) (by rw [polytopeMonoid_eq_of_valuation_eq C.t t₁ h]; exact C.maxl) C.res C.sep C.dim C.bdry

noncomputable def verticesInValuedField (L : FunctionFieldForm g K) {r m : ℕ} (τ : Fin m → Fin r → ℤ) : Fin m → Fin r → g.Ebˣ :=
  fun s i => Units.mk0 L.ϖ L.ne ^ τ s i

theorem valuation_vertices (L : FunctionFieldForm g K) {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (i : Fin r) :
    g.vE (verticesInValuedField L τ s i : g.Eb) = g.vE L.ϖ ^ τ s i := by
  simp [verticesInValuedField, Units.val_zpow_eq_zpow_val]

theorem vertices_mem_valuedField (L : FunctionFieldForm g K) {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (i : Fin r) : (verticesInValuedField L τ s i : g.Eb) ∈ L.E := by
  simp only [verticesInValuedField, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact zpow_mem L.mem _

theorem isPoint_of_mem_cellChart {L : FunctionFieldForm g K} {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {S : Subalgebra L.valuation.integer L.FormField}
    (hS : S ∈ W) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS
  exact ⟨A, hs A hA, hSA⟩

end

end Desingularization.SemistableReduction.LevelIdeals
