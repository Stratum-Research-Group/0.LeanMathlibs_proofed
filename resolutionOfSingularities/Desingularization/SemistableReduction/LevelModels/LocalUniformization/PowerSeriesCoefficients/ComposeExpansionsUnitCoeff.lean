import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallExpansionCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem hasUnitCoeff_composeExpansions {K : Type u} [Field K] [Algebra k K] {σ β : Type} {z : Subalgebra vk.integer K}
    (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (h0 : ∀ f, constantCoeff (τ₂ f) = f) (x : K)
    (h : HasUnitCoeff z (τ₁ x)) : HasUnitCoeff z (composeExpansions τ₁ τ₂ x) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0), ?_⟩
  rw [coeff_composeExpansions, Equiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply, h0]
  exact hd

theorem renameEquiv_C_mul {K : Type u} [Field K] {σ σ' : Type} (e : σ ≃ σ') (c : K) (S : MvPowerSeries σ K) :
    renameEquiv K e (MvPowerSeries.C c * S) = MvPowerSeries.C c * renameEquiv K e S := by
  rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgEquiv.commutes, ← MvPowerSeries.c_eq_algebraMap]

theorem isPresentationWordAt_append (htor : TorusPresentationProperties vk) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {C : EquivariantVarietyWithBoundary vk K j}
    {c c' : PresentationChain C C.X} {mb : PresentationFamily C.X} (hM : c'.M = c.M ++ [mb]) {z : Subalgebra vk.integer K} {l : List (LocalPresentation vk K)}
    (hl : c.IsPresentationWordAt z l) {p : LocalPresentation vk K} (hp : p ∈ mb.presentationsAt z) : c'.IsPresentationWordAt z (l ++ [p]) := by
  obtain ⟨l', rfl, h⟩ := hl
  refine ⟨l' ++ [p], by rw [htor.congr c'.isTor c.isTor]; rfl, ?_⟩
  rw [hM]
  exact List.rel_append h (List.Forall₂.cons hp List.Forall₂.nil)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
