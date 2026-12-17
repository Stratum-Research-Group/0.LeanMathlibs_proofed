import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AlgebraicIndependenceOfJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem VanishesBelowDegree.exists_subst_leftInverse_of_isUnitIn_det : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries σ' K) (a : σ → σ'), HasCoeffsInWithoutConstant R c →
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i))) →
    ∃ c' : σ' → MvPowerSeries σ K, HasCoeffsInWithoutConstant R c' ∧ ∀ F : MvPowerSeries σ K, subst c' (subst c F) = F := by
  intro K _ _ σ σ' _ _ _ R c a hc hU
  obtain ⟨c', h1, h2, h3⟩ := VanishesBelowDegree.exists_subst_leftInverse_of_det_inv_mem R.toSubring c a (fun i => (hc i).1) (fun i => (hc i).2) hU
  exact ⟨c', fun j => ⟨h1 j, h2 j⟩, h3⟩

theorem VanishesBelowDegree.algebraicIndependent_of_det_linearCoeff_ne_zero : ∀ {L : Type u} [Field L] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ'),
    Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0 → AlgebraicIndependent L F :=
  fun F a h => VanishesBelowDegree.algebraicIndependent_of_det_linearCoeff_submatrix_ne_zero F a h

theorem VanishesBelowDegree.exists_algEquiv_eq_linearExtension : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ), IsDeformationMap τ →
    ∃ θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K, (∀ F, θ F = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.linearExtension τ F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, MapsCoeffsInto τ S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F :=
  fun τ hτ => VanishesBelowDegree.exists_algEquiv_eq_linearExtension_of_isDeformationMap τ hτ

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
