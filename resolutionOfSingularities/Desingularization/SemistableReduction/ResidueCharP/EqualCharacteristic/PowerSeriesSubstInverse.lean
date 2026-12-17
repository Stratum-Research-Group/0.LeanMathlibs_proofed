import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FormalInverseFunction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem SubstitutionInverse.exists_subst_inverse_of_isUnitIn_det : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries σ' K) (a : σ → σ'), HasCoeffsInWithoutConstant R c →
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i))) →
    ∃ c' : σ' → MvPowerSeries σ K, HasCoeffsInWithoutConstant R c' ∧ ∀ F : MvPowerSeries σ K, subst c' (subst c F) = F := by
  intro K _ _ σ σ' _ _ _ R c a hc hU
  obtain ⟨c', h1, h2, h3⟩ := VanishesBelowDegree.exists_subst_leftInverse_of_det_inv_mem R.toSubring c a (fun i => (hc i).1) (fun i => (hc i).2) hU
  exact ⟨c', fun j => ⟨h1 j, h2 j⟩, h3⟩

theorem SubstitutionInverse.exists_algEquiv_linearExtension : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ), IsDeformationMap τ →
    ∃ θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K, (∀ F, θ F = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.linearExtension τ F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, MapsCoeffsInto τ S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F :=
  fun τ hτ => VanishesBelowDegree.exists_algEquiv_eq_linearExtension_of_isDeformationMap τ hτ

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
