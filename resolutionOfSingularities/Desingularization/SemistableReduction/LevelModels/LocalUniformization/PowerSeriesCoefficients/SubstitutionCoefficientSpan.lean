import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem coeff_subst_mem_span {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K) (hc : HasCoeffsInWithoutConstant (R : Set K) c) (e : σ' →₀ ℕ) :
    coeff e (subst c F) ∈
      span R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree e ∧ g = coeff d F} := by
  classical
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero (fun i => (hc i).2)
  have hord : ∀ d : σ →₀ ℕ,
      ((Finsupp.degree d : ℕ) : ℕ∞) ≤ (d.prod fun s n => c s ^ n).order := by
    intro d
    unfold Finsupp.prod
    refine le_trans ?_ (le_order_prod _ _)
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact Finset.sum_le_sum (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hc s).2)
  rw [coeff_subst ha]
  refine finsum_induction (fun x => x ∈ span R _) (Submodule.zero_mem _)
    (fun x y hx hy => Submodule.add_mem _ hx hy) (fun d => ?_)
  show _ ∈ Submodule.span R _
  rw [smul_eq_mul, mul_comm]
  by_cases hd : Finsupp.degree d ≤ Finsupp.degree e
  · have h1 := FlattenComposeExpansions.hasCoeffsIn_finsuppProd_pow (fun i => (hc i).1) d e
    exact (Submodule.span R _).smul_mem (⟨_, h1⟩ : R) (Submodule.subset_span ⟨d, hd, rfl⟩)
  · have h0 : coeff e (d.prod fun s n => c s ^ n) = 0 := by
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (hord d)
      exact_mod_cast (lt_of_not_ge hd)
    rw [h0, zero_mul]
    exact Submodule.zero_mem _

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
