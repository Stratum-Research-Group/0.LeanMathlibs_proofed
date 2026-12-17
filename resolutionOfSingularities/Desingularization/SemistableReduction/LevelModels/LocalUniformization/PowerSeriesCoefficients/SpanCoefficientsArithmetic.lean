import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem mem_span_iff_mem_submoduleSpan {R : Subalgebra vk.integer K} {S : Set K} {x : K} :
    x ∈ span R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem hasCoeffsIn_mul {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_one {R : Subalgebra vk.integer K} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_pow {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (n : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ n) := by
  induction n with
  | zero => simpa using (hasCoeffsIn_one (R := R) (σ := σ))
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

theorem hasCoeffsIn_finsuppProd_pow {R : Subalgebra vk.integer K} {c : σ → MvPowerSeries σ' K} (hc : ∀ s, HasCoeffsIn (R : Set K) (c s))
    (d : σ →₀ ℕ) : HasCoeffsIn (R : Set K) (d.prod fun s n => c s ^ n) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun F => HasCoeffsIn (R : Set K) F) (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one
    fun s _ => hasCoeffsIn_pow (hc s) _

theorem hasCoeffsIn_span_mul {R : Subalgebra vk.integer K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (span R S) G) : HasCoeffsIn (span R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul, mem_span_iff_mem_submoduleSpan]
  refine Submodule.sum_mem _ fun p _ => ?_
  exact Submodule.smul_mem (Submodule.span R S) (⟨_, hF p.1⟩ : R) (hG p.2)

theorem finsum_mem_span {R : Subalgebra vk.integer K} {S : Set K} {ι : Type*} (f : ι → K)
    (hf : ∀ i, f i ∈ span R S) : (∑ᶠ i, f i) ∈ span R S := by
  classical
  rw [finsum_def]
  split_ifs
  · exact Submodule.sum_mem _ fun i _ => hf i
  · exact Submodule.zero_mem _

theorem hasCoeffsIn_span_subst [Finite σ] {R : Subalgebra vk.integer K} {S : Set K} {c : σ → MvPowerSeries σ' K}
    {F : MvPowerSeries σ K} (hc : HasCoeffsInWithoutConstant (R : Set K) c) (hF : HasCoeffsIn (span R S) F) :
    HasCoeffsIn (span R S) (subst c F) := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero fun s => (hc s).2
  intro e
  rw [coeff_subst ha]
  refine finsum_mem_span _ fun d => ?_
  have hp : coeff e (d.prod fun s n => c s ^ n) ∈ R := hasCoeffsIn_finsuppProd_pow (fun s => (hc s).1) d e
  rw [mem_span_iff_mem_submoduleSpan, smul_eq_mul, mul_comm]
  exact Submodule.smul_mem (Submodule.span R S) (⟨_, hp⟩ : R) (hF d)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
