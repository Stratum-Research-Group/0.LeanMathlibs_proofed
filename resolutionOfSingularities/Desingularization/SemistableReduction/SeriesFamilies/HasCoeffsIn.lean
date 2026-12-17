import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ Desingularization.LogRegularModels.spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_one {R : Subalgebra k K} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_pow {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (n : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ n) := by
  induction n with
  | zero => simpa using (hasCoeffsIn_one (R := R) (σ := σ))
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

theorem hasCoeffsIn_finsuppProd_pow {R : Subalgebra k K} {c : σ → MvPowerSeries σ' K} (hc : ∀ s, HasCoeffsIn (R : Set K) (c s))
    (d : σ →₀ ℕ) : HasCoeffsIn (R : Set K) (d.prod fun s n => c s ^ n) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun F => HasCoeffsIn (R : Set K) F) (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one
    fun s _ => hasCoeffsIn_pow (hc s) _

theorem hasCoeffsIn_mul_span {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) G) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul, mem_spanIn_iff_mem_span]
  refine Submodule.sum_mem _ fun p _ => ?_
  exact Submodule.smul_mem (Submodule.span R S) (⟨_, hF p.1⟩ : R) (hG p.2)

theorem finsum_mem_spanIn {R : Subalgebra k K} {S : Set K} {ι : Type*} (f : ι → K)
    (hf : ∀ i, f i ∈ Desingularization.LogRegularModels.spanIn R S) : (∑ᶠ i, f i) ∈ Desingularization.LogRegularModels.spanIn R S := by
  classical
  rw [finsum_def]
  split_ifs
  · exact Submodule.sum_mem _ fun i _ => hf i
  · exact Submodule.zero_mem _

theorem hasCoeffsIn_span_subst [Finite σ] {R : Subalgebra k K} {S : Set K} {c : σ → MvPowerSeries σ' K}
    {F : MvPowerSeries σ K} (hc : HasZeroConstantCoeffIn (R : Set K) c) (hF : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) F) :
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (subst c F) := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero fun s => (hc s).2
  intro e
  rw [coeff_subst ha]
  refine finsum_mem_spanIn _ fun d => ?_
  have hp : coeff e (d.prod fun s n => c s ^ n) ∈ R := hasCoeffsIn_finsuppProd_pow (fun s => (hc s).1) d e
  rw [mem_spanIn_iff_mem_span, smul_eq_mul, mul_comm]
  exact Submodule.smul_mem (Submodule.span R S) (⟨_, hp⟩ : R) (hF d)

end Desingularization.SemistableReduction.BallFamilies.CoeffSpan
