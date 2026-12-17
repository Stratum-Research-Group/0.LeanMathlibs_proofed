import Desingularization.SemistableReduction.SeriesFamilies.BallPresentationSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ β : Type}

theorem inrMultiIndex_ne_zero {d : β →₀ ℕ} (hd : d ≠ 0) : inrMultiIndex (σ := σ) d ≠ 0 := by
  intro h
  apply hd
  have := snd_inrMultiIndex (σ := σ) d
  rw [h, sumFinsuppEquivProdFinsupp_zero] at this
  exact this.symm

theorem coeff_inrMultiIndex_constantPartInAddedVars {d : β →₀ ℕ} (hd : d ≠ 0) (F : MvPowerSeries (σ ⊕ β) K) : coeff (inrMultiIndex d) (constantPartInAddedVars F) = 0 := by
  classical
  rw [AddedVariables.constantPartInAddedVars_eq_inrDegreeZeroPart, AddedVariables.coeff_inrDegreeZeroPart, if_neg]
  intro hall
  apply hd
  ext b
  rw [← inrMultiIndex_inr (σ := σ) d b]
  exact hall b

theorem coeff_zero_constantPartInAddedVars (F : MvPowerSeries (σ ⊕ β) K) : coeff 0 (constantPartInAddedVars F) = coeff 0 F := by
  classical
  rw [AddedVariables.constantPartInAddedVars_eq_inrDegreeZeroPart, AddedVariables.coeff_inrDegreeZeroPart, if_pos (fun b => Finsupp.zero_apply)]

theorem hasUnitCoeff_of_isUnitIn_constantCoeff {z : Subalgebra k K} {F : MvPowerSeries σ K} (h : Desingularization.LogRegularModels.IsUnitIn z (coeff 0 F)) : HasUnitCoeff z F := ⟨0, h⟩

theorem isUnitIn_add_one_of_not_isUnitIn {z : Subalgebra k K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {h : K} (hh : h ∈ z) (hn : ¬ Desingularization.LogRegularModels.IsUnitIn z h) :
    Desingularization.LogRegularModels.IsUnitIn z (h + 1) := by
  rcases hz (-h) (z.neg_mem hh) with h1 | h1
  · exfalso
    apply hn
    refine ⟨hh, fun e => h1.2.1 (by rw [e, neg_zero]), ?_⟩
    have := z.neg_mem h1.2.2
    rwa [inv_neg, neg_neg] at this
  · have e : (1 : K) - -h = h + 1 := by ring
    rwa [e] at h1

theorem one_mem_monomials_of_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} {g : K} (hg : g ∈ Desingularization.LogRegularModels.monomials π z) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π z := by
  refine ⟨z.one_mem, one_ne_zero, fun x hx => ⟨(hg.2.2 hx).1, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span rfl

end
end Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
