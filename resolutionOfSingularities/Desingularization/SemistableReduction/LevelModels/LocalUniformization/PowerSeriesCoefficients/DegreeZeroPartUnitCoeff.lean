import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ β : Type}

theorem extendByZeroLeft_ne_zero {d : β →₀ ℕ} (hd : d ≠ 0) : extendByZeroLeft (σ := σ) d ≠ 0 := by
  intro h
  apply hd
  have := sumFinsuppEquivProdFinsupp_extendByZeroLeft_snd (σ := σ) d
  rw [h, sumFinsuppEquivProdFinsupp_zero] at this
  exact this.symm

theorem coeff_extendByZeroLeft_degreeZeroPartInr {d : β →₀ ℕ} (hd : d ≠ 0) (F : MvPowerSeries (σ ⊕ β) K) : coeff (extendByZeroLeft d) (degreeZeroPartInr F) = 0 := by
  classical
  rw [DegreeZeroInRight.degreeZeroPartInr_eq_degreeZeroInRight, DegreeZeroInRight.coeff_degreeZeroInRight, if_neg]
  intro hall
  apply hd
  ext b
  rw [← extendByZeroLeft_inr (σ := σ) d b]
  exact hall b

theorem coeff_zero_degreeZeroPartInr (F : MvPowerSeries (σ ⊕ β) K) : coeff 0 (degreeZeroPartInr F) = coeff 0 F := by
  classical
  rw [DegreeZeroInRight.degreeZeroPartInr_eq_degreeZeroInRight, DegreeZeroInRight.coeff_degreeZeroInRight, if_pos (fun b => Finsupp.zero_apply)]

theorem hasUnitCoeff_of_isUnitIn_coeff_zero {z : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (h : IsUnitIn z (coeff 0 F)) : HasUnitCoeff z F := ⟨0, h⟩

theorem isUnitIn_add_one_of_not_isUnitIn {z : Subalgebra vk.integer K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {h : K} (hh : h ∈ z) (hn : ¬ IsUnitIn z h) :
    IsUnitIn z (h + 1) := by
  rcases hz (-h) (z.neg_mem hh) with h1 | h1
  · exfalso
    apply hn
    refine ⟨hh, fun e => h1.2.1 (by rw [e, neg_zero]), ?_⟩
    have := z.neg_mem h1.2.2
    rwa [inv_neg, neg_neg] at this
  · have e : (1 : K) - -h = h + 1 := by ring
    rwa [e] at h1

theorem one_mem_monomials_of_mem {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} {g : K} (hg : g ∈ monomials π z) : (1 : K) ∈ monomials π z := by
  refine ⟨z.one_mem, one_ne_zero, fun x hx => ⟨(hg.2.2 hx).1, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
