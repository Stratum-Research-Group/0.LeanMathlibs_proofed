import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogenizationAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
universe u

section
variable {R : Type*} [CommRing R] {σ β : Type}

noncomputable def degreeZeroInRight (F : MvPowerSeries (σ ⊕ β) R) : MvPowerSeries (σ ⊕ β) R :=
  fun d => by classical exact if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0

open Classical in
theorem coeff_degreeZeroInRight (F : MvPowerSeries (σ ⊕ β) R) (d : σ ⊕ β →₀ ℕ) :
    coeff d (degreeZeroInRight F) = if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0 := rfl

theorem degreeZeroInRight_mul (F G : MvPowerSeries (σ ⊕ β) R) : degreeZeroInRight (F * G) = degreeZeroInRight F * degreeZeroInRight G := by
  classical
  ext d
  rw [coeff_degreeZeroInRight, coeff_mul, coeff_mul]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : ∀ b, p.1 (Sum.inr b) = 0 := fun b => by
      have e := congrArg (fun x => x (Sum.inr b)) hp
      simp only [Finsupp.add_apply] at e
      have := h b; omega
    have h2 : ∀ b, p.2 (Sum.inr b) = 0 := fun b => by
      have e := congrArg (fun x => x (Sum.inr b)) hp
      simp only [Finsupp.add_apply] at e
      have := h b; omega
    rw [coeff_degreeZeroInRight, coeff_degreeZeroInRight, if_pos h1, if_pos h2]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_degreeZeroInRight, coeff_degreeZeroInRight]
    by_cases h1 : ∀ b, p.1 (Sum.inr b) = 0
    · by_cases h2 : ∀ b, p.2 (Sum.inr b) = 0
      · exfalso; apply h; intro b; rw [← hp, Finsupp.add_apply, h1, h2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem degreeZeroInRight_add (F G : MvPowerSeries (σ ⊕ β) R) : degreeZeroInRight (F + G) = degreeZeroInRight F + degreeZeroInRight G := by
  classical
  ext d
  rw [map_add, coeff_degreeZeroInRight, coeff_degreeZeroInRight, coeff_degreeZeroInRight, map_add]
  split_ifs <;> simp

theorem degreeZeroInRight_one : degreeZeroInRight (1 : MvPowerSeries (σ ⊕ β) R) = 1 := by
  classical
  ext d
  rw [coeff_degreeZeroInRight, coeff_one]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exfalso; apply h1; intro b; rw [h2]; rfl
  · rfl

theorem degreeZeroInRight_zero : degreeZeroInRight (0 : MvPowerSeries (σ ⊕ β) R) = 0 := by
  classical
  ext d
  rw [coeff_degreeZeroInRight]
  split_ifs <;> simp

noncomputable def degreeZeroInRightRingHom : MvPowerSeries (σ ⊕ β) R →+* MvPowerSeries (σ ⊕ β) R where
  toFun := degreeZeroInRight
  map_one' := degreeZeroInRight_one
  map_mul' := degreeZeroInRight_mul
  map_zero' := degreeZeroInRight_zero
  map_add' := degreeZeroInRight_add

theorem degreeZeroInRightRingHom_apply (F : MvPowerSeries (σ ⊕ β) R) : degreeZeroInRightRingHom F = degreeZeroInRight F := rfl

theorem degreeZeroInRight_degreeZeroInRight (F : MvPowerSeries (σ ⊕ β) R) : degreeZeroInRight (degreeZeroInRight F) = degreeZeroInRight F := by
  classical
  ext d
  rw [coeff_degreeZeroInRight, coeff_degreeZeroInRight]
  split_ifs <;> rfl
end

section
variable {K : Type u} [Field K] {σ β : Type}

theorem degreeZeroPartInr_eq_degreeZeroInRight (F : MvPowerSeries (σ ⊕ β) K) : degreeZeroPartInr F = degreeZeroInRight F := rfl

theorem degreeZeroInRight_rename_inl (F : MvPowerSeries σ K) : degreeZeroInRight (rename (Sum.inl : σ → σ ⊕ β) F) = rename Sum.inl F := by
  classical
  ext d
  rw [coeff_degreeZeroInRight]
  split_ifs with h
  · rfl
  · symm
    apply coeff_rename_eq_zero_of_not_exists
    rintro ⟨d₀, rfl⟩
    apply h
    intro b
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; cases hx)
end

theorem isLocalRing_of_isLocalSubalgebra {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {z : Subalgebra vk.integer K}
    (hz : IsLocalSubalgebra z) : IsLocalRing z := by
  have : Nontrivial z := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hz a.1 a.2 with h | h
  · exact Or.inl ((isUnitIn_iff_isUnit z a).mp h)
  · right
    rw [← isUnitIn_iff_isUnit z]
    simpa using h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
