import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCoefficient
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData p T E r f)

theorem exists_monomial_eq_algebraMap (a : H.wt.ker) : ∃ g : K', H.χ a = algebraMap K' K'' g := by
  obtain ⟨g, hg⟩ := H.χ_wt a
  have ha : H.wt a = 0 := a.2
  refine ⟨g, ?_⟩
  rw [hg, ha, zpow_zero, mul_one]

noncomputable def weightZeroCharacter (a : H.wt.ker) : K' := Classical.choose (exists_monomial_eq_algebraMap H a)

theorem algebraMap_weightZeroCharacter (a : H.wt.ker) : algebraMap K' K'' (weightZeroCharacter H a) = H.χ a :=
  (Classical.choose_spec (exists_monomial_eq_algebraMap H a)).symm

theorem weightZeroCharacter_add (a b : H.wt.ker) : weightZeroCharacter H (a + b) = weightZeroCharacter H a * weightZeroCharacter H b := by
  apply (algebraMap K' K'').injective
  rw [map_mul, algebraMap_weightZeroCharacter, algebraMap_weightZeroCharacter, algebraMap_weightZeroCharacter]
  exact H.χ_add a b

theorem weightZeroCharacter_zero : weightZeroCharacter H 0 = 1 := by
  apply (algebraMap K' K'').injective
  rw [map_one, algebraMap_weightZeroCharacter]
  exact H.χ_zero

theorem weightZeroCharacter_ne_zero (a : H.wt.ker) : weightZeroCharacter H a ≠ 0 := by
  intro h
  apply H.χ_ne a
  rw [← algebraMap_weightZeroCharacter, h, map_zero]

noncomputable def weightZeroCharacterHom : Multiplicative H.wt.ker →* K'ˣ where
  toFun a := Units.mk0 (weightZeroCharacter H (Multiplicative.toAdd a)) (weightZeroCharacter_ne_zero H _)
  map_one' := by ext; simp [weightZeroCharacter_zero]
  map_mul' a b := by ext; simp [weightZeroCharacter_add]

theorem weightZeroCharacterHom_apply_ofAdd (a : H.wt.ker) : ((weightZeroCharacterHom H (Multiplicative.ofAdd a) : K'ˣ) : K') = weightZeroCharacter H a := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
