import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ResidueRoots
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.ChartExpansion

open Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots in
theorem exists_semistableModel {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] (hp1 : w (p : Ω) < 1) (hNP : ValuedFieldExtensions.NewtonPolygon Ω w) : RootCondition Ω w p := by
  intro P Q u e m n hpe he hu hP hQ ⟨i, hi⟩ hD
  obtain ⟨P₀, rfl⟩ := exists_lift w P hP
  obtain ⟨Q₀, rfl⟩ := exists_lift w Q hQ
  let u₀ : w.valuationSubring := ⟨u, hu.le⟩
  have hPb : P₀.map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w) ≠ 0 := by
    intro h0
    have h1 : Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w (P₀.coeff i) = 0 := by
      rw [← coeff_map, h0, coeff_zero]
    have h2 := (residue_eq_zero_iff w _).1 h1
    rw [coeff_map] at hi
    exact h2.ne hi
  have hub : Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w u₀ ≠ 0 := fun h => ((residue_eq_zero_iff w u₀).1 h).ne hu
  have hmap : (X ^ m * expand w.valuationSubring e Q₀ - C u₀ * X ^ n * P₀).map
      w.valuationSubring.subtype = X ^ m * expand Ω e (Q₀.map w.valuationSubring.subtype) -
        C u * X ^ n * P₀.map w.valuationSubring.subtype := by
    simp [Polynomial.map_sub, Polynomial.map_mul, map_expand, u₀]
  have hD0 : (X ^ m * expand w.valuationSubring e Q₀ - C u₀ * X ^ n * P₀).map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w) = 0 := by
    ext j
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    have := hD j
    rw [← hmap, coeff_map] at this
    exact this
  have heq : X ^ m * expand _ e (Q₀.map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w)) = C (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w u₀) * X ^ n * P₀.map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w) := by
    have h2 := sub_eq_zero.1 (by simpa [Polynomial.map_sub, Polynomial.map_mul, map_expand] using hD0)
    exact h2
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField w.valuationSubring) = 0 := by
    rw [← map_natCast (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w), residue_eq_zero_iff]
    simpa using hp1
  have hCr : CharP (IsLocalRing.ResidueField w.valuationSubring) p :=
    (CharP.ringChar_of_prime_eq_zero hpf.out hp0) ▸ ringChar.charP _
  obtain ⟨hQb, hle⟩ := residue_dvd hub hpe hPb heq
  refine ⟨?_, ?_⟩
  · intro h0
    have h2 : Q₀ = 0 := by
      apply map_injective _ w.valuationSubring.subtype_injective
      simpa using h0
    exact hQb (by simp [h2])
  · rw [count_eq w hNP P₀ hPb, count_eq w hNP Q₀ hQb]
    exact hle

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel
