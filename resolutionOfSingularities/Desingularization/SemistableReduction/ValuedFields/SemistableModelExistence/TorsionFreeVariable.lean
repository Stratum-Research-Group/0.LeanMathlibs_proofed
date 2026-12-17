import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RationalRankResidueDegree
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.AlgClosedCountableValued
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality

theorem isTorsionFree_X {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hP : ValuationCharts.PerronMultiplicative k Ω w) (hA : LocalUniformization.IsAbhyankar k Ω w) : TorusCoordinates k Ω w := by
  classical
  intro l S u hl hu hSU Λ hΛ
  have hx0eq : S.x0 = algebraMap k Ω S.π * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (fun _ => -1) * u ^ (0 : ℤ) := by
    have hp : ∏ i, S.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => S.x_ne_zero i
    rw [zpow_zero, mul_one, ← S.prod_eq, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial]
    simp only [zpow_neg, zpow_one]
    rw [Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  have hxeq : ∀ i, S.x i = algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (Pi.single i 1) * u ^ (0 : ℤ) := fun i => by
    rw [map_one, one_mul, zpow_zero, mul_one, monomial_single]
  have hueq : u = algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x 0 * u ^ (1 : ℤ) := by
    rw [map_one, one_mul, monomial_zero, one_mul, zpow_one]
  set Λ' : Finset (k × (Fin S.r → ℤ) × ℤ) := Λ ∪ ({(S.π, fun _ => -1, 0)} ∪
    Finset.univ.image (fun i => ((1 : k), Pi.single i 1, (0 : ℤ)))) ∪
    (if w u < 1 then {((1 : k), 0, 1)} else ∅) with hΛ'def
  have hΛ' : ∀ m ∈ Λ', m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x m.2.1 * u ^ m.2.2) < 1 := by
    intro m hm
    rcases Finset.mem_union.1 hm with hm | hm
    · rcases Finset.mem_union.1 hm with hm | hm
      · exact hΛ m hm
      · rcases Finset.mem_union.1 hm with hm | hm
        · rw [Finset.mem_singleton] at hm; subst hm
          refine ⟨S.pi_ne, ?_⟩
          show w (algebraMap k Ω S.π * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (fun _ => -1) * u ^ (0 : ℤ)) < 1
          rw [← hx0eq]; exact S.x0_mem.2
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
          refine ⟨one_ne_zero, ?_⟩
          show w (algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (Pi.single i 1) * u ^ (0 : ℤ)) < 1
          rw [← hxeq]; exact (S.x_mem i).2
    · split_ifs at hm with hu1
      · rw [Finset.mem_singleton] at hm; subst hm
        refine ⟨one_ne_zero, ?_⟩
        show w (algebraMap k Ω 1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x 0 * u ^ (1 : ℤ)) < 1
        rw [← hueq]; exact hu1
      · simp at hm
  have hK := PotentialDecrease.essFiniteType_sup hl u
  have hxF : ∀ i, S.x i ∈ (l ⊔ k⟮u⟯ : IntermediateField k Ω) := fun i =>
    (le_sup_left : l ≤ l ⊔ k⟮u⟯) (S.mem_field (S.x_mem i).1)
  have huF : u ∈ (l ⊔ k⟮u⟯ : IntermediateField k Ω) :=
    (le_sup_right : k⟮u⟯ ≤ l ⊔ k⟮u⟯) (mem_adjoin_simple_self k u)
  have hrk : ∀ (m : ℕ) (z : Fin m → Ω), (∀ j, z j ∈ (l ⊔ k⟮u⟯ : IntermediateField k Ω)) →
      IsValueIndependent k w z → m ≤ S.r := fun m z hz hz' => by
    have := le_rationalRank hw hA hK hz hz'
    rw [← hSU.1, ← S.r_eq] at this; exact this
  obtain ⟨e, ν, γ, π', ϖ, x0', x', ζ, he, hγ, hζ, hζw, hπ', hπ1, hprod, hx0', hϖ, hϖ1, hx', hVI, hdec, hΛc⟩ :=
    Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.of_isAlgClosedNontrivialCountableValued (by
      rcases hw with h | h
      exact absurd (h _ S.pi_ne) (ne_of_lt S.pi_lt)
      exact h) hP S.valIndep hu _ hxF huF hrk Λ' hΛ'
  refine ⟨e, ν, γ, π', ϖ, x0', x', ζ, he, hγ, hζ, hζw, hπ', hπ1, hprod, hx0', hϖ, hϖ1, hx', hVI, hdec,
    fun m hm => hΛc m (Finset.mem_union_left _ (Finset.mem_union_left _ hm)), fun z hz => ?_, fun hu1 => ?_⟩
  · rcases hz with rfl | ⟨i, rfl⟩
    · obtain ⟨γ', α, β, h1, h2, h3⟩ := hΛc _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
      exact ⟨γ', α, β, h1, by rw [hx0eq]; exact h2, h3⟩
    · obtain ⟨γ', α, β, h1, h2, h3⟩ := hΛc _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
      exact ⟨γ', α, β, h1, by rw [hxeq i]; exact h2, h3⟩
  · obtain ⟨γ', α, β, h1, h2, h3⟩ := hΛc _ (Finset.mem_union_right _ (by
      rw [if_pos hu1]; exact Finset.mem_singleton_self _))
    exact ⟨γ', α, β, h1, by rw [hueq]; exact h2, h3⟩

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
