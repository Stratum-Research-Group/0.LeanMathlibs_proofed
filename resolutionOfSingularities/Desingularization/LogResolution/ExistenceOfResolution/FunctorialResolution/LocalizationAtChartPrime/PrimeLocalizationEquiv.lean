import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.ContractedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.PrimeLocalizationEquiv

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.exists_prime_localization_equiv {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    {A A' C : Subalgebra k K} {P0 : Ideal A} (hP0 : P0.IsPrime) (hAA' : A ≤ A')
    (hR'C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ≤ C) (hA'C : A' ≤ C)
    (hCle : C ≤ Algebra.adjoin k ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 : Set K) ∪ (A' : Set K)))
    (P₁ : Ideal C) (hP₁ : P₁.IsPrime)
    (hN : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0), ∀ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ P₁) :
    ∃ P' : Ideal A', P'.IsPrime ∧ Nonempty (Localization.AtPrime P₁ ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' P') ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' P') := by
  have hCL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization_contracted hP0 hAA' hR'C hA'C hCle hP₁
  have hpr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal_isPrime hA'C hP₁
  letI : Algebra C (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁)) := (Subalgebra.inclusion hCL).toRingHom.toAlgebra
  have hLoc : IsLocalization P₁.primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁)) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
    · have hy : (y : C) ∉ P₁ := y.2
      have hy0 : ((y : C) : K) ≠ 0 := fun h => hy (by rw [show (y : C) = 0 from Subtype.ext h]; exact zero_mem _)
      exact IsUnit.of_mul_eq_one (⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization_contracted hA'C hCL hP₁ hy⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁))
        (Subtype.ext (mul_inv_cancel₀ hy0))
    · obtain ⟨a, b, hb, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_localization_iff hpr).1 z.2
      refine ⟨(⟨a, hA'C a.2⟩, ⟨⟨b, hA'C b.2⟩, fun h => hb ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_contractedIdeal hA'C b).2 h)⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁, hpr,
    ⟨(IsLocalization.algEquiv P₁.primeCompl (Localization.AtPrime P₁)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁))).toRingEquiv⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨hCL (hR'C hx), fun hu => ?_⟩
  have hxP := hN x ⟨hx, hnu⟩ (hR'C hx)
  obtain ⟨a, b, hb, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_localization_iff hpr).1 hu.2.2
  have hx0 := hu.2.1
  have hbx : (⟨b, hA'C b.2⟩ : C) = ⟨x, hR'C hx⟩ * ⟨a, hA'C a.2⟩ := Subtype.ext (by
    show (b : K) = x * a
    rw [eq_div_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem hb)] at e
    rw [← e, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul])
  exact hb ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_contractedIdeal hA'C b).2 (by rw [hbx]; exact P₁.mul_mem_right _ hxP))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.localization_chart_exists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.LocalizationOfChartAdjoin.{u} p := by
  intro K _ _ A R' hR' A' T hAA' hC P₁ hP₁ hN
  obtain ⟨P0, hP0, rfl⟩ := hR'
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.exists_prime_localization_equiv hP0 hAA' (hC ▸ fun x hx => Algebra.subset_adjoin (Or.inl hx))
    (hC ▸ fun x hx => Algebra.subset_adjoin (Or.inr hx)) hC.ge P₁ hP₁ hN

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.PrimeLocalizationEquiv
