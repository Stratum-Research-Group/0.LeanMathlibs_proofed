import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Retractions.Retraction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.RegularModelOfCenter
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootApproximation
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardForm
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.RootDistance Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem mem_of_refine (hR : IsRefinement k Ω w) {C : MonomialChart w K} {A : Subalgebra (valuationRing k w) Ω} {u : Ω} {Ψ : Finset Ω}
    {φ : Finset (Polynomial Ω)} (hG : IsGoodModel w C A u Ψ φ) (hu : C.monomial u) {e P : Ω} (he : C.monomial e) (hP : C.monomial P) {q : ℕ}
    {f₀ : Ω} {ρq : ℝ≥0} (hB : MemValueSet w C f₀ ρq) (hM : ∀ i < q, w (P * u ^ i * e ^ (q - i)) < ρq) (n : ℕ → ℤ)
    (X : Finset Ω) (hX : ∀ x ∈ X, C.monomial x) :
    ∃ C' : MonomialChart w K, IsGoodModel w C' A u Ψ φ ∧ C.R ≤ C'.R ∧ (∀ g, C.HasCenterOn g → C'.HasCenterOn g) ∧ (∀ x ∈ X, C'.HasCenterOn x) ∧
      MemValueSet w C' (f₀ + ∑ i ∈ Finset.range q, (n i : Ω) * (P * u ^ i * e ^ (q - i))) ρq := by
  classical
  obtain ⟨β₀, hβ₀, hβ₀w, hβ₀R⟩ := hB
  let M : ℕ → Ω := fun i => P * u ^ i * e ^ (q - i)
  have hMm : ∀ i, C.monomial (M i) := fun i => (hP.mul (hu.pow i)).mul (he.pow _)
  let 𝓜 : Finset Ω := insert β₀ ((Finset.range q).image M)
  have h𝓜 : ∀ x ∈ 𝓜, C.monomial x ∧ w x < ρq := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hβ₀, hβ₀w⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨hMm i, hM i (Finset.mem_range.1 hi)⟩
  obtain ⟨β', hβ'm, hβ'max⟩ := Finset.exists_max_image 𝓜 w ⟨β₀, Finset.mem_insert_self _ _⟩
  have hβ' := (h𝓜 β' hβ'm).1
  have hβ'0 : β' ≠ 0 := MonomialChart.monomial.ne_zero hβ'
  obtain ⟨C', hle, hS, hM', hF, hSe, hD, -⟩ := hR K C (𝓜.image (· / β') ∪ X) (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (h𝓜 y hy).1.div hβ'
    · exact hX x hx) 0 zero_lt_one
  have hdiv : ∀ y ∈ 𝓜, y / β' ∈ C'.R := fun y hy =>
    (hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))).2.1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hβ'max y hy) zero_le)
  refine ⟨C', ⟨hD _ hG.1, fun a ha => hSe a (hG.2.1 a ha), fun Q hQ => hM' _ (hG.2.2.1 Q hQ), fun hU => ?_⟩, hle, hSe,
    fun x hx => hS x (Finset.mem_union_right _ hx), β', hM' _ hβ', (h𝓜 β' hβ'm).2, ?_⟩
  · obtain ⟨β, hβ, h1, h2⟩ := hG.2.2.2 hU
    exact ⟨β, hM' _ hβ, h1, hle h2⟩
  · have hβ₀0 : β₀ ≠ 0 := MonomialChart.monomial.ne_zero hβ₀
    have e1 : (f₀ + ∑ i ∈ Finset.range q, (n i : Ω) * (P * u ^ i * e ^ (q - i))) / β' =
        f₀ / β₀ * (β₀ / β') + ∑ i ∈ Finset.range q, (n i : Ω) * (M i / β') := by
      rw [add_div, Finset.sum_div]
      congr 1
      · field_simp
      · exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]
    rw [e1]
    refine add_mem (mul_mem (hle hβ₀R) (hdiv _ (Finset.mem_insert_self _ _))) (sum_mem fun i hi => ?_)
    exact mul_mem (intCast_mem _ _) (hdiv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
