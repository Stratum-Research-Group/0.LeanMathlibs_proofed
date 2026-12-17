import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Jets
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {g : Ω ≃ₐ[k] Ω} {z aj : Ω} {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
variable (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRS : ∀ x ∈ R, x ∈ S) (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ S)
include hRS hz hz0 haj

theorem exists_eq_jet_add_pow_mul_of_tailsMem {f : L} (hT : TailsMem A g z aj S f) (E : ℕ) :
    ∃ T ∈ S, g f = jet A z aj f E + z ^ E * T :=
  ⟨_, hT E, by field_simp; ring⟩

theorem tailsMem_mul (f h : L) (hf : ∀ e, A.coeff e f ∈ R) (hh : ∀ e, A.coeff e h ∈ R)
    (Tf : TailsMem A g z aj S f) (Th : TailsMem A g z aj S h) : TailsMem A g z aj S (f * h) := by
  intro E
  obtain ⟨T₁, hT₁, e₁⟩ := exists_eq_jet_add_pow_mul_of_tailsMem R hRS hz hz0 haj Tf E
  obtain ⟨T₂, hT₂, e₂⟩ := exists_eq_jet_add_pow_mul_of_tailsMem R hRS hz hz0 haj Th E
  have hD := jet_mul_sub_jet_div_pow_mem R hRS hz hz0 haj (A := A) f h hf hh E
  have hP := jet_mem R hRS hz hz0 haj (A := A) f hf E
  have hQ := jet_mem R hRS hz hz0 haj (A := A) h hh E
  have eq : (g ((f * h : L) : Ω) - jet A z aj (f * h) E) / z ^ E =
      (jet A z aj f E * jet A z aj h E - jet A z aj (f * h) E) / z ^ E +
        (jet A z aj f E * T₂ + jet A z aj h E * T₁ + z ^ E * T₁ * T₂) := by
    rw [IntermediateField.coe_mul, map_mul, e₁, e₂]; field_simp; ring
  rw [eq]
  exact add_mem hD (add_mem (add_mem (mul_mem hP hT₂) (mul_mem hQ hT₁))
    (mul_mem (mul_mem (pow_mem (hRS _ hz) _) hT₁) hT₂))

theorem tailsMem_add (f h : L) (Tf : TailsMem A g z aj S f) (Th : TailsMem A g z aj S h) : TailsMem A g z aj S (f + h) := by
  intro E
  have eq : (g ((f + h : L) : Ω) - jet A z aj (f + h) E) / z ^ E =
      (g f - jet A z aj f E) / z ^ E + (g h - jet A z aj h E) / z ^ E := by
    rw [IntermediateField.coe_add, map_add, jet, jet, jet, map_add, map_add, Polynomial.eval₂_add]; ring
  rw [eq]; exact add_mem (Tf E) (Th E)

theorem tailsMem_algebraMap (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) : TailsMem A g z aj S (algebraMap k L (c : k)) := by
  intro E
  rw [jet_eq_sum]
  simp only [FlowRingFormIffBallForm.coeff_algebraMap, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  have hc : ((algebraMap k L (c : k) : L) : Ω) = algebraMap k Ω (c : k) := rfl
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp only [lt_self_iff_false, if_false, sub_zero, pow_zero, div_one]
    rw [hc, AlgEquiv.commutes]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one S ((Valuation.mem_integer_iff _ _).1 c.2)
  · rw [if_pos hE, pow_zero, mul_one, hc, AlgEquiv.commutes, sub_self, zero_div]
    exact zero_mem _

theorem tailsMem_inv (h : L) (hh : ∀ e, A.coeff e h ∈ R) (hhi : ∀ e, A.coeff e h⁻¹ ∈ R) (Th : TailsMem A g z aj S h)
    (hinv : ∀ x ∈ S, normValuation Ω x = 1 → x⁻¹ ∈ S) (hg1 : normValuation Ω (g h) = 1) : TailsMem A g z aj S h⁻¹ := by
  have hgS : g h ∈ S := by have := Th 0; simpa [jet_eq_sum] using this
  have hgi := hinv _ hgS hg1
  have hg0 : g h ≠ 0 := fun h0 => by rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  intro E
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simpa [jet_eq_sum, map_inv₀] using hgi
  obtain ⟨T, hT, e₁⟩ := exists_eq_jet_add_pow_mul_of_tailsMem R hRS hz hz0 haj Th E
  have h0 : (h : Ω) ≠ 0 := fun h0 => hg0 (by rw [h0, map_zero])
  have hD := jet_mul_sub_jet_div_pow_mem R hRS hz hz0 haj (A := A) h h⁻¹ hh hhi E
  have hQ := jet_mem R hRS hz hz0 haj (A := A) h⁻¹ hhi E
  have h1 : jet A z aj (h * h⁻¹) E = 1 := by
    have hh0 : h ≠ 0 := fun hh0 => h0 (by rw [hh0]; rfl)
    rw [mul_inv_cancel₀ hh0, jet, map_one]
    obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    rw [PowerSeries.trunc_one, Polynomial.eval₂_one]
  rw [h1] at hD
  have eq : (g ((h⁻¹ : L) : Ω) - jet A z aj h⁻¹ E) / z ^ E =
      -((jet A z aj h E * jet A z aj h⁻¹ E - 1) / z ^ E + T * jet A z aj h⁻¹ E) * (g h)⁻¹ := by
    have : g ((h⁻¹ : L) : Ω) = (g h)⁻¹ := by rw [IntermediateField.coe_inv, map_inv₀]
    rw [this]
    have e₁' : jet A z aj h E = g h - z ^ E * T := by rw [e₁]; ring
    rw [e₁']; field_simp; ring
  rw [eq]
  exact mul_mem (neg_mem (add_mem hD (mul_mem hT hQ))) hgi

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
