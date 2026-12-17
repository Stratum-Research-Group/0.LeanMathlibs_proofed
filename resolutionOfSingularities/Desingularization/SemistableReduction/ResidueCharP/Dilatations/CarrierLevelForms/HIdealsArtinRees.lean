import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UniformizerFormDivisibility
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PowerMultiplesInSpans
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {X : DilatationContext g} {D : MonomialData X.L} {h : X.L.FormField → X.L.FormField} {R : Subalgebra X.L.valuation.integer X.L.FormField}

theorem hPlus_mem_hPlusIdeal (hh : ∀ k, h (D.generatorMonomial k) ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) (k : Fin D.l) : hPlus D h k ∈ hPlusIdeal D R k :=
  Submodule.mul_mem_mul (Submodule.mul_mem_mul (subset_span (hh k)) (subset_span rfl))
    (prod_mem_prod _ fun k' _ => Submodule.pow_mem_pow _ (subset_span (hh k')) _)

theorem hMinus_mem_hMinusIdeal (hh : ∀ k, h (D.generatorMonomial k) ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) (k : Fin D.l) : hMinus D h k ∈ hMinusIdeal D R k :=
  Submodule.mul_mem_mul (subset_span rfl)
    (prod_mem_prod _ fun k' _ => Submodule.pow_mem_pow _ (subset_span (hh k')) _)

theorem isUnitIn_hPlus_div_monomial (hD : D.IsAdmissible X.ξ) (hu : ∀ k, IsUnitIn X.ξ (h (D.generatorMonomial k) / D.generatorMonomial k)) (k : Fin D.l) : IsUnitIn X.ξ (hPlus D h k / D.monomial (D.dominatingGenerator k)) := by
  have e : hPlus D h k / D.monomial (D.dominatingGenerator k) = h (D.generatorMonomial k) / D.generatorMonomial k * ∏ k', (h (D.generatorMonomial k') / D.generatorMonomial k') ^ (-(D.coefMatrix k k')).toNat := by
    rw [hD.monomial_dominatingGenerator_eq_generatorMonomial_mul]; unfold hPlus
    rw [mul_div_mul_comm, mul_div_mul_comm, div_self (pow_ne_zero _ (uniformizerForm_ne_zero _)), mul_one, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun k' _ => (div_pow _ _ _).symm
  rw [e]
  exact IsUnitIn.mul (hu k) (isUnitIn_prod _ fun k' _ => isUnitIn_pow (hu k') _)

theorem isUnitIn_hMinus_div_monomial (hD : D.IsAdmissible X.ξ) (hu : ∀ k, IsUnitIn X.ξ (h (D.generatorMonomial k) / D.generatorMonomial k)) (k : Fin D.l) : IsUnitIn X.ξ (hMinus D h k / D.monomial (D.dominatingGenerator k)) := by
  have e : hMinus D h k / D.monomial (D.dominatingGenerator k) = ∏ k', (h (D.generatorMonomial k') / D.generatorMonomial k') ^ (D.coefMatrix k k').toNat := by
    rw [hD.monomial_dominatingGenerator_eq]; unfold hMinus
    rw [mul_div_mul_comm, div_self (pow_ne_zero _ (uniformizerForm_ne_zero _)), one_mul, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k' _ => (div_pow _ _ _).symm
  rw [e]
  exact isUnitIn_prod _ fun k' _ => isUnitIn_pow (hu k') _

theorem hPlus_dvd_pow_uniformizerForm (hd : ∀ k, ∃ n : ℕ, ∃ c ∈ R, X.L.uniformizerForm ^ n = c * h (D.generatorMonomial k)) (k : Fin D.l) : ∃ n : ℕ, ∃ c ∈ R, X.L.uniformizerForm ^ n = c * hPlus D h k :=
  dvd_pow_uniformizerForm_mul (dvd_pow_uniformizerForm_mul (hd k) (uniformizerForm_pow_dvd_pow_uniformizerForm _)) (dvd_pow_uniformizerForm_prod _ fun k' _ => dvd_pow_uniformizerForm_pow (hd k') _)

theorem hMinus_dvd_pow_uniformizerForm (hd : ∀ k, ∃ n : ℕ, ∃ c ∈ R, X.L.uniformizerForm ^ n = c * h (D.generatorMonomial k)) (k : Fin D.l) : ∃ n : ℕ, ∃ c ∈ R, X.L.uniformizerForm ^ n = c * hMinus D h k :=
  dvd_pow_uniformizerForm_mul (uniformizerForm_pow_dvd_pow_uniformizerForm _) (dvd_pow_uniformizerForm_prod _ fun k' _ => dvd_pow_uniformizerForm_pow (hd k') _)

theorem pow_mul_mem_of_le_of_mem {𝔗 : Submodule R X.L.FormField} {a f : X.L.FormField} (ha : a ∈ R) {c c' : ℕ} (hc : c ≤ c') (h : a ^ c * f ∈ 𝔗) : a ^ c' * f ∈ 𝔗 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  have e : a ^ (c + m) * f = (⟨a ^ m, pow_mem ha m⟩ : R) • (a ^ c * f) := by
    rw [Subalgebra.smul_def, smul_eq_mul, pow_add]; ring
  rw [e]
  exact Submodule.smul_mem _ _ h

end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
