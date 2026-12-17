import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationCharacterization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open IntermediateField MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)

theorem eval_val {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω} (hx : _) (hW : _)
    (P : MvPolynomial (Fin r) ((MvPolynomial (Fin s) C :
      (fun _ _ => Type u)
        (AbhyankarInequality.isValueIndependent_injective hx (one_ne_zero : (1 : C) ≠ 0) (one_ne_zero : (1 : C) ≠ 0)
          (rfl : restrictChart w C (1 : C) * ∏ i, w (x i) ^ (0 : Fin r →₀ ℕ) i =
            restrictChart w C (1 : C) * ∏ i, w (x i) ^ (0 : Fin r →₀ ℕ) i))
        (AbhyankarInequality.isResidueAlgIndependent_valuation (fun _ => rfl : ∀ a : C, w (algebraMap C Ω a) = restrictChart w C a) hW
          (one_ne_zero : (1 : MvPolynomial (Fin s) C) ≠ 0) :
          ∃ γ : C, γ ≠ 0 ∧ w (aeval W (1 : MvPolynomial (Fin s) C)) = restrictChart w C γ))))
    (hP : P ≠ 0) :
    ∃ (γ : C) (d : Fin r →₀ ℕ), γ ≠ 0 ∧
      w (eval₂ (aeval W).toRingHom x P) = w (γ : Ω) * ∏ i, w (x i) ^ d i := by
  classical
  have hv : ∀ a : C, w (algebraMap C Ω a) = restrictChart w C a := fun _ => rfl
  let T : (Fin r →₀ ℕ) → Ω := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hg : ∀ d ∈ P.support, ∃ γ : C, γ ≠ 0 ∧ w (T d) = restrictChart w C γ * ∏ i, w (x i) ^ d i :=
    fun d hd => by
      obtain ⟨γ, hγ, e⟩ := AbhyankarInequality.isResidueAlgIndependent_valuation hv hW (mem_support_iff.1 hd)
      exact ⟨γ, hγ, by simp only [T, map_mul, map_prod, map_pow, e]⟩
  choose! γ hγ hT using hg
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w (T d)) (support_nonempty.2 hP)
  have hsum : w (∑ d ∈ P.support, T d) = w (T d) := by
    refine w.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    refine lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 ?_
    rw [hT _ hd'.1, hT _ hd] at e
    exact AbhyankarInequality.isValueIndependent_injective hx (hγ _ hd'.1) (hγ _ hd) e
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  exact ⟨γ d, d, hγ d hd, by rw [heq, hsum, hT _ hd]; rfl⟩

def fractionField {ι : Type} (t : ι → Ω) : IntermediateField C Ω where
  carrier := {e | ∃ f g : MvPolynomial ι C, aeval t g ≠ 0 ∧ e = aeval t f / aeval t g}
  mul_mem' := by
    rintro _ _ ⟨f, g, hg, rfl⟩ ⟨f', g', hg', rfl⟩
    exact ⟨f * f', g * g', by rw [map_mul]; exact mul_ne_zero hg hg', by rw [map_mul, map_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, g, hg, rfl⟩ ⟨f', g', hg', rfl⟩
    refine ⟨f * g' + f' * g, g * g', by rw [map_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]; field_simp
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩
  inv_mem' := by
    rintro _ ⟨f, g, hg, rfl⟩
    by_cases hf : aeval t f = 0
    · exact ⟨0, 1, by simp, by simp [hf]⟩
    · exact ⟨g, f, hf, by rw [inv_div]⟩
end

theorem gaussValuation_eq (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    IsGaussValuation p w C := by
  intro _ _ r s x0 W0 hx0 hW0 e he he0
  classical
  have hle : adjoin C (Set.range x0 ∪ Set.range W0) ≤ fractionField C (Sum.elim x0 W0) := by
    rw [← Set.Sum.elim_range, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  obtain ⟨f, g, hg, rfl⟩ := hle he
  have hval : ∀ Q : MvPolynomial (Fin r ⊕ Fin s) C, aeval (Sum.elim x0 W0) Q ≠ 0 →
      ∃ (γ : C) (d : Fin r →₀ ℕ), γ ≠ 0 ∧
        w (aeval (Sum.elim x0 W0) Q) = w (γ : Ω) * ∏ i, w (x0 i) ^ d i := by
    intro Q hQ
    have hP : sumAlgEquiv C (Fin r) (Fin s) Q ≠ 0 := by
      intro h; apply hQ
      have : Q = 0 := (sumAlgEquiv C (Fin r) (Fin s)).injective (by rw [h, map_zero])
      rw [this, map_zero]
    rw [AbhyankarInequality.sum_algebraMap_eval]
    exact eval_val w C hx0 hW0 _ hP
  have hf : aeval (Sum.elim x0 W0) f ≠ 0 := by intro h; apply he0; rw [h, zero_div]
  obtain ⟨γ1, d1, hγ1, h1⟩ := hval f hf
  obtain ⟨γ2, d2, hγ2, h2⟩ := hval g hg
  refine ⟨γ1 / γ2, fun i => (d1 i : ℤ) - d2 i, div_ne_zero hγ1 hγ2, ?_⟩
  have hxne : ∀ l, w (x0 l) ≠ 0 := fun l => (Valuation.ne_zero_iff w).2 (hx0.1 l)
  have hc : ((γ1 / γ2 : C) : Ω) = (γ1 : Ω) / (γ2 : Ω) := map_div₀ C.subtype γ1 γ2
  rw [map_div₀, h1, h2, hc, map_div₀]
  simp_rw [zpow_sub₀ (hxne _), zpow_natCast]
  rw [Finset.prod_div_distrib, mul_div_mul_comm]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
