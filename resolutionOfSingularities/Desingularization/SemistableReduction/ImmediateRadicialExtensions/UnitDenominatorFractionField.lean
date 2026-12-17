import Desingularization.SemistableReduction.ImmediateRadicialExtensions.UnitDenominatorFractions
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}
  {s : Fin e → M}
  (hG : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

def unitDenominatorFractionField : Subfield M where
  carrier := unitDenominatorFractions K' s
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a1, h1, n1, rfl⟩ ⟨a2, h2, n2, rfl⟩
    have z1 := ne_zero_of_norm_eq_one n1
    have z2 := ne_zero_of_norm_eq_one n2
    refine ⟨a1 * h2 + a2 * h1, h1 * h2, by rw [map_mul, norm_mul, n1, n2, one_mul], ?_⟩
    simp only [map_add, map_mul]
    field_simp
  neg_mem' := by
    rintro _ ⟨a, h, n, rfl⟩
    exact ⟨-a, h, n, by rw [map_neg, neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨a1, h1, n1, rfl⟩ ⟨a2, h2, n2, rfl⟩
    refine ⟨a1 * a2, h1 * h2, by rw [map_mul, norm_mul, n1, n2, one_mul], ?_⟩
    rw [map_mul, map_mul, mul_div_mul_comm]
  inv_mem' := fun _ hx => inv_mem_unitDenominatorFractions hG hs1 hx

theorem sup_closure_le_unitDenominatorFractionField : K' ⊔ Subfield.closure (Set.range s) ≤ unitDenominatorFractionField hG hs1 := by
  refine sup_le (fun x hx => ⟨C ⟨x, hx⟩, 1, by simp, by simp; rfl⟩) ?_
  rw [Subfield.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨X i, 1, by simp, by simp⟩

theorem exists_common_unit_denominator {r : ℕ} (b : Fin r → M) (hb : ∀ i, b i ∈ unitDenominatorFractions K' s) :
    ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ∀ i, b i = aeval s (a i) / aeval s h := by
  classical
  choose A H hH hb' using hb
  refine ⟨fun i => A i * ∏ j ∈ Finset.univ.erase i, H j, ∏ j, H j, ?_, fun i => ?_⟩
  · rw [map_prod, norm_prod]
    exact Finset.prod_eq_one fun j _ => hH j
  · have hP : aeval s (∏ j ∈ Finset.univ.erase i, H j) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ => ne_zero_of_norm_eq_one (hH j)
    rw [hb' i, map_mul, ← Finset.mul_prod_erase Finset.univ H (Finset.mem_univ i), map_mul,
      mul_div_mul_right _ _ hP]

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields
