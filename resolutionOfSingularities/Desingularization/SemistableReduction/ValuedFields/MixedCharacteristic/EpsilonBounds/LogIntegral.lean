import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.LogJacobian
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def IsLogIntegral (R : Subalgebra (valuationRing k w) Ω) (D : Derivation k K Ω) (f : K) : Prop := f ≠ 0 ∧ D f / (f : Ω) ∈ R

variable {R : Subalgebra (valuationRing k w) Ω} {D : Derivation k K Ω}

theorem IsLogIntegral.one : IsLogIntegral R D 1 := ⟨one_ne_zero, by simp⟩

theorem IsLogIntegral.mul {f g : K} (hf : IsLogIntegral R D f) (hg : IsLogIntegral R D g) : IsLogIntegral R D (f * g) := by
  refine ⟨mul_ne_zero hf.1 hg.1, ?_⟩
  have hf0 : (f : Ω) ≠ 0 := fun h => hf.1 (Subtype.ext h)
  have hg0 : (g : Ω) ≠ 0 := fun h => hg.1 (Subtype.ext h)
  have e : D (f * g) / ((f * g : K) : Ω) = D f / (f : Ω) + D g / (g : Ω) := by
    rw [D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    field_simp
    ring
  rw [e]
  exact add_mem hf.2 hg.2

theorem IsLogIntegral.inv {f : K} (hf : IsLogIntegral R D f) : IsLogIntegral R D f⁻¹ := by
  refine ⟨inv_ne_zero hf.1, ?_⟩
  have hf0 : (f : Ω) ≠ 0 := fun h => hf.1 (Subtype.ext h)
  have e : D f⁻¹ / ((f⁻¹ : K) : Ω) = - (D f / (f : Ω)) := by
    rw [D.leibniz_inv]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_inv, IntermediateField.coe_neg,
      IntermediateField.coe_pow]
    field_simp
  rw [e]
  exact neg_mem hf.2

theorem IsLogIntegral.pow {f : K} (hf : IsLogIntegral R D f) (n : ℕ) : IsLogIntegral R D (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsLogIntegral.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem IsLogIntegral.zpow {f : K} (hf : IsLogIntegral R D f) (n : ℤ) : IsLogIntegral R D (f ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hf.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hf.pow _).inv

theorem IsLogIntegral.prod {α : Type*} (s : Finset α) {F : α → K} (h : ∀ a ∈ s, IsLogIntegral R D (F a)) : IsLogIntegral R D (∏ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact IsLogIntegral.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsLogIntegral.const {γ : k} (hγ : γ ≠ 0) : IsLogIntegral R D (algebraMap k K γ) :=
  ⟨by simpa using hγ, by rw [D.map_algebraMap, zero_div]; exact zero_mem _⟩

theorem logIntegral_of_monotone (hD : ValuationCharts.IsDualBasis k Ω w) (C : MonomialChart w K) {d : C.Index → Derivation k K Ω} (hd : C.IsDual d) (j : C.Index)
    {f : K} (hf : C.monomial (f : Ω)) : IsLogIntegral C.R (d j) f := by
  obtain ⟨γ, hγ, e, he, he1, a, h⟩ := hf
  have he0 : e ≠ 0 := fun h0 => by rw [h0, map_zero] at he1; exact zero_ne_one he1
  let eK : K := ⟨e, C.mem_field he⟩
  let xK : Fin C.r → K := fun i => parameterInField C (Sum.inl i)
  have hfe : f = algebraMap k K γ * eK * ∏ i, xK i ^ a i := by
    apply Subtype.ext
    rw [h]
    have hz : ∀ (x : K) (n : ℤ), ((x ^ n : K) : Ω) = (x : Ω) ^ n := fun x n => map_zpow₀ (algebraMap K Ω) x n
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, hz, IntermediateField.coe_algebraMap_apply]
    rfl
  rw [hfe]
  refine ((IsLogIntegral.const hγ).mul ⟨fun h0 => he0 (congrArg Subtype.val h0), ?_⟩).mul
    (IsLogIntegral.prod _ fun i _ => IsLogIntegral.zpow ⟨fun h0 => C.x_ne_zero i (congrArg Subtype.val h0), ?_⟩ _)
  · rw [div_eq_mul_inv]
    exact mul_mem (((hD K C).2 d hd).1 j eK he) (C.inv_mem he he1)
  · rw [hd j (Sum.inl i) (xK i) rfl]
    split_ifs
    · have : C.valuation (Sum.inl i) / ((xK i : K) : Ω) = 1 := div_self (C.x_ne_zero i)
      rw [this]
      exact one_mem _
    · rw [zero_div]
      exact zero_mem _

theorem jacobianMatrix_mem (hD : ValuationCharts.IsDualBasis k Ω w) {C C' : MonomialChart w K} (h : IsLogEtale C C') {d' : C'.Index → Derivation k K Ω}
    (hd' : C'.IsDual d') (i : C.Index) (j : C'.Index) : jacobianMatrix C C' d' i j ∈ C'.R := by
  simp only [jacobianMatrix, Matrix.of_apply]
  rcases i with i | i
  · exact (logIntegral_of_monotone hD C' hd' j (f := parameterInField C (Sum.inl i)) (h.2 i)).2
  · have h2 : C.valuation (Sum.inr i) = 1 := rfl
    rw [h2, div_one]
    exact ((hD K C').2 d' hd').1 j _ (h.1 (C.t_mem (Sum.inr i)))

theorem isIntegral_jacobian (hD : ValuationCharts.IsDualBasis k Ω w) : IsJacobianIntegral k Ω w := by
  intro K C C' J h hJ
  refine ⟨?_, isLogJacobian_ne_zero hD hJ⟩
  obtain ⟨e, d', hd', rfl⟩ := (isLogJacobian_iff C C' _).1 hJ
  exact det_mem C'.R _ fun i j => jacobianMatrix_mem hD h hd' _ _

theorem Le.relation_of_le {C C' : MonomialChart w K} (h : C.Dominates C') : IsLogEtale C C' := ⟨h.1.1, h.2⟩

theorem valuation_jacobian_le_one (hD : ValuationCharts.IsDualBasis k Ω w) {C C' : MonomialChart w K} {J : Ω} (h : IsLogEtale C C') (hJ : C.IsLogJacobian C' J) : w J ≤ 1 :=
  C'.le_one (isIntegral_jacobian hD K C C' J h hJ).1

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant
