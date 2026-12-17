import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
import Desingularization.FunctorialResolution.LaurentIntegralClosure.LaurentTensorHomomorphisms
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.IntegralElementsInRange
universe u

section

open TensorProduct Polynomial

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_fractionTensorHom_of_isIntegral {A A' : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing A']
    [IsDomain A'] (f : A →+* A') (hf : f.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap A' _ (f x))
    {A'' : Type u} [CommRing A''] [Algebra A A''] (j : A'' →+* FractionRing A')
    (hj : ∀ x : A, φ (algebraMap A (FractionRing A) x) = j (algebraMap A A'' x))
    (hloc : ∀ y : A'', ∃ m ∈ (algebraMap A' (FractionRing A')).range, m ≠ 0 ∧ m⁻¹ ∈ j.range ∧
      m * j y ∈ (algebraMap A' (FractionRing A')).range)
    (hA' : ∀ c : A', algebraMap A' (FractionRing A') c ∈ j.range)
    (hji : Function.Injective j) {c : FractionRing A'} (hc : (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).IsIntegralElem c) : c ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).range := by
  classical
  set P := (algebraMap A' (FractionRing A')).range
  set Q := (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).range
  have hjQ : ∀ y, j y ∈ Q := fun y => ⟨1 ⊗ₜ y, by rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul, map_one, one_mul]⟩
  have hinvS : ∀ s : nonZeroDivisors A, (algebraMap A' (FractionRing A') (f s))⁻¹ ∈ Q := by
    intro s
    refine ⟨IsLocalization.mk' (FractionRing A) (1 : A) s ⊗ₜ 1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul, map_one, mul_one]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hφ, ← map_mul, IsLocalization.mk'_spec, map_one, map_one]
  have hM : ∀ q ∈ Q, ∃ m ∈ P, m ≠ 0 ∧ m⁻¹ ∈ Q ∧ m * q ∈ P := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨s, y, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_eq_mk'_tmul (K := FractionRing A) w
    obtain ⟨my, hmyP, hmy0, hmyinv, hmyy⟩ := hloc y
    have hfs : algebraMap A' (FractionRing A') (f s) ≠ 0 := by
      rw [← hφ]
      exact (map_ne_zero φ).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2)
    refine ⟨algebraMap A' (FractionRing A') (f s) * my, mul_mem ⟨_, rfl⟩ hmyP, mul_ne_zero hfs hmy0, ?_, ?_⟩
    · rw [mul_inv]
      exact mul_mem (hinvS s) (by obtain ⟨z, hz⟩ := hmyinv; exact hz ▸ hjQ z)
    · rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul]
      have h1 : algebraMap A' (FractionRing A') (f s) * φ (IsLocalization.mk' (FractionRing A) (1 : A) s) = 1 := by
        rw [← hφ, ← map_mul, mul_comm, IsLocalization.mk'_spec, map_one, map_one]
      have h2 : algebraMap A' (FractionRing A') (f s) * my * (φ (IsLocalization.mk' (FractionRing A) (1 : A) s) * j y)
          = my * j y := by
        calc algebraMap A' (FractionRing A') (f s) * my * (φ (IsLocalization.mk' (FractionRing A) (1 : A) s) * j y)
            = (algebraMap A' (FractionRing A') (f s) * φ (IsLocalization.mk' (FractionRing A) (1 : A) s)) *
              (my * j y) := by ring
          _ = my * j y := by rw [h1, one_mul]
      rw [h2]
      exact hmyy
  obtain ⟨Pol, hPm, hP⟩ := hc
  choose mf hmf using fun i => hM (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj (Pol.coeff i)) ⟨_, rfl⟩
  set m := ∏ i ∈ Pol.support, mf i
  have hmP : m ∈ P := prod_mem fun i _ => (hmf i).1
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hmf i).2.1
  have hminv : m⁻¹ ∈ Q := by
    rw [← Finset.prod_inv_distrib]
    exact prod_mem fun i _ => (hmf i).2.2.1
  have hmc : ∀ i, m * _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj (Pol.coeff i) ∈ P := by
    intro i
    by_cases hi : i ∈ Pol.support
    · have hme : m = mf i * ∏ i' ∈ Pol.support.erase i, mf i' := (Finset.mul_prod_erase _ _ hi).symm
      rw [hme, mul_comm (mf i), mul_assoc]
      exact mul_mem (prod_mem fun i' _ => (hmf i').1) (hmf i).2.2.2
    · rw [notMem_support_iff.mp hi, map_zero, mul_zero]; exact zero_mem _
  set Pk := Pol.map (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj)
  have hPkm : Pk.Monic := hPm.map _
  have hPkdeg : Pk.natDegree = Pol.natDegree := natDegree_map_eq_of_injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_injective φ j hj
    hji) _
  have hS : (Pk.scaleRoots m).Monic := (monic_scaleRoots_iff _).mpr hPkm
  have hSe : eval (m * c) (Pk.scaleRoots m) = 0 := by
    rw [scaleRoots_eval_mul, eval_map, hP, mul_zero]
  have hSl : Pk.scaleRoots m ∈ Polynomial.lifts (algebraMap A' (FractionRing A')) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rw [coeff_scaleRoots, coeff_map]
    refine RingHom.mem_range.mp ?_
    by_cases hi : i < Pk.natDegree
    · obtain ⟨k, hk⟩ : ∃ k, Pk.natDegree - i = k + 1 := ⟨Pk.natDegree - i - 1, by omega⟩
      rw [hk, pow_succ, ← mul_assoc, mul_comm _ (m ^ k), mul_assoc, mul_comm _ m]
      exact mul_mem (pow_mem hmP k) (hmc i)
    · by_cases heq : i = Pk.natDegree
      · rw [heq, Nat.sub_self, pow_zero, mul_one, ← coeff_map, ← leadingCoeff, hPkm.leadingCoeff]
        exact one_mem _
      · have hlt : Pk.natDegree < i := by omega
        rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (p := Pk) hlt, zero_mul]; exact zero_mem _
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hSl hS
  have hint : IsIntegral A' (m * c) := ⟨q, hqm, by rw [← eval_map, hq, hSe]⟩
  let _ : Algebra A A' := f.toAlgebra
  have : Algebra.Smooth A A' := hf
  let φA : FractionRing A →ₐ[A] FractionRing A' :=
    { toRingHom := φ, commutes' := fun x => (hφ x).trans (IsScalarTower.algebraMap_apply A A' (FractionRing A') x).symm }
  obtain ⟨δ, hδ, e, he⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_nonZeroDivisor_mul_mem_of_isIntegral _root_.Desingularization.FunctorialResolution.NormalizationBaseChange.normalization_smooth_base_change φA hint
  have hfδ : algebraMap A' (FractionRing A') (f δ) ≠ 0 := by
    rw [← hφ]
    exact (map_ne_zero φ).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hδ)
  have hc' : c = algebraMap A' (FractionRing A') e * (algebraMap A' (FractionRing A') (f δ))⁻¹ * m⁻¹ := by
    have he' : algebraMap A' (FractionRing A') (f δ) * (m * c) = algebraMap A' (FractionRing A') e := he
    rw [← he']
    field_simp
  rw [hc']
  refine mul_mem (mul_mem ?_ (hinvS ⟨δ, hδ⟩)) hminv
  obtain ⟨z, hz⟩ := hA' e
  exact hz ▸ hjQ z

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.IntegralElementsInRange
