import Foliation.Curves.GlobalStep.DivisorValuationFacts

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isDivisorial_normalisedVal_of_isPrimeDivisorPoint {W : Model k K} (hW : IsNormalVariety W) {E : Subalgebra k K} (hE : IsPrimeDivisorPoint W E)
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) : IsDivisorial k ν := by
  obtain ⟨A, hA, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hE.1
  have hAE : A ≤ E := by
    obtain ⟨p, -, hp⟩ := hEA; rw [hp]; exact le_localizationAt A p
  obtain ⟨p, hp, -, hEeq, hloc⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hAE hEA
  obtain ⟨-, -, hic, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA
  refine ⟨val_algebraMap_base_eq_zero_of_isNormalizedValuationOf hν, hν.2, A, hA.1, hic, hA.2.1, p, hp, ?_, ?_⟩
  · letI : Algebra A E := (Subalgebra.inclusion hAE).toRingHom.toAlgebra
    have := hloc
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height p E
    rw [hE.2] at h1
    exact_mod_cast h1.symm
  · rw [hν.1, localizationSet_eq_localizationAt hp, hEeq]

theorem isLocalGeneratorAt_of_mem_spec {D : Derivation k K K} {X : Model k K} (hX : IsNormalVariety X) {OX O' : Subalgebra k K}
    (hOX : OX ∈ X) (hO' : O' ∈ spec OX) {l : K} (hl : IsLocalGeneratorAt k D OX l) :
    IsLocalGeneratorAt k D O' l := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨-, hOXle, hloc'⟩ := hb.spec_iff.1 hO'
  obtain ⟨A, hA, hOXA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hX hOX
  obtain ⟨-, hAle, hlocA⟩ := hb.spec_iff.1 hOXA
  have hdiv_mem : ∀ {S T : Subalgebra k K} (l' : K), T ≤ S →
      (∀ x ∈ S, ∃ a ∈ T, ∃ b ∈ T, IsUnitIn S b ∧ x = a / b) → (∀ a ∈ T, l' * D a ∈ S) →
      ∀ x ∈ S, l' * D x ∈ S := by
    intro S T l' hTS hq h x hx
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := hq x hx
    rw [mul_derivation_div D l' a b]
    exact S.mul_mem (S.sub_mem (S.mul_mem (hTS hb') (h a ha)) (S.mul_mem (hTS ha) (h b hb')))
      (S.pow_mem hu.2.2 2)
  refine ⟨hdiv_mem l hOXle hloc' (fun a ha => hOXle (hl.1 a ha)), fun l' hl' => ?_⟩
  classical
  obtain ⟨T, hT⟩ := hA.1
  have hTA : ∀ y ∈ T, y ∈ A := fun y hy => hT ▸ Algebra.subset_adjoin hy
  have hTO : ∀ y ∈ T, ∃ q : K × K, q.1 ∈ OX ∧ q.2 ∈ OX ∧ IsUnitIn O' q.2 ∧ l' * D y = q.1 / q.2 := by
    intro y hy
    obtain ⟨a, ha, b, hb', hu, he⟩ := hloc' _ (hl' y (hOXle (hAle (hTA y hy))))
    exact ⟨(a, b), ha, hb', hu, he⟩
  choose! q hq1 hq2 hqu hqe using hTO
  set s := ∏ y ∈ T, (q y).2 with hs
  have hsOX : s ∈ OX := Subalgebra.prod_mem _ (fun y hy => hq2 y hy)
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.2 (fun y hy => (hqu y hy).2.1)
  have hsinv : s⁻¹ ∈ O' := by
    rw [hs, ← Finset.prod_inv_distrib]; exact Subalgebra.prod_mem _ (fun y hy => (hqu y hy).2.2)
  have hsT : ∀ y ∈ T, s * l' * D y ∈ OX := by
    intro y hy
    have hne := (hqu y hy).2.1
    rw [mul_assoc, hqe y hy, hs, ← Finset.mul_prod_erase T _ hy]
    have e : (q y).2 * (∏ z ∈ T.erase y, (q z).2) * ((q y).1 / (q y).2) =
        (∏ z ∈ T.erase y, (q z).2) * (q y).1 := by field_simp
    rw [e]
    exact OX.mul_mem (Subalgebra.prod_mem _ (fun z hz => hq2 z (Finset.mem_of_mem_erase hz))) (hq1 y hy)
  have hsA : ∀ y ∈ A, s * l' * D y ∈ OX := by
    intro y hy
    rw [← hT] at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hsT x hx
    | algebraMap r => rw [Derivation.map_algebraMap, mul_zero]; exact OX.zero_mem
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact OX.add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have hxO : x ∈ OX := hAle (hT ▸ hx')
      have hyO : y ∈ OX := hAle (hT ▸ hy')
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have e : s * l' * (x * D y + y * D x) = x * (s * l' * D y) + y * (s * l' * D x) := by ring
      rw [e]
      exact OX.add_mem (OX.mul_mem hxO hy) (OX.mul_mem hyO hx)
  have hsOXall := hdiv_mem (s * l') hAle hlocA hsA
  obtain ⟨c, hc, hceq⟩ := hl.2 (s * l') hsOXall
  refine ⟨c * s⁻¹, O'.mul_mem (hOXle hc) hsinv, ?_⟩
  calc l' = s⁻¹ * (s * l') := by field_simp
    _ = c * s⁻¹ * l := by rw [hceq]; ring

end
end Foliation.Curves.GlobalStep
