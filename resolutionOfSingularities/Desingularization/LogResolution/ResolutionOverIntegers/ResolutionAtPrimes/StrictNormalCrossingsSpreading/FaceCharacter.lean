import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ContractIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.UnitFaceContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A A' : Subalgebra k K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P' : Ideal A'} (hP' : P'.IsPrime) (hAQ : ∀ q ∈ Q, unitMonomial e q ∈ A) (hQQ' : Q ≤ Q')
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))
  (sec : (Fin dd → ℤ) →ₗ[ℤ] Submodule.span ℤ (unitFaceOfLocalization A' P' e Q'))
  (hker : ∀ g, κ g = 0 ↔ (g : Fin r → ℤ) ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'})
  (hκs : ∀ v, κ (sec v) = v)

include hA' hP' hAQ hQQ' hker hκs in
theorem unitMonomial_sub_section_mem_localizationAt (g : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q')) :
    unitMonomial e ((g : Fin r → ℤ) - (sec (κ g) : Fin r → ℤ)) ∈ localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := by
  have h0 : κ (g - sec (κ g)) = 0 := by rw [map_sub, hκs, sub_self]
  have := (hker _).1 h0
  simp only [Submodule.coe_sub] at this
  exact (isUnitIn_unitMonomial_of_mem_span_unitFace hA' hP' hAQ hQQ' this).1

noncomputable def sectionShiftedMonomial (x : Fin r → ℤ) : localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := by
  classical
  exact if h : x ∈ unitFaceOfLocalization A' P' e Q' then ⟨unitMonomial e (x - (sec (κ (toSpan h)) : Fin r → ℤ)),
    unitMonomial_sub_section_mem_localizationAt hA' hP' hAQ hQQ' κ sec hker hκs (toSpan h)⟩ else 0

noncomputable abbrev localizedFaceCharacterHom : Multiplicative Q' →* AddMonoidAlgebra (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') ⧸
    monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q) (Fin dd → ℤ) :=
  faceCharacterHom _ e κ sec (unitMonomial_sub_section_mem_localizationAt hA' hP' hAQ hQQ' κ sec hker hκs) (faceOf_unitExponents hA')

open Classical in
theorem coeff_constantMapOfChart_mul_localizedFaceCharacterHom (a : A) (q : Q') (v : Fin dd → ℤ) :
    (constantMapOfChart (dd := dd) hA' (P' := P') (Q := Q) (e := e) a * localizedFaceCharacterHom hA' hP' hAQ hQQ' κ sec hker hκs (Multiplicative.ofAdd q)).coeff v
      = if (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q' ∧ faceLatticeMap κ (q : Fin r → ℤ) = v then
          Ideal.Quotient.mk _ (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A _) a * sectionShiftedMonomial hA' hP' hAQ hQQ' κ sec hker hκs (q : Fin r → ℤ))
        else 0 := by
  classical
  show (constantMap _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) a *
    faceCharacter _ e κ sec (unitMonomial_sub_section_mem_localizationAt hA' hP' hAQ hQQ' κ sec hker hκs) (q : Fin r → ℤ)).coeff v = _
  by_cases h : (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q'
  · rw [faceCharacter_of_mem _ _ _ _ _ h, quotientSingleHom_apply, AddMonoidAlgebra.single_mul_single, zero_add,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [faceLatticeMap, sectionShiftedMonomial, h, true_and, map_mul, UnitFace.unitResidue]
    rfl
  · rw [faceCharacter_of_not_mem _ _ _ _ _ h, mul_zero, AddMonoidAlgebra.coeff_zero]
    simp [h]

include hA' hP' hAQ hQQ' in
theorem localizedFaceCharacterHom_ofAdd_eq_constantMapOfChart (q : Fin r → ℤ) (hq : q ∈ Q) :
    localizedFaceCharacterHom hA' hP' hAQ hQQ' κ sec hker hκs (Multiplicative.ofAdd ⟨q, hQQ' hq⟩) =
      constantMapOfChart (dd := dd) hA' (P' := P') (Q := Q) (e := e) ⟨unitMonomial e q, hAQ q hq⟩ := by
  show faceCharacter _ e κ sec (unitMonomial_sub_section_mem_localizationAt hA' hP' hAQ hQQ' κ sec hker hκs) q = _
  rw [quotientSingleHom_apply]
  by_cases h : q ∈ unitFaceOfLocalization A' P' e Q'
  · rw [faceCharacter_of_mem _ _ _ _ _ h]
    have hk : κ (toSpan h) = 0 := (hker _).2 (Submodule.subset_span ⟨hq, h⟩)
    congr 1
    unfold UnitFace.unitResidue
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_inclusion]
    show unitMonomial e (q - (sec (κ (toSpan h)) : Fin r → ℤ)) = unitMonomial e q
    rw [hk, map_zero, ZeroMemClass.coe_zero, sub_zero]
  · rw [faceCharacter_of_not_mem _ _ _ _ _ h]
    symm
    rw [AddMonoidAlgebra.single_eq_zero, Ideal.Quotient.eq_zero_iff_mem, mem_monomialMaxIdeal_iff]
    refine Submodule.subset_span ⟨q, hq, rfl, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A _ (hAQ q hq), fun hu => h ?_⟩
    exact (isUnitIn_unitMonomial_contractIdeal_iff hA' hP' hAQ hQQ' hq).1 hu

theorem coe_sectionShiftedMonomial_of_mem_unitFace {x : Fin r → ℤ} (h : x ∈ unitFaceOfLocalization A' P' e Q') :
    (sectionShiftedMonomial hA' hP' hAQ hQQ' κ sec hker hκs x : K) = unitMonomial e (x - (sec (faceLatticeMap κ x) : Fin r → ℤ)) := by
  rw [faceLatticeMap_of_mem κ h]; simp [sectionShiftedMonomial, h]

open Classical in
theorem monoidAlgebraLift_ne_zero_of_isUnitIn_evalMonomials (f : AddMonoidAlgebra A Q') (hfu : IsUnitIn (localizationAt A' P') (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e f)) :
    monoidAlgebraLift (constantMapOfChart (dd := dd) hA' (P' := P') (Q := Q) (e := e)) (localizedFaceCharacterHom hA' hP' hAQ hQQ' κ sec hker hκs) f ≠ 0 := by
  intro h0
  let Y : (Fin dd → ℤ) → localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := fun v => ∑ q ∈ f.coeff.support,
    if ((q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q' ∧ faceLatticeMap κ (q : Fin r → ℤ) = v) then
      Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A _) (f.coeff q) * sectionShiftedMonomial hA' hP' hAQ hQQ' κ sec hker hκs (q : Fin r → ℤ) else 0
  have hY : ∀ v, Y v ∈ monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q := by
    intro v
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := congrArg (fun z => z.coeff v) h0
    simp only [monoidAlgebraLift_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_constantMapOfChart_mul_localizedFaceCharacterHom,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [← h1, map_sum]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp
  have hmemM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e f ∈ nonunitMonomialIdeal (localizationAt A' P') e Q' := by
    unfold nonunitMonomialIdeal
    rw [evalMonomials_eq_sum, ← Finset.sum_filter_add_sum_filter_not f.coeff.support
      (fun q : Q' => (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q')]
    apply add_mem_spanIn
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Q' => faceLatticeMap κ (q : Fin r → ℤ))
        (t := (f.coeff.support.filter (fun q : Q' => (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q')).image
          (fun q : Q' => faceLatticeMap κ (q : Fin r → ℤ))) (fun q hq => Finset.mem_image_of_mem _ hq)]
      apply sum_mem_spanIn; intro v _
      have heq : (∑ q ∈ ((f.coeff.support.filter (fun q : Q' => (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q')).filter
          (fun q : Q' => faceLatticeMap κ (q : Fin r → ℤ) = v)), (f.coeff q : K) * unitMonomial e (q : Fin r → ℤ)) =
          unitMonomial e (sec v : Fin r → ℤ) * (Y v : K) := by
        rw [Finset.filter_filter, Finset.sum_filter]
        simp only [Y, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        by_cases hq : (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q' ∧ faceLatticeMap κ (q : Fin r → ℤ) = v
        · rw [if_pos hq, if_pos hq, Subalgebra.coe_mul, Subalgebra.coe_inclusion,
            coe_sectionShiftedMonomial_of_mem_unitFace hA' hP' hAQ hQQ' κ sec hker hκs hq.1, hq.2]
          have : unitMonomial e (sec v : Fin r → ℤ) * unitMonomial e ((q : Fin r → ℤ) - (sec v : Fin r → ℤ)) = unitMonomial e q := by
            rw [← unitMonomial_add]; congr 1; abel
          rw [mul_left_comm, this]
        · rw [if_neg hq, if_neg hq]; simp
      rw [heq]
      exact mul_mem_spanIn (unitMonomial_mem_localizationAt_of_mem_span hA' hP' (sec v).2) (nonunitMonomialIdeal_contractIdeal_subset hA' hP' hAQ hQQ' (hY v))
    · apply sum_mem_spanIn; intro q hq
      rw [Finset.mem_filter] at hq
      exact mul_mem_spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A' P' (le_of_eq_adjoin_union_unitMonomial hA' (f.coeff q).2))
        (Submodule.subset_span (show unitMonomial e (q : Fin r → ℤ) ∈
          {x | ∃ q ∈ Q', x = unitMonomial e q ∧ x ∈ nonUnitsIn (localizationAt A' P')} from
          ⟨q, q.2, rfl, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A' P' (unitMonomial_mem_of_eq_adjoin hA' q.2), fun hu => hq.2 ⟨q.2, hu⟩⟩))
  exact not_isUnitIn_of_mem_spanIn hP' (S := {x | ∃ q ∈ Q', x = unitMonomial e q ∧ x ∈ nonUnitsIn (localizationAt A' P')})
    (fun x hx => by obtain ⟨_, _, _, hn⟩ := hx; exact hn) hmemM hfu

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.UnitFaceContraction
