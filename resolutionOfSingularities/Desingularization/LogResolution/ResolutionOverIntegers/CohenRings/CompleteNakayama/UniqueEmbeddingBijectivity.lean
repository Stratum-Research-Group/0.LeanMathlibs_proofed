import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ValuationSubringFractionField

open IsLocalRing Polynomial

variable {A A' K' L' : Type u} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] [Algebra A A']
  [Algebra.IsIntegral A A'] [FaithfulSMul A A']
  [Field K'] [Algebra A K'] [IsFractionRing A K'] [Field L'] [Algebra A' L'] [IsFractionRing A' L']
  [Algebra K' L'] [Algebra A L'] [IsScalarTower A K' L'] [IsScalarTower A A' L']

include A K' in
theorem isLocalization_fractionField :
    IsLocalization (Algebra.algebraMapSubmonoid A' (nonZeroDivisors A)) L' := by
  have hinj : ∀ c : A, c ≠ 0 → algebraMap A L' c ≠ 0 := by
    intro c hc h
    rw [IsScalarTower.algebraMap_apply A K' L', map_eq_zero_iff _ (algebraMap K' L').injective,
      IsFractionRing.to_map_eq_zero_iff] at h
    exact hc h
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, c, hc, rfl⟩
    refine IsUnit.mk0 _ ?_
    simp only
    rw [← IsScalarTower.algebraMap_apply A A' L']
    exact hinj c (nonZeroDivisors.ne_zero hc)
  · obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A') z
    have hs : (s : A') ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hne := Ideal.comap_ne_bot_of_integral_mem (R := A) hs (Ideal.mem_span_singleton_self (s : A'))
      (Algebra.IsIntegral.isIntegral (s : A'))
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hc
    obtain ⟨b, hb⟩ := hc
    refine ⟨⟨a * b, ⟨algebraMap A A' c, c, mem_nonZeroDivisors_of_ne_zero hc0, rfl⟩⟩, ?_⟩
    simp only at hz ⊢
    rw [hb, map_mul, map_mul, ← mul_assoc, hz]
  · simpa using (IsFractionRing.injective A' L' h)

include A in
theorem finite_fractionField [Module.Finite A A'] : Module.Finite K' L' := by
  haveI := isLocalization_fractionField (A := A) (A' := A') (K' := K') (L' := L')
  exact Module.Finite.of_isLocalization A A' (nonZeroDivisors A)

section

variable {C : Type u} [Field C] [Algebra K' C] (VC : ValuationSubring C)

omit [IsDomain A] [IsDomain A'] [FaithfulSMul A A'] [IsFractionRing A K'] [IsFractionRing A' L'] in
theorem mem_valuationSubring (hA : ∀ x : A, algebraMap K' C (algebraMap A K' x) ∈ VC) (σ : L' →ₐ[K'] C) (b : A') :
    σ (algebraMap A' L' b) ∈ VC := by
  obtain ⟨f, hmon, hf⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  let ψ : A →+* C := (algebraMap K' C).comp (algebraMap A K')
  let φ : A →+* VC := ψ.codRestrict VC hA
  have hcomp : ((σ : L' →+* C).comp (algebraMap A' L')).comp (algebraMap A A') = ψ := by
    ext a
    simp [ψ, ← IsScalarTower.algebraMap_apply A A' L', IsScalarTower.algebraMap_apply A K' L']
  have h0 : eval₂ ψ (σ (algebraMap A' L' b)) f = 0 := by
    have := Polynomial.hom_eval₂ f (algebraMap A A') ((σ : L' →+* C).comp (algebraMap A' L')) b
    rw [hf, map_zero, hcomp] at this
    exact this.symm
  have hint : IsIntegral VC (σ (algebraMap A' L' b)) := by
    refine ⟨f.map φ, hmon.map φ, ?_⟩
    rw [eval₂_map]
    have : (algebraMap VC C).comp φ = ψ := RingHom.ext fun a => rfl
    rw [this]
    exact h0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

omit [IsDomain A] [IsDomain A'] [FaithfulSMul A A'] [IsFractionRing A K'] [IsFractionRing A' L'] in
theorem valuation_lt_one_of_mem_maximalIdeal [IsLocalRing A] [IsLocalRing A'] (hA : ∀ x : A, algebraMap K' C (algebraMap A K' x) ∈ VC)
    (hm : ∀ x ∈ maximalIdeal A, VC.valuation (algebraMap K' C (algebraMap A K' x)) < 1) (σ : L' →ₐ[K'] C)
    (b : A') (hb : b ∈ maximalIdeal A') : VC.valuation (σ (algebraMap A' L' b)) < 1 := by
  let ρ : A' →+* VC := ((σ : L' →+* C).comp (algebraMap A' L')).codRestrict VC (mem_valuationSubring VC hA σ)
  let P : Ideal A' := (maximalIdeal VC).comap ρ
  have hPc : P.comap (algebraMap A A') = maximalIdeal A := by
    have hle : maximalIdeal A ≤ P.comap (algebraMap A A') := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, VC.valuation_lt_one_iff]
      have : ((ρ (algebraMap A A' a)) : C) = σ (algebraMap A' L' (algebraMap A A' a)) := rfl
      rw [this, ← IsScalarTower.algebraMap_apply A A' L', IsScalarTower.algebraMap_apply A K' L',
        AlgHom.commutes]
      exact hm a ha
    exact ((maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  have hPmax : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) P (by
      change (P.comap (algebraMap A A')).IsMaximal
      rw [hPc]
      infer_instance)
  have hP : P = maximalIdeal A' := IsLocalRing.eq_maximalIdeal hPmax
  have hbP : b ∈ P := hP ▸ hb
  rw [Ideal.mem_comap, VC.valuation_lt_one_iff] at hbP
  exact hbP

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ValuationSubringFractionField

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ValuationSubringFractionField

theorem bijective_of_finite_separable_uniqueEmbedding : BijectiveOfFiniteSeparableUniqueEmbedding.{u} := by
  intro A A' K' L' C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VC hA hm huniq
  haveI : Algebra.IsIntegral A A' := inferInstance
  haveI : FiniteDimensional K' L' := finite_fractionField (A := A) (A' := A')
  have hsub : ∀ σ₁ σ₂ : L' →ₐ[K'] C, σ₁ = σ₂ := fun σ₁ σ₂ =>
    huniq σ₁ σ₂ (mem_valuationSubring VC hA σ₁) (fun b hb => valuation_lt_one_of_mem_maximalIdeal VC hA hm σ₁ b hb)
      (mem_valuationSubring VC hA σ₂) (fun b hb => valuation_lt_one_of_mem_maximalIdeal VC hA hm σ₂ b hb)
  have hcard : Module.finrank K' L' = 1 := by
    have h1 := AlgHom.card K' L' C
    have h2 : Fintype.card (L' →ₐ[K'] C) ≤ 1 := Fintype.card_le_one_iff.mpr hsub
    have h3 : 0 < Module.finrank K' L' := Module.finrank_pos
    omega
  have hsurj : ∀ z : L', ∃ k : K', algebraMap K' L' k = z := by
    have hbt := (Subalgebra.bot_eq_top_iff_finrank_eq_one (F := K') (E := L')).mpr hcard
    intro z
    have hz : z ∈ (⊥ : Subalgebra K' L') := hbt ▸ Algebra.mem_top
    exact Algebra.mem_bot.mp hz
  refine ⟨FaithfulSMul.algebraMap_injective A A', fun b => ?_⟩
  obtain ⟨k, hk⟩ := hsurj (algebraMap A' L' b)
  have hint : IsIntegral A k := by
    have hb : IsIntegral A (algebraMap A' L' b) :=
      (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A A' L')
    rw [← hk] at hb
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K' L') (algebraMap K' L').injective).mp hb
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, IsFractionRing.injective A' L' ?_⟩
  rw [← IsScalarTower.algebraMap_apply A A' L', IsScalarTower.algebraMap_apply A K' L', ha, hk]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
