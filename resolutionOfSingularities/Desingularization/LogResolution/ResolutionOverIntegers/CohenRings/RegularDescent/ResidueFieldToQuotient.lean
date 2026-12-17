import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.IntegralResidueField
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing Polynomial

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {A : Type*} [CommRing A] [Algebra Λ A] [Algebra.FiniteType Λ A]

noncomputable def residueFieldToQuotient (I : Ideal A) (hI : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A c ∈ I) :
    ResidueField Λ →+* A ⧸ I :=
  Ideal.Quotient.lift (maximalIdeal Λ) ((Ideal.Quotient.mk I).comp (algebraMap Λ A)) (fun c hc => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hI c hc)

theorem residueFieldToQuotient_comp_residue (I : Ideal A) (hI : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A c ∈ I) :
    (residueFieldToQuotient I hI).comp (residue Λ) = (Ideal.Quotient.mk I).comp (algebraMap Λ A) := by
  ext c; rfl

theorem residueFieldToQuotient_finiteType (I : Ideal A) (hI : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A c ∈ I) :
    (residueFieldToQuotient I hI).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := residue Λ)
  rw [residueFieldToQuotient_comp_residue]
  exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (RingHom.finiteType_algebraMap.2 inferInstance)

theorem exists_isMaximal_le_not_mem (q : Ideal A) [hq : q.IsPrime] (hmq : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A c ∈ q) (F0 : A)
    (hF0 : F0 ∉ q) : ∃ m : Ideal A, m.IsMaximal ∧ q ≤ m ∧ F0 ∉ m := by
  haveI : IsJacobsonRing (A ⧸ q) := (residueFieldToQuotient_finiteType q hmq).isJacobsonRing
  have hrad : (⊥ : Ideal (A ⧸ q)).IsRadical := by
    haveI : IsDomain (A ⧸ q) := Ideal.Quotient.isDomain q
    exact Ideal.isPrime_bot.isRadical
  have hj := IsJacobsonRing.out ‹_› hrad
  have hF : Ideal.Quotient.mk q F0 ∉ (⊥ : Ideal (A ⧸ q)).jacobson := by
    rw [hj, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]; exact hF0
  rw [Ideal.jacobson, Ideal.mem_sInf] at hF
  push_neg at hF
  obtain ⟨M, ⟨-, hM⟩, hFinsetMem⟩ := hF
  refine ⟨M.comap (Ideal.Quotient.mk q), Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective,
    fun a ha => ?_, hFinsetMem⟩
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact M.zero_mem

theorem exists_monic_aeval_mem_of_isMaximal (m : Ideal A) [hm : m.IsMaximal] (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A c ∈ m) (a : A) :
    ∃ P : Λ[X], P.Monic ∧ aeval a P ∈ m := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hfin : (residueFieldToQuotient m hmΛ).Finite :=
    (RingHom.finite_iff_finiteType_of_isJacobsonRing (f := residueFieldToQuotient m hmΛ)).2 (residueFieldToQuotient_finiteType m hmΛ)
  have hint : ((residueFieldToQuotient m hmΛ).comp (residue Λ)).IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ residue_surjective) hfin.to_isIntegral
  rw [residueFieldToQuotient_comp_residue] at hint
  obtain ⟨P, hP, hPe⟩ := hint (Ideal.Quotient.mk m a)
  refine ⟨P, hP, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hPe, aeval_def, hom_eval₂]
end

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem aeval_eq_pow_add_sum_of_monic {R : Type*} [CommRing R] [Algebra Λ R] (P : Λ[X]) (hP : P.Monic) (a : R) :
    aeval a P = a ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, algebraMap Λ R (P.coeff i) * a ^ i := by
  conv_lhs => rw [hP.as_sum]
  simp [map_sum, aeval_C]

theorem isIntegralResidueField_localizationAt (hb : ChartAxioms Λ) {A1 : Subalgebra Λ K} (hA1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A1) (m : Ideal A1) [hm : m.IsMaximal]
    (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A1 c ∈ m) : IsIntegralResidueField (localizationAt A1 m) := by
  classical
  obtain ⟨-, -, -, hft⟩ := hb.chart hA1
  set x := localizationAt A1 m with hxdef
  have hxA : x ∈ spec A1 := ⟨m, hm.isPrime, rfl⟩
  obtain ⟨hxl, hlo⟩ := hb.spec_iff.1 hxA
  have hA1x : A1 ≤ x := hlo.1
  have hmem : ∀ c : A1, c ∈ m → (c : K) ∈ nonUnitsIn x := fun c hc =>
    ⟨hA1x c.2, fun hu => ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hm.isPrime c).1 hu) hc⟩
  intro a ha
  obtain ⟨b, hbA, s, hsA, hsu, rfl⟩ := hlo.2 a ha
  have hsm : (⟨s, hsA⟩ : A1) ∉ m := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hm.isPrime ⟨s, hsA⟩).1 hsu
  letI : Field (A1 ⧸ m) := Ideal.Quotient.field m
  have hs0 : Ideal.Quotient.mk m ⟨s, hsA⟩ ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk m ⟨b, hbA⟩ * (Ideal.Quotient.mk m ⟨s, hsA⟩)⁻¹)
  have hcs : c * ⟨s, hsA⟩ - ⟨b, hbA⟩ ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc, mul_assoc, inv_mul_cancel₀ hs0, mul_one, sub_self]
  obtain ⟨P, hP, hPm⟩ := exists_monic_aeval_mem_of_isMaximal m hmΛ c
  refine ⟨P.natDegree, fun i => P.coeff i, ?_⟩
  have hax : b / s ∈ x := ha
  have hcx : (c : K) ∈ x := hA1x c.2
  set a' : x := ⟨b / s, hax⟩
  set c' : x := ⟨(c : K), hcx⟩
  have hdvd := Polynomial.sub_dvd_eval_sub a' c' (P.map (algebraMap Λ x))
  obtain ⟨Q, hQ⟩ := hdvd
  have hev : ∀ z : x, (((P.map (algebraMap Λ x)).eval z : x) : K) =
      (z : K) ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, algebraMap Λ K (P.coeff i) * (z : K) ^ i := by
    intro z
    rw [eval_map, ← aeval_def, aeval_eq_pow_add_sum_of_monic P hP z]
    push_cast
    rfl
  have hs0K : (s : K) ≠ 0 := hsu.2.1
  have hdiff : (a' - c' : x) = (s : K)⁻¹ * ((b : K) - (c : K) * s) := by
    show b / s - (c : K) = (s : K)⁻¹ * ((b : K) - (c : K) * s)
    field_simp
  have hac : ((a' - c' : x) : K) ∈ nonUnitsIn x := by
    rw [hdiff]
    have h1 : ((⟨b, hbA⟩ : A1) - c * ⟨s, hsA⟩ : A1) ∈ m := by
      rw [← neg_sub]; exact m.neg_mem hcs
    have h2 := hmem _ h1
    push_cast at h2
    exact mul_mem_nonUnitsIn hb hxl hsu.2.2 h2
  have hcP : (((P.map (algebraMap Λ x)).eval c' : x) : K) ∈ nonUnitsIn x := by
    rw [hev c']
    have := hmem _ hPm
    rw [aeval_eq_pow_add_sum_of_monic P hP c] at this
    push_cast at this
    exact this
  have hfin : (((P.map (algebraMap Λ x)).eval a' : x) : K) ∈ nonUnitsIn x := by
    have e : (P.map (algebraMap Λ x)).eval a' = (P.map (algebraMap Λ x)).eval c' + (a' - c') * Q := by
      rw [← hQ]; ring
    rw [e]
    push_cast
    have h3 := mul_mem_nonUnitsIn hb hxl Q.2 hac
    have h4 := sub_mem_nonUnitsIn hb hxl hcP (show -(((a' - c' : x) : K) * (Q : K)) ∈ nonUnitsIn x by
      rw [mul_comm]; have := mul_mem_nonUnitsIn hb hxl (x.neg_mem Q.2) hac; rwa [neg_mul] at this)
    rwa [sub_neg_eq_add] at h4
  rw [hev a'] at hfin
  exact hfin
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
