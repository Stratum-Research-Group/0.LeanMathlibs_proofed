import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.IdealsUnderQuotientMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

theorem charP_of_ringEquiv {p : ℕ} [hp : Fact p.Prime] {k k' : Type*} [CommRing k] [CommRing k'] [CharP k p]
    [Nontrivial k'] (e : k ≃+* k') : CharP k' p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast e, CharP.cast_eq_zero, map_zero])

theorem mem_jacobson_of_mem_maximalIdeal {T : Type*} [CommRing T] [IsLocalRing T] {r : T} (h : r ∈ maximalIdeal T) : r ∈ Ring.jacobson T := by
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]; exact h

section
variable {p : ℕ} [hp : Fact p.Prime] {A S : Type u} [CommRing A] [CommRing S] {n : ℕ} {C : StrictLogChart p n S} {x : A}
  (fch : ChartOfAffine C A (Ideal.span {x})) (hxι : fch.ι x = Ideal.Quotient.mk _ C.monomial)
  (q : Ideal A) [q.IsPrime] (hxq : x ∈ q)
include hxι hxq

noncomputable def quotComapEquivQuotMap [(q.map fch.ι).IsPrime] :
    S ⧸ (q.map fch.ι).comap (Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C})) ≃+*
      (S ⧸ Ideal.span {StrictLogChart.definingEquation p C}) ⧸ q.map fch.ι := by
  have hs : Function.Surjective ((Ideal.Quotient.mk (q.map fch.ι)).comp
      (Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C}))) :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker ((Ideal.Quotient.mk (q.map fch.ι)).comp
      (Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C}))) =
      (q.map fch.ι).comap (Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C})) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

theorem exists_isPBasis_residueField_krullDim_add_eq (hK : KunzRegularity.{u} p) [IsNoetherianRing A] :
    ∃ (_ : CharP q.ResidueField p) (c : ℕ) (b : Fin c → q.ResidueField), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b ∧
      ringKrullDim (Localization.AtPrime q) + (c : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
  classical
  haveI := C.noeth
  haveI hQ : (q.map fch.ι).IsPrime := isPrime_map_toQuotient fch hxι q hxq
  set IF : Ideal S := Ideal.span {StrictLogChart.definingEquation p C} with hIF
  set Q' : Ideal S := (q.map fch.ι).comap (Ideal.Quotient.mk IF) with hQ'
  haveI hQ'p : Q'.IsPrime := Ideal.comap_isPrime _ _
  have hpA : (p : A) ∈ q := (Ideal.span_singleton_le_iff_mem _).2 hxq (natCast_mem_span_singleton fch hxι)
  have hpQ' : (p : S) ∈ Q' := by
    show Ideal.Quotient.mk IF (p : S) ∈ q.map fch.ι
    rw [map_natCast, ← map_natCast fch.ι]
    exact Ideal.mem_map_of_mem _ hpA
  have hxQ' : C.monomial ∈ Q' := by
    show Ideal.Quotient.mk IF C.monomial ∈ q.map fch.ι
    rw [← hxι]; exact Ideal.mem_map_of_mem _ hxq
  have hFQ' : StrictLogChart.definingEquation p C ∈ Q' := by
    show Ideal.Quotient.mk IF (StrictLogChart.definingEquation p C) ∈ q.map fch.ι
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact zero_mem _
  let T := Localization.AtPrime Q'
  haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing Q'.primeCompl T inferInstance
  set Ip : Ideal S := Ideal.span {(p : S)} with hIp
  haveI : (Q'.map (Ideal.Quotient.mk Ip)).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).2 hpQ')
  haveI hLp : IsLocalization.AtPrime (T ⧸ Ip.map (algebraMap S T)) (Q'.map (Ideal.Quotient.mk Ip)) :=
    isLocalization_atPrime_quotient Q' (p : S) hpQ'
  haveI : IsLocalRing (T ⧸ Ip.map (algebraMap S T)) :=
    IsLocalization.AtPrime.isLocalRing _ (Q'.map (Ideal.Quotient.mk Ip))
  have hp0 : ((p : ℕ) : T ⧸ Ip.map (algebraMap S T)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ip.map (algebraMap S T))), ← map_natCast (algebraMap S T),
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  haveI : CharP (T ⧸ Ip.map (algebraMap S T)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  haveI : CharP (ResidueField (T ⧸ Ip.map (algebraMap S T))) p := (CharP.charP_iff_prime_eq_zero hp.out).2
    (by rw [← map_natCast (residue _), hp0, map_zero])
  have ht : IsPBasisOfRing p (fun i => algebraMap (S ⧸ Ip) (T ⧸ Ip.map (algebraMap S T))
      (Ideal.Quotient.mk Ip (C.coord i))) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization.isPBasisOfRing_localization (p := p) (Q'.map (Ideal.Quotient.mk Ip)).primeCompl C.fpair.2.2
  obtain ⟨hdomTp, c, b, hb, hdim⟩ := exists_residueField_isPBasis_krullDim_add_eq hK (T ⧸ Ip.map (algebraMap S T)) _ ht
  haveI := hdomTp
  let pT : T := algebraMap S T (p : S)
  have hIpT : Ip.map (algebraMap S T) = Ideal.span {pT} := by rw [hIp, Ideal.map_span, Set.image_singleton]
  have hpreg : IsSMulRegular T pT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat C.fpair.1
  have hpm : pT ∈ maximalIdeal T := (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q' _).2 hpQ'
  have hdomT : IsDomain (T ⧸ Ideal.span {pT}) := by
    rw [Ideal.Quotient.isDomain_iff_prime, ← hIpT, ← Ideal.Quotient.isDomain_iff_prime]; exact hdomTp
  have hxne : Ideal.Quotient.mk (Ideal.span {pT}) (algebraMap S T C.monomial) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hIpT, ← Ideal.Quotient.eq_zero_iff_mem] at h0
    have e : Ideal.Quotient.mk (Ip.map (algebraMap S T)) (algebraMap S T C.monomial) =
        ∏ i, (algebraMap (S ⧸ Ip) (T ⧸ Ip.map (algebraMap S T)) (Ideal.Quotient.mk Ip (C.coord i))) ^ C.α i := by
      simp only [StrictLogChart.monomial, map_prod, map_pow]; rfl
    rw [e] at h0
    exact (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ne_zero_of_isPBasisOfRing ht i)) h0
  have hxm : algebraMap S T C.monomial ∈ maximalIdeal T := (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q' _).2 hxQ'
  have hFe : algebraMap S T (StrictLogChart.definingEquation p C) = pT - algebraMap S T C.monomial * algebraMap S T C.g := by
    simp only [StrictLogChart.definingEquation, map_sub, map_mul, pT]
  have hFreg : IsSMulRegular T (algebraMap S T (StrictLogChart.definingEquation p C)) := by
    rw [hFe]; exact isSMulRegular_sub_mul pT (algebraMap S T C.monomial) (algebraMap S T C.g) hpreg hpm hdomT hxne hxm
  have hFm : algebraMap S T (StrictLogChart.definingEquation p C) ∈ maximalIdeal T :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q' _).2 hFQ'
  have d1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hpreg (mem_jacobson_of_mem_maximalIdeal hpm)
  have d2 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hFreg (mem_jacobson_of_mem_maximalIdeal hFm)
  have dTp : ringKrullDim (T ⧸ Ip.map (algebraMap S T)) = ringKrullDim (T ⧸ Ideal.span {pT}) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hIpT)
  have hIFT : IF.map (algebraMap S T) = Ideal.span {algebraMap S T (StrictLogChart.definingEquation p C)} := by
    rw [hIF, Ideal.map_span, Set.image_singleton]
  have hQQ : Q'.map (Ideal.Quotient.mk IF) = q.map fch.ι :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  haveI : (Q'.map (Ideal.Quotient.mk IF)).IsPrime := by rw [hQQ]; exact hQ
  haveI hLF : IsLocalization.AtPrime (T ⧸ IF.map (algebraMap S T)) (Q'.map (Ideal.Quotient.mk IF)) :=
    isLocalization_atPrime_quotient Q' (StrictLogChart.definingEquation p C) hFQ'
  have dTF : ringKrullDim (T ⧸ IF.map (algebraMap S T)) = (q.height : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q'.map (Ideal.Quotient.mk IF)) (T ⧸ IF.map (algebraMap S T))]
    have : (Q'.map (Ideal.Quotient.mk IF)).height = q.height := by rw [hQQ]; exact height_map_toQuotient fch hxι q hxq
    rw [this]
  have dTF' : ringKrullDim (T ⧸ IF.map (algebraMap S T)) =
      ringKrullDim (T ⧸ Ideal.span {algebraMap S T (StrictLogChart.definingEquation p C)}) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hIFT)
  have hdimeq : ringKrullDim (T ⧸ Ip.map (algebraMap S T)) = ringKrullDim (Localization.AtPrime q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), ← dTF, dTF', dTp]
    exact eq_of_add_one_eq_add_one (d1.trans d2.symm)
  let e2 : ResidueField (T ⧸ Ip.map (algebraMap S T)) ≃+* Q'.ResidueField := (residueFieldQuotientEquiv T _).symm
  let e1 : A ⧸ q ≃+* S ⧸ Q' := (quotEquivQuotMap fch hxι q hxq).trans (quotComapEquivQuotMap fch q).symm
  let eK : q.ResidueField ≃+* Q'.ResidueField := IsFractionRing.ringEquivOfRingEquiv e1
  haveI : CharP Q'.ResidueField p := charP_of_ringEquiv e2
  haveI : CharP q.ResidueField p := charP_of_ringEquiv eK.symm
  refine ⟨inferInstance, c, fun i => eK.symm (e2 (b i)), isPBasis_map_ringEquiv eK.symm (isPBasis_map_ringEquiv e2 hb), ?_⟩
  rw [← hdimeq]; exact hdim

end

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
