import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FrobeniusIdealRefinement

theorem factorPow_evalAlgHom {A : Type*} [CommRing A] (I : Ideal A) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    AdicCompletion.Ideal.mk_eq_mk (I := I) hle c]

section
variable {R : Type u} {T : Type w} [CommRing R] [CommRing T] (πI : Ideal R) (J : Ideal T) (ι : R →+* T)
  (hmap : πI.map ι = J) (hsurj : ∀ (n : ℕ) (z : T), ∃ r : R, z - ι r ∈ J ^ n)
  (hinj : ∀ (n : ℕ) (r : R), ι r ∈ J ^ n → r ∈ πI ^ n)

include hmap in
theorem pow_le_comap_pow (n : ℕ) : πI ^ n ≤ (J ^ n).comap ι := by
  rw [← hmap, ← Ideal.map_pow]; exact Ideal.le_comap_map

include hmap hsurj hinj in
theorem bijective_quotientMap_pow (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (J ^ n) ι (pow_le_comap_pow πI J ι hmap n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hinj n r ha)
  · intro b
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨r, hr⟩ := hsurj n z
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    rw [← neg_mem_iff, neg_sub]; exact hr

noncomputable def quotientPowEquiv (n : ℕ) : R ⧸ πI ^ n ≃+* T ⧸ J ^ n :=
  RingEquiv.ofBijective _ (bijective_quotientMap_pow πI J ι hmap hsurj hinj n)

noncomputable def toQuotientPow (n : ℕ) : T →+* R ⧸ πI ^ n :=
  (quotientPowEquiv πI J ι hmap hsurj hinj n).symm.toRingHom.comp (Ideal.Quotient.mk (J ^ n))

theorem toQuotientPow_eq_of_sub_mem {n : ℕ} (z : T) (r : R) (hr : z - ι r ∈ J ^ n) :
    toQuotientPow πI J ι hmap hsurj hinj n z = Ideal.Quotient.mk (πI ^ n) r := by
  rw [toQuotientPow, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_eq]
  show Ideal.Quotient.mk (J ^ n) z = Ideal.quotientMap (J ^ n) ι (pow_le_comap_pow πI J ι hmap n) (Ideal.Quotient.mk (πI ^ n) r)
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]; exact hr

theorem factorPow_comp_toQuotientPow {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow πI hle).comp (toQuotientPow πI J ι hmap hsurj hinj n) = toQuotientPow πI J ι hmap hsurj hinj m := by
  ext z
  obtain ⟨r, hr⟩ := hsurj n z
  rw [RingHom.comp_apply, toQuotientPow_eq_of_sub_mem πI J ι hmap hsurj hinj z r hr,
    toQuotientPow_eq_of_sub_mem πI J ι hmap hsurj hinj z r (Ideal.pow_le_pow_right hle hr)]
  rfl

noncomputable def toAdicCompletion : T →+* AdicCompletion πI R :=
  AdicCompletion.liftRingHom πI (toQuotientPow πI J ι hmap hsurj hinj) (fun hle => factorPow_comp_toQuotientPow πI J ι hmap hsurj hinj hle)

theorem evalAlgHom_toAdicCompletion (n : ℕ) (z : T) :
    AdicCompletion.evalₐ πI n (toAdicCompletion πI J ι hmap hsurj hinj z) = toQuotientPow πI J ι hmap hsurj hinj n z :=
  AdicCompletion.evalₐ_liftRingHom _ _ _ n z

include hmap hsurj hinj in
theorem bijective_toAdicCompletion (hT : IsAdicComplete J T) : Function.Bijective (toAdicCompletion πI J ι hmap hsurj hinj) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    refine hT.haus' z fun n => ?_
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    obtain ⟨r, hr⟩ := hsurj n z
    have h1 := congrArg (AdicCompletion.evalₐ πI n) hz
    rw [evalAlgHom_toAdicCompletion, map_zero, toQuotientPow_eq_of_sub_mem πI J ι hmap hsurj hinj z r hr, Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 : ι r ∈ J ^ n := by rw [← hmap, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem ι h1
    simpa using Ideal.add_mem _ hr h2
  · intro a
    choose r hr using fun n => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ πI n a)
    have hcau : ∀ {m n : ℕ}, m ≤ n → ι (r m) ≡ ι (r n) [SMOD (J ^ m • ⊤ : Submodule T T)] := by
      intro m n hmn
      rw [smodEq_pow_smul_top_iff_sub_mem, ← map_sub]
      have : r m - r n ∈ πI ^ m := by
        rw [← Ideal.Quotient.eq, hr m, ← factorPow_evalAlgHom πI hmn a, ← hr n]; rfl
      rw [← hmap, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem ι this
    obtain ⟨z, hz⟩ := hT.prec' (fun n => ι (r n)) hcau
    refine ⟨z, AdicCompletion.ext_evalₐ fun n => ?_⟩
    have hzn : z - ι (r n) ∈ J ^ n := by
      have := (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hz n); rw [← neg_mem_iff, neg_sub]; exact this
    rw [evalAlgHom_toAdicCompletion, toQuotientPow_eq_of_sub_mem πI J ι hmap hsurj hinj z (r n) hzn, hr n]

theorem toAdicCompletion_apply_map (r : R) : toAdicCompletion πI J ι hmap hsurj hinj (ι r) = algebraMap R (AdicCompletion πI R) r := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalAlgHom_toAdicCompletion, toQuotientPow_eq_of_sub_mem πI J ι hmap hsurj hinj (ι r) r (by simp), AlgHom.commutes]
  rfl

include hmap hsurj hinj in
theorem exists_ringEquiv_adicCompletion_of_isAdicComplete (hT : IsAdicComplete J T) :
    ∃ e : T ≃+* AdicCompletion πI R, ∀ r, e (ι r) = algebraMap R (AdicCompletion πI R) r :=
  ⟨RingEquiv.ofBijective _ (bijective_toAdicCompletion πI J ι hmap hsurj hinj hT), fun r => toAdicCompletion_apply_map πI J ι hmap hsurj hinj r⟩

end

section
variable {p n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S)

theorem mem_span_monomial_pow_iff (m : ℕ) (z : S ⧸ Ideal.span {C.definingEquation p}) :
    z ∈ (Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial}) ^ m ↔
      ∃ y : S, z = Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (C.monomial ^ m * y) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨y, by rw [map_mul, map_pow]; ring⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Ideal.Quotient.mk _ y, by rw [map_mul, map_pow]; ring⟩

theorem isAdicComplete_quotient_definingEquation :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial}) (S ⧸ Ideal.span {C.definingEquation p}) := by
  haveI := C.noeth
  have h1 := isAdicComplete_map_quotient _ C.complete (Ideal.span {C.definingEquation p})
  have e : (Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i}).map
      (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) = Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial} := by
    rw [Ideal.map_span, Set.image_pair]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · have hpg : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (p : S) =
            Ideal.Quotient.mk _ C.monomial * Ideal.Quotient.mk _ C.g := by
          rw [← map_mul, Ideal.Quotient.eq]
          exact Ideal.mem_span_singleton_self _
        rw [hpg]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_span_singleton_self _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [← e]; exact h1

theorem exists_ringEquiv_adicCompletion_of_chartOfAffine {R : Type u} [CommRing R] {πI : Ideal R} (E : ChartOfAffine C R πI) :
    ∃ e : (S ⧸ Ideal.span {C.definingEquation p}) ≃+* AdicCompletion πI R,
      ∀ r, e (E.ι r) = algebraMap R (AdicCompletion πI R) r := by
  refine exists_ringEquiv_adicCompletion_of_isAdicComplete πI _ E.ι E.hπ ?_ ?_ (isAdicComplete_quotient_definingEquation C)
  · intro m z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, y, hy⟩ := (E.modπ m).1 s
    exact ⟨r, (mem_span_monomial_pow_iff C m _).2 ⟨y, hy⟩⟩
  · intro m r hr
    obtain ⟨y, hy⟩ := (mem_span_monomial_pow_iff C m _).1 hr
    exact (E.modπ m).2 r ⟨y, hy⟩

end

end FrobeniusIdealRefinement
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
