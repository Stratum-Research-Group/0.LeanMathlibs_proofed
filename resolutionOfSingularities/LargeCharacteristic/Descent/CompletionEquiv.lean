import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.LocalInvariant.RingEquivTransport

noncomputable section

namespace LargeCharacteristic

namespace CompletionEquiv

open IsLocalRing

theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h1 := SModEq.sub_mem.1 (s.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h1
  rw [← neg_sub]
  exact neg_mem h1

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] (e : O ≃+* O')

theorem pow_le_comap (n : ℕ) :
    maximalIdeal O ^ n ≤ (maximalIdeal O' ^ n).comap (e : O →+* O') := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) n
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at *
  exact fun hu => hx ((isUnit_map_iff e x).1 hu)

def quotMap (n : ℕ) : O ⧸ maximalIdeal O ^ n →+* O' ⧸ maximalIdeal O' ^ n :=
  Ideal.quotientMap (maximalIdeal O' ^ n) (e : O →+* O') (pow_le_comap e n)

theorem quotMap_mk (n : ℕ) (a : O) :
    quotMap e n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) :=
  Ideal.quotientMap_mk

theorem completionHom_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal O') hle).comp
        ((quotMap e n).comp (AdicCompletion.evalₐ (maximalIdeal O) n).toRingHom) =
      (quotMap e m).comp (AdicCompletion.evalₐ (maximalIdeal O) m).toRingHom := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← factorPow_evalₐ _ hle x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal O) n x)
  rw [← ha, quotMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, quotMap_mk]

def completionHom : AdicCompletion (maximalIdeal O) O →+* AdicCompletion (maximalIdeal O') O' :=
  AdicCompletion.liftRingHom (maximalIdeal O')
    (fun n => (quotMap e n).comp (AdicCompletion.evalₐ (maximalIdeal O) n).toRingHom)
    (completionHom_compat e)

theorem evalₐ_completionHom (n : ℕ) (x : AdicCompletion (maximalIdeal O) O) :
    AdicCompletion.evalₐ (maximalIdeal O') n (completionHom e x) =
      quotMap e n (AdicCompletion.evalₐ (maximalIdeal O) n x) := by
  exact AdicCompletion.evalₐ_liftRingHom _ _ (completionHom_compat e) n x

theorem completionHom_symm_comp :
    (completionHom e.symm).comp (completionHom e) = RingHom.id _ := by
  refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
  rw [RingHom.comp_apply, evalₐ_completionHom, evalₐ_completionHom, RingHom.id_apply]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal O) n x)
  rw [← ha, quotMap_mk, quotMap_mk, RingEquiv.symm_apply_apply]

def completionRingEquiv :
    AdicCompletion (maximalIdeal O) O ≃+* AdicCompletion (maximalIdeal O') O' :=
  RingEquiv.ofRingHom (completionHom e) (completionHom e.symm)
    (by simpa using completionHom_symm_comp e.symm) (completionHom_symm_comp e)

theorem completionRingEquiv_algebraMap (a : O) :
    completionRingEquiv e (algebraMap O (AdicCompletion (maximalIdeal O) O) a) =
      algebraMap O' (AdicCompletion (maximalIdeal O') O') (e a) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  show AdicCompletion.evalₐ _ n (completionHom e _) = _
  rw [evalₐ_completionHom, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of, quotMap_mk, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of]

theorem comap_map_completionRingEquiv (I : Ideal (AdicCompletion (maximalIdeal O) O)) :
    (I.map (completionRingEquiv e : _ →+* _)).comap
        (algebraMap O' (AdicCompletion (maximalIdeal O') O')) =
      (I.comap (algebraMap O (AdicCompletion (maximalIdeal O) O))).map (e : O →+* O') := by
  rw [Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv]
  ext b
  simp only [Ideal.mem_comap]
  have h : (completionRingEquiv e).symm (algebraMap O' (AdicCompletion (maximalIdeal O') O') b) =
      algebraMap O (AdicCompletion (maximalIdeal O) O) (e.symm b) := by
    rw [RingEquiv.symm_apply_eq, completionRingEquiv_algebraMap, RingEquiv.apply_symm_apply]
  rw [h]

end CompletionEquiv

end LargeCharacteristic

end
