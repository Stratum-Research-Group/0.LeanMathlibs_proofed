import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoactionCoassociativity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {R : Type u} [CommRing R] {πI : Ideal R} {E : ChartOfAffine C R πI}
  {G : Type} [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : G → σ} [GradedRing 𝒜] (H : HomogeneousChartData E G 𝒜)

variable (C) in
def quotientPowMap {M M' : ℕ} (h : M ≤ M') : QuotientPow C M' →+* QuotientPow C M := Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

theorem mapRingHom_quotientPowMap_mem_definingIdealGroupAlgebra {M M' : ℕ} (h : M ≤ M') {x : QuotientPowGroupAlgebra C G M'} (hx : x ∈ definingIdealGroupAlgebra C G M') : mapRingHom G (quotientPowMap C h) x ∈ definingIdealGroupAlgebra C G M := by
  have hJ : Ideal.Quotient.mk (C.completionIdeal ^ M) (C.definingEquation p) ∈ definingIdeal C M := by simpa using mk_definingEquation_mul_mem_definingIdeal C M 1
  have h1 : definingIdealGroupAlgebra C G M' ≤ (definingIdealGroupAlgebra C G M).comap (mapRingHom G (quotientPowMap C h)) := by
    rw [definingIdealGroupAlgebra, Ideal.map_le_iff_le_comap, definingIdeal, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have : mapRingHom G (quotientPowMap C h) (algebraMap (QuotientPow C M') (QuotientPowGroupAlgebra C G M') (Ideal.Quotient.mk _ (C.definingEquation p))) =
        algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M) (Ideal.Quotient.mk _ (C.definingEquation p)) := by
      simp only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, mapRingHom_single]; rfl
    rw [this]; exact algebraMap_mem_definingIdealGroupAlgebra C G hJ
  exact h1 hx

theorem prod_coord_pow_pow_mem_and_toQuotient_monomial_pow (M : ℕ) : (∏ i, H.tR i ^ C.α i) ^ M ∈ 𝒜 (M • ∑ i, C.α i • H.wt i) ∧
    Ideal.Quotient.mk _ (C.monomial ^ M) = E.ι ((∏ i, H.tR i ^ C.α i) ^ M) := by
  obtain ⟨h1, h2⟩ := prod_coord_pow_mem_and_toQuotient_monomial H
  exact ⟨SetLike.pow_mem_graded M h1, by rw [map_pow, map_pow, h2]⟩

theorem mapRingHom_quotientPowMap_comp_liftCoaction {M M' : ℕ} (h : M ≤ M') : (mapRingHom G (quotientPowMap C h)).comp (liftCoaction H M') = liftCoaction H M := by
  apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftUnique p S n (fun i => C.τ (MvPolynomial.X i)) C.fpair (QuotientPowGroupAlgebra C G M) _ _ (formalEtaleTarget_chartIdealGroupAlgebra C G M)
  · intro i
    show mapRingHom G (quotientPowMap C h) (liftCoaction H M' (C.coord i)) = liftCoaction H M (C.coord i)
    rw [liftCoaction_coord, liftCoaction_coord, mapRingHom_single]; rfl
  · intro s
    rw [← Ideal.Quotient.eq]
    revert s
    rw [← funext_iff]
    show ((Ideal.Quotient.mk (definingIdealGroupAlgebra C G M)).comp ((mapRingHom G (quotientPowMap C h)).comp (liftCoaction H M')) : S → _) =
      (Ideal.Quotient.mk (definingIdealGroupAlgebra C G M)).comp (liftCoaction H M)
    congr 1
    apply ringHom_ext_of_definingEquation_of_monomial_pow E 𝒜 M
    · simp only [RingHom.comp_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 (mapRingHom_quotientPowMap_mem_definingIdealGroupAlgebra h (liftCoaction_definingEquation_mem H M'))
    · simp only [RingHom.comp_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 (liftCoaction_definingEquation_mem H M)
    · obtain ⟨hm, hx⟩ := prod_coord_pow_pow_mem_and_toQuotient_monomial_pow H M
      have h1 := mapRingHom_quotientPowMap_mem_definingIdealGroupAlgebra h (liftCoaction_sub_single_mem_of_homogeneous H M' hm hx)
      rw [map_sub, mapRingHom_single] at h1
      have h2 : quotientPowMap C h (Ideal.Quotient.mk _ (C.monomial ^ M)) = 0 := mk_monomial_pow_eq_zero C M
      rw [h2, single_zero, sub_zero] at h1
      simp only [RingHom.comp_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h1
    · simp only [RingHom.comp_apply, liftCoaction_eq_zero_of_mem_pow H M (Ideal.pow_mem_pow (monomial_mem_completionIdeal C) M), map_zero]
    · intro l a s ha hs
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq]
      have h1 := mapRingHom_quotientPowMap_mem_definingIdealGroupAlgebra h (liftCoaction_sub_single_mem_of_homogeneous H M' ha hs)
      have h2 := liftCoaction_sub_single_mem_of_homogeneous H M ha hs
      rw [map_sub, mapRingHom_single] at h1
      have h3 : quotientPowMap C h (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := rfl
      rw [h3] at h1
      have := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right] at this

theorem mapRingHom_quotientPowMap_quotientCoaction {M M' : ℕ} (h : M ≤ M') (b : QuotientPow C M') :
    mapRingHom G (quotientPowMap C h) (quotientCoaction H M' b) = quotientCoaction H M (quotientPowMap C h b) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact congrArg (fun f => f s) (mapRingHom_quotientPowMap_comp_liftCoaction H h)

theorem coeff_mem_definingIdeal (M : ℕ) {x : QuotientPowGroupAlgebra C G M} (hx : x ∈ definingIdealGroupAlgebra C G M) (k : G) : x.coeff k ∈ definingIdeal C M := by
  have h1 : definingIdealGroupAlgebra C G M ≤ RingHom.ker (mapRingHom G (Ideal.Quotient.mk (definingIdeal C M))) := by
    rw [definingIdealGroupAlgebra, Ideal.map_le_iff_le_comap]
    intro j hj
    rw [Ideal.mem_comap, RingHom.mem_ker, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, mapRingHom_single]
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hj]
  have h2 := congrArg (fun f => f.coeff k) (RingHom.mem_ker.1 (h1 hx))
  simp only [coeff_mapRingHom, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem mem_span_definingEquation_sup_of_mk_mem_definingIdeal (M : ℕ) {t : S} (ht : Ideal.Quotient.mk (C.completionIdeal ^ M) t ∈ definingIdeal C M) :
    t ∈ Ideal.span {C.definingEquation p} ⊔ C.completionIdeal ^ M := by
  obtain ⟨x, hx, hxt⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ht
  have : t - x ∈ C.completionIdeal ^ M := by rw [← Ideal.Quotient.eq]; exact hxt.symm
  have h := Submodule.add_mem_sup hx this
  rwa [add_sub_cancel] at h

theorem isAdicComplete_completionIdeal : IsAdicComplete C.completionIdeal S := C.complete

theorem exists_mk_eq_coeff_quotientCoaction (l : G) (s0 : S) :
    ∃ s : S, ∀ N, Ideal.Quotient.mk (C.completionIdeal ^ N) s = (quotientCoaction H N (Ideal.Quotient.mk _ s0)).coeff l := by
  have hpc : IsPrecomplete C.completionIdeal S := (isAdicComplete_completionIdeal (C := C)).toIsPrecomplete
  let f : ℕ → S := fun N => Classical.choose (Ideal.Quotient.mk_surjective ((quotientCoaction H N (Ideal.Quotient.mk _ s0)).coeff l))
  have hf : ∀ N, Ideal.Quotient.mk (C.completionIdeal ^ N) (f N) = (quotientCoaction H N (Ideal.Quotient.mk _ s0)).coeff l := fun N =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective ((quotientCoaction H N (Ideal.Quotient.mk _ s0)).coeff l))
  have hc : ∀ {m k : ℕ} (h : m ≤ k), Ideal.Quotient.mk (C.completionIdeal ^ m) (f k) = Ideal.Quotient.mk (C.completionIdeal ^ m) (f m) := by
    intro m k h
    have e1 : Ideal.Quotient.mk (C.completionIdeal ^ m) (f k) = quotientPowMap C h (Ideal.Quotient.mk _ (f k)) := rfl
    rw [e1, hf, hf]
    have := congrArg (fun x => x.coeff l) (mapRingHom_quotientPowMap_quotientCoaction H h (Ideal.Quotient.mk _ s0))
    simp only [coeff_mapRingHom] at this
    rw [this]; rfl
  obtain ⟨L, hL⟩ := IsPrecomplete.prec hpc (f := f) (fun {m k} h => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]; exact (hc h).symm)
  refine ⟨L, fun N => ?_⟩
  have := hL N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq] at this
  rw [← this, hf]

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
