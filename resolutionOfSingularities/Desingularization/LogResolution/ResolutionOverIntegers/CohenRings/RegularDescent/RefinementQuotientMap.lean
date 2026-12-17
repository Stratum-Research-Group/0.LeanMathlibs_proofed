import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LogLiftAtBoundaryPoint

theorem mk_mem_span_mk_pow_iff {T : Type*} [CommRing T] (F X z : T) (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span {F}) z ∈ (Ideal.span {Ideal.Quotient.mk (Ideal.span {F}) X}) ^ m ↔
      z ∈ Ideal.span {F} ⊔ Ideal.span {X ^ m} := by
  rw [Ideal.span_singleton_pow, ← map_pow, ← Set.image_singleton, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup,
    sup_comm]

section
variable {p : ℕ} (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) {n : ℕ} {S : Type u} [CommRing S]

theorem span_definingEquation_le_comap_refinementMap (C : StrictLogChart p n S) (h : S) :
    Ideal.span {C.definingEquation p} ≤ (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}).comap (refinementMap C h) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, refine_definingEquation]
  exact Ideal.mem_span_singleton_self _

noncomputable def refinementQuotientMap (C : StrictLogChart p n S) (h : S) :
    S ⧸ Ideal.span {C.definingEquation p} →+* AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h) ⧸
      Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p} :=
  Ideal.quotientMap _ (refinementMap C h) (span_definingEquation_le_comap_refinementMap hp hCN C h)

theorem refinementQuotientMap_mk (C : StrictLogChart p n S) (h : S) (z : S) :
    refinementQuotientMap hp hCN C h (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (refinementMap C h z) := Ideal.quotientMap_mk

theorem refinementIdeal_fg (C : StrictLogChart p n S) (h : S) : (FrobeniusIdealRefinement.refinementIdeal C h).FG := by
  unfold FrobeniusIdealRefinement.refinementIdeal; exact Submodule.fg_span (Set.toFinite _)

theorem map_refinementIdeal_eq_completionIdeal (C : StrictLogChart p n S) (h : S) :
    (FrobeniusIdealRefinement.refinementIdeal C h).map (algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))) =
      (FrobeniusIdealRefinement.refine hp hCN C h).completionIdeal := by
  have hp' : ((p : Localization.Away h)) ∈ FrobeniusIdealRefinement.refinementIdeal C h := Ideal.subset_span (Set.mem_insert _ _)
  have hx' : algebraMap S (Localization.Away h) C.monomial ∈ FrobeniusIdealRefinement.refinementIdeal C h :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have e : (FrobeniusIdealRefinement.refine hp hCN C h).monomial = algebraMap (Localization.Away h)
          (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h)) (algebraMap S (Localization.Away h) C.monomial) :=
        refine_monomial hp hCN C h
      rw [← e]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [completionIdeal_eq, Ideal.span_le]
    rintro z (rfl | rfl)
    · have := Ideal.mem_map_of_mem (algebraMap (Localization.Away h)
        (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))) hp'
      rwa [map_natCast] at this
    · rw [refine_monomial]; exact Ideal.mem_map_of_mem _ hx'

theorem isUnit_refinementMap_self (C : StrictLogChart p n S) (h : S) : IsUnit (refinementMap C h h) :=
  ((IsLocalization.Away.algebraMap_isUnit h).map
    (algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))))

theorem refinementIdeal_pow_le (C : StrictLogChart p n S) (h : S) (m : ℕ) :
    (FrobeniusIdealRefinement.refinementIdeal C h) ^ m ≤ Ideal.span {algebraMap S (Localization.Away h) (C.definingEquation p)} ⊔
      Ideal.span {(algebraMap S (Localization.Away h) C.monomial) ^ m} := by
  have e : algebraMap S (Localization.Away h) (C.definingEquation p) =
      (p : Localization.Away h) - algebraMap S _ C.monomial * algebraMap S _ C.g := by
    rw [definingEquation_eq, map_sub, map_mul, map_natCast]
  rw [e]; exact span_pair_pow_le_span_sub_mul_sup _ _ _ m

end

end LogLiftAtBoundaryPoint
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
