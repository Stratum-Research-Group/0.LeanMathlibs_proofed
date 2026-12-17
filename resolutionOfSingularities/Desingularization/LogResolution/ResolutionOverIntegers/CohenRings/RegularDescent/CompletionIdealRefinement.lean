import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LogLiftAtBoundaryPoint
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

theorem sup_pow_le_sup_pow {S : Type*} [CommRing S] (I J : Ideal S) (m : ℕ) : (I ⊔ J) ^ m ≤ I ⊔ J ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc (I ⊔ J) ^ m * (I ⊔ J) ≤ (I ⊔ J ^ m) * (I ⊔ J) := Ideal.mul_mono_left ih
      _ ≤ I ⊔ J ^ m * J := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        refine sup_le (sup_le (le_sup_of_le_left Ideal.mul_le_left) (le_sup_of_le_left Ideal.mul_le_left))
          (sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right)

theorem span_pair_pow_le_span_sub_mul_sup {S : Type*} [CommRing S] (P X G : S) (m : ℕ) :
    Ideal.span {P, X} ^ m ≤ Ideal.span {P - X * G} ⊔ Ideal.span {X ^ m} := by
  have h1 : Ideal.span {P, X} ≤ Ideal.span {P - X * G} ⊔ Ideal.span {X} := by
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · have h := Ideal.add_mem (Ideal.span {z - X * G} ⊔ Ideal.span {X})
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (z - X * G)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right G _ (Ideal.mem_span_singleton_self X)))
      rwa [sub_add_cancel] at h
    · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  calc Ideal.span {P, X} ^ m ≤ (Ideal.span {P - X * G} ⊔ Ideal.span {X}) ^ m := Ideal.pow_right_mono h1 m
    _ ≤ _ := by rw [← Ideal.span_singleton_pow]; exact sup_pow_le_sup_pow _ _ m

theorem isUnit_of_isUnit_mk_of_le_jacobson {S : Type*} [CommRing S] {I : Ideal S} (hI : I ≤ (⊥ : Ideal S).jacobson) {u : S}
    (hu : IsUnit (Ideal.Quotient.mk I u)) : IsUnit u := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hw
  have h := (Ideal.mem_jacobson_bot.1 (hI hw)) 1
  rw [mul_one, sub_add_cancel] at h
  exact isUnit_of_mul_isUnit_left h

theorem isAdicClosed_of_isNoetherianRing {D : Type*} [CommRing D] [IsNoetherianRing D] (dd : Ideal D)
    (hc : IsAdicComplete dd D) (I : Ideal D) : NilpotentLifting.IsAdicClosed dd I := by
  apply le_antisymm
  · intro z hz
    have hH := (FrobeniusIdealRefinement.isAdicComplete_map_quotient dd hc I).toIsHausdorff
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hH.haus' _ fun m => ?_
    rw [FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    have h1 : z ∈ I ⊔ dd ^ m := (Ideal.mem_iInf.1 hz) m
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) h1
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at h2
  · exact le_iInf fun m => le_sup_left

section
variable {p : ℕ} {n : ℕ} {S : Type w} [CommRing S]

theorem definingEquation_eq (C : StrictLogChart p n S) : C.definingEquation p = (p : S) - C.monomial * C.g := rfl

theorem completionIdeal_eq (C : StrictLogChart p n S) : C.completionIdeal = Ideal.span {(p : S), C.monomial} := rfl

theorem isAdicComplete_completionIdeal (C : StrictLogChart p n S) : IsAdicComplete C.completionIdeal S := C.complete

theorem definingEquation_mem_completionIdeal (C : StrictLogChart p n S) : C.definingEquation p ∈ C.completionIdeal :=
  Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

theorem completionIdeal_le_jacobson_bot (C : StrictLogChart p n S) : C.completionIdeal ≤ (⊥ : Ideal S).jacobson :=
  (isAdicComplete_completionIdeal C).le_jacobson_bot

theorem formalEtaleTarget_completionIdeal_definingEquation (C : StrictLogChart p n S) : FormalEtaleTarget p C.completionIdeal (Ideal.span {C.definingEquation p}) := by
  have := C.noeth
  refine ⟨by rw [completionIdeal_eq]; exact Submodule.fg_span (Set.toFinite _), isAdicComplete_completionIdeal C,
    ⟨1, by rw [pow_one]; exact Ideal.subset_span (Set.mem_insert _ _)⟩, ?_, isAdicClosed_of_isNoetherianRing _ (isAdicComplete_completionIdeal C) _⟩
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact definingEquation_mem_completionIdeal C

theorem isUnit_of_isUnit_mk_definingEquation (C : StrictLogChart p n S) {u : S} (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) u)) :
    IsUnit u :=
  isUnit_of_isUnit_mk_of_le_jacobson (le_trans (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact definingEquation_mem_completionIdeal C) (completionIdeal_le_jacobson_bot C)) hu

end

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

theorem mem_span_coord_of_natCast_mul_mem (C : StrictLogChart p n S) (l : Fin n) {z : S} (hz : (p : S) * z ∈ Ideal.span {C.coord l}) :
    z ∈ Ideal.span {C.coord l} := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hz
  have hreg := PBasisCoefficients.isSMulRegular_coord_quotient_primeCoordinateIdeal C ∅ (i := l) (by simp)
  have hy0 : Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C ∅) y = 0 := by
    apply hreg
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm, hy]
    exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [Ideal.Quotient.eq_zero_iff_mem] at hy0
  simp only [PBasisCoefficients.primeCoordinateIdeal, Finset.coe_empty, Set.image_empty, Ideal.span_empty, sup_bot_eq] at hy0
  rw [Ideal.mem_span_singleton'] at hy0
  obtain ⟨y', rfl⟩ := hy0
  have e : (p : S) * z = (p : S) * (y' * C.coord l) := by rw [← hy]; ring
  have hz' : z = y' * C.coord l := C.fpair.1 (by simpa [smul_eq_mul] using e)
  rw [hz']; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end

section
variable {p : ℕ} {n : ℕ} {S : Type u} [CommRing S]

noncomputable def refinementMap (C : StrictLogChart p n S) (h : S) : S →+* AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h) :=
  (algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))).comp
    (algebraMap S (Localization.Away h))

theorem refine_coord (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) (C : StrictLogChart p n S) (h : S) (i : Fin n) :
    (FrobeniusIdealRefinement.refine hp hCN C h).coord i = refinementMap C h (C.coord i) := rfl

theorem refine_monomial (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) (C : StrictLogChart p n S) (h : S) :
    (FrobeniusIdealRefinement.refine hp hCN C h).monomial = refinementMap C h C.monomial := by
  simp only [StrictLogChart.monomial, map_prod, map_pow, refine_coord]
  rfl

theorem refine_definingEquation (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) (C : StrictLogChart p n S) (h : S) :
    (FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p = refinementMap C h (C.definingEquation p) := by
  rw [definingEquation_eq, definingEquation_eq, refine_monomial, map_sub, map_mul, map_natCast]
  rfl

end

end LogLiftAtBoundaryPoint
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
