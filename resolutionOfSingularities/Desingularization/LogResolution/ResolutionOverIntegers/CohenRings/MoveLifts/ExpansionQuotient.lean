import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedChartLiftData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionCongruence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionRestriction

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffsCongrMod_of_eq_C_add_C_mul {R : Subalgebra k K} {T x : K} {σ : Type} {F G : MvPowerSeries σ K} (hG : HasCoeffsIn (R : Set K) G)
    (h : F = C x + C T * G) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T F x := by
  intro d
  rw [h, add_sub_cancel_left, coeff_C_mul]
  refine Submodule.mem_span_singleton.2 ⟨⟨coeff d G, hG d⟩, ?_⟩
  rw [Subalgebra.smul_def]
  ring

theorem coeffsCongrMod_of_eq_C {R : Subalgebra k K} {T x : K} {σ : Type} {F : MvPowerSeries σ K} (h : F = C x) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T F x :=
  coeffsCongrMod_of_eq_C_add_C_mul (G := 0) (fun d => by simp) (by rw [h, mul_zero, add_zero])

theorem hasCoeffsIn_X {R : Subalgebra k K} {σ : Type} (s : σ) : HasCoeffsIn (R : Set K) (X s : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

variable (A : Subalgebra k K) (T : A) (p : LocalPresentation k K) (hp : ∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f))

theorem expansionRestrictHom_radius (hT : p.τ (T : K) = C (T : K)) : expansionRestrictHom A p.τ hp T = C T :=
  eq_of_map_val_eq A (by rw [map_val_expansionRestrictHom, hT, map_C]; rfl)

noncomputable def expansionQuotientSpan (hT : p.τ (T : K) = C (T : K)) :
    A ⧸ Ideal.span {T} →+* MvPowerSeries (Fin p.N) (A ⧸ Ideal.span {T}) :=
  Ideal.Quotient.lift (Ideal.span {T})
    ((MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T}))).comp (expansionRestrictHom A p.τ hp)) (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, RingHom.comp_apply, RingHom.comp_apply, expansionRestrictHom_radius A T p hp hT, map_C,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self T), map_zero, mul_zero])

theorem expansionQuotientSpan_mk (hT : p.τ (T : K) = C (T : K)) (a : A) :
    expansionQuotientSpan A T p hp hT (Ideal.Quotient.mk _ a) = MvPowerSeries.map (Ideal.Quotient.mk _) (expansionRestrictHom A p.τ hp a) :=
  Ideal.Quotient.lift_mk _ _ _

theorem coeffsCongrMod_iff_expansionQuotientSpan_mk_eq_C (hT : p.τ (T : K) = C (T : K)) (a : A) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A (T : K) (p.τ a) a ↔ expansionQuotientSpan A T p hp hT (Ideal.Quotient.mk _ a) = C (Ideal.Quotient.mk _ a) := by
  rw [expansionQuotientSpan_mk, ← coeffsCongrMod_iff_map_mk_eq_C, map_val_expansionRestrictHom]

include hp in
theorem exists_coeffsCongrMod_of_forall_X (hT : p.τ (T : K) = C (T : K)) {ιv : Type*} (E' : Type u) [CommRing E']
    [Algebra (MvPolynomial ιv (ULift.{u} ℤ)) E'] (σ : E' →+* A ⧸ Ideal.span {T})
    (hv : ∀ q, ∃ a : A, σ (algebraMap (MvPolynomial ιv (ULift.{u} ℤ)) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A (T : K) (p.τ a) a) :
    ∀ x : MvPolynomial ιv (ULift.{u} ℤ), ∃ a : A, Ideal.Quotient.mk _ a = σ (algebraMap (MvPolynomial ιv (ULift.{u} ℤ)) E' x) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A (T : K) (p.τ a) a := by
  have key : (expansionQuotientSpan A T p hp hT).comp (σ.comp (algebraMap (MvPolynomial ιv (ULift.{u} ℤ)) E')) =
      (C (σ := Fin p.N)).comp (σ.comp (algebraMap (MvPolynomial ιv (ULift.{u} ℤ)) E')) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun q => ?_)
    · obtain ⟨n⟩ := c
      rw [show (ULift.up n : ULift.{u} ℤ) = (n : ULift.{u} ℤ) from rfl, map_intCast, map_intCast, map_intCast]
    · obtain ⟨a, ha, hm⟩ := hv q
      simp only [RingHom.comp_apply]
      rw [ha]
      exact (coeffsCongrMod_iff_expansionQuotientSpan_mk_eq_C A T p hp hT a).1 hm
  intro x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (σ (algebraMap (MvPolynomial ιv (ULift.{u} ℤ)) E' x))
  refine ⟨a, ha, (coeffsCongrMod_iff_expansionQuotientSpan_mk_eq_C A T p hp hT a).2 ?_⟩
  rw [ha]
  exact RingHom.congr_fun key x

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionCongruence
