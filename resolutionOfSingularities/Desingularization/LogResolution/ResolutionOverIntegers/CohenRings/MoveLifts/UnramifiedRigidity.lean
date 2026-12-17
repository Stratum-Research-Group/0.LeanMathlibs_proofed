import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedRigidityModT
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CoefficientInvariance

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionRestriction

theorem unramifiedRigidityModT (k : Type u) [Field k] : UnramifiedRigidityModT k := by
  intro K _ _ A T p hp P' E' _ _ _ _ σ hT hP a ha
  let φ : A →+* MvPowerSeries (Fin p.N) (A ⧸ Ideal.span {T}) :=
    (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T}))).comp (expansionRestrictHom A p.τ hp)
  have hpT : expansionRestrictHom A p.τ hp T = C T :=
    eq_of_map_val_eq A (by rw [map_val_expansionRestrictHom, hT, map_C]; rfl)
  have hφT : φ T = 0 := by
    change MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T})) (expansionRestrictHom A p.τ hp T) = 0
    rw [hpT, map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self T), map_zero]
  let pb : A ⧸ Ideal.span {T} →+* MvPowerSeries (Fin p.N) (A ⧸ Ideal.span {T}) :=
    Ideal.Quotient.lift (Ideal.span {T}) φ (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, hφT, mul_zero])
  have hpb : ∀ x, pb (Ideal.Quotient.mk _ x) = φ x := fun x => Ideal.Quotient.lift_mk _ _ _
  have rig : pb.comp σ = (C (σ := Fin p.N)).comp σ := by
    refine formallyUnramifiedPowerSeriesLiftUnique P' E' (A ⧸ Ideal.span {T}) _ _ (RingHom.ext fun x => ?_) (fun x => ?_)
    · obtain ⟨a', ha', hm⟩ := hP x
      change pb (σ (algebraMap P' E' x)) = C (σ (algebraMap P' E' x))
      rw [← ha', hpb]
      exact (coeffsCongrMod_iff_map_mk_eq_C A T a' _).1 (by rw [map_val_expansionRestrictHom]; exact hm)
    · change constantCoeff (pb (σ x)) = constantCoeff (C (σ x))
      generalize σ x = y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hpb, constantCoeff_C]
      change constantCoeff (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T})) (expansionRestrictHom A p.τ hp b)) = _
      rw [constantCoeff_map]
      congr 1
      apply Subtype.ext
      change coeff 0 (p.τ b) = b
      rw [coeff_zero_eq_constantCoeff_apply, p.id0]
  obtain ⟨e, he⟩ := ha
  rw [← map_val_expansionRestrictHom A p.τ hp a, coeffsCongrMod_iff_map_mk_eq_C]
  change φ a = _
  rw [← hpb, ← he]
  exact RingHom.congr_fun rig e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
