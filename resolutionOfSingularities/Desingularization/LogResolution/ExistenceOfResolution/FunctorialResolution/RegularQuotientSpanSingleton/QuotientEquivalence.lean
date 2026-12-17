import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.QuotientEquivalence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ) (U : E.EE.Opens) (hU : IsAffineOpen U) (h1 : 1 ≤ r0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentUnit_val : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentUnit E U : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U) = algebraMap (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParamQuotient E U)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U) Polynomial.X :=
  IsUnit.unit_spec _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient_comp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient E r0 U hU h1).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParamQuotient E U)))
  rw [RingHom.comp_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient, IsLocalization.Away.lift_comp, RingHom.id_comp]
  apply Polynomial.ringHom_ext
  · intro a
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient E r0 U hU h1 (Ideal.Quotient.mk _ (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) ∣_ U).appTop a')) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient, Ideal.Quotient.lift_mk]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient E r0 U hU h1 _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_projection]
    rfl
  · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient,
      Ideal.Quotient.lift_mk]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient E r0 U hU h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.complementCoordinate E r0 U) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_complementCoordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentUnit_val]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient_X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 (algebraMap (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParamQuotient E U)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U) Polynomial.X) =
    Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.complementCoordinate E r0 U) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient, IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_comp_laurentQuotientToQuotient : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient E r0 U hU h1 ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1) =
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U})) := by
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isPushout_preimage_globalSections E r0 U hU).hom_ext
  · ext a
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient E r0 U hU h1 (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) ∣_ U).appTop a)) =
      Ideal.Quotient.mk _ (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) ∣_ U).appTop a)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_projection]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 (algebraMap (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParamQuotient E U)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U)
      (Polynomial.C (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.paramSection E U}) a))) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient, IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).inv]
    ext1
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRing_ringHom_ext
    · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient E r0 U hU h1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToRootTorsor E r0 U).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0))) =
        Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToRootTorsor E r0 U).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_rootTorsor, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorRingToLaurentQuotient_coord]
      change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 0 = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U)
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient E r0 U hU h1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToRootTorsor E r0 U).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1))) =
        Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToRootTorsor E r0 U).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_rootTorsor, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorRingToLaurentQuotient_coord]
      change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentUnit E U : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U) = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentUnit_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient_comp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient E r0 U hU h1) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  ext a
  have h := congrArg (fun f => f a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToLaurentQuotient_comp_laurentQuotientToQuotient E r0 U hU h1)
  simp only [CommRingCat.hom_ofHom] at h
  rw [RingHom.comp_apply, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient, Ideal.Quotient.lift_mk]
  exact h

include hU h1 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.nonempty_quotient_ringEquiv_laurentQuotient : Nonempty (Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme, ⊤) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U} ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U) :=
  ⟨RingEquiv.ofRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient E r0 U hU h1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient E r0 U h1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.quotientToLaurentQuotient_comp E r0 U hU h1)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.laurentQuotientToQuotient_comp E r0 U hU h1)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.QuotientEquivalence
