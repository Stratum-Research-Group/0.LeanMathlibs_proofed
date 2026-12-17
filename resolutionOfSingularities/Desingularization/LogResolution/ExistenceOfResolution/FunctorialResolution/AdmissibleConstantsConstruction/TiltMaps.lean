import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.AdmissibilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltMaps
open AlgebraicGeometry CategoryTheory

universe u

section

variable (p : ℕ) [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.zmodToQuotientByP (S : Type u) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
  ((Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom (S ⧸ Ideal.span {((p : ℕ) : S)})) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h0 : (Int.castRingHom (S ⧸ Ideal.span {((p : ℕ) : S)})) ((p : ℕ) : ℤ) = 0 := by
      rw [eq_intCast, Int.cast_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})),
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [map_mul, h0, mul_zero])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom).comp
    ULift.ringEquiv.toRingHom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.intToZMod : ULift.{u} ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p :=
  ULift.ringEquiv.symm.toRingHom.comp ((Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.localIntegersToZMod : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p :=
  IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.intToZMod p) (by
    intro y
    have hy := y.2
    change IsUnit (((Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom) y.1) at hy
    exact hy.map ULift.ringEquiv.symm.toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.localIntegers_ringHom_ext {R : Type u} [CommRing R] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) : f = g := by
  refine IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) ?_
  have h : ∀ h' : ULift.{u} ℤ →+* R, h' = (Int.castRingHom R).comp ULift.ringEquiv.toRingHom := fun h' => by
    ext x
    change h' x = ((x.down : ℤ) : R)
    rw [← eq_intCast (h'.comp ULift.ringEquiv.symm.toRingHom) x.down]
    rfl
  rw [h (f.comp _), h (g.comp _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.tilt_nonempty {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hL : χ.IsStrictWithColours X L γ) : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) := by
  obtain ⟨hdom, -, ⟨f, hf⟩, -⟩ := hL
  refine ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.zmodToQuotientByP p χ.S))) ?_ ?_ ?_ ?_, Iso.refl _⟩⟩
  · have := hdom
    infer_instance
  · infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    have h1 : ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)})).comp f).FiniteType :=
      RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hf
    have h2 : (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)})).comp f = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.zmodToQuotientByP p χ.S).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.localIntegersToZMod p) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.localIntegers_ringHom_ext p _ _
    rw [h2] at h1
    exact RingHom.FiniteType.of_comp_finiteType h1
  · exact quasiCompact_of_compactSpace _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltMaps
