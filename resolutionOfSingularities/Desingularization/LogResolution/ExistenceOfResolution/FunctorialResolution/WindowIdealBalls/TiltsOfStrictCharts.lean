import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
open AlgebraicGeometry CategoryTheory

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.residueHomZMod (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* ULift.{u} (ZMod p) :=
  IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (g := (ULift.ringEquiv.symm.toRingHom).comp ((Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom))
    (fun y => by
      have hy : IsUnit (((Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom) (y : ULift.{u} ℤ)) := y.2
      exact hy.map ULift.ringEquiv.symm.toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ringHom_ext_uliftInt {R : Type*} [Ring R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  ext x
  have hx : x = ((x.down : ℤ) : ULift.{u} ℤ) := by ext; simp
  rw [hx, map_intCast, map_intCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ringHom_ext_intLocalization (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) : f = g :=
  IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ringHom_ext_uliftInt _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.natCast_p_eq_zero_quotient (p : ℕ) (S : Type u) [CommRing S] :
    ((p : ℕ) : S ⧸ Ideal.span {((p : ℕ) : S)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.finiteType_reductionHom (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S)
    (hf : f.FiniteType) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.natCast_p_eq_zero_quotient p S)).FiniteType := by
  have h1 : ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})).comp f).FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hf
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ringHom_ext_intLocalization p ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})).comp f)
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.natCast_p_eq_zero_quotient p S)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.residueHomZMod p))] at h1
  exact RingHom.FiniteType.of_comp_finiteType h1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltOfReductionDomain (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S]
    (hd : IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)})) (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) (hf : f.FiniteType) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S where
  Vb :=
    { X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S
      s := Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.natCast_p_eq_zero_quotient p S)))
      reduced := by
        have := hd
        infer_instance
      separated := inferInstance
      lft := HasRingHomProperty.Spec_iff.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.finiteType_reductionHom p S f hf)
      qc := inferInstance }
  e := Iso.refl _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.nonempty_tilt_of_strict_chart {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ) : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) := by
  obtain ⟨hd, -, ⟨f, hf⟩, -⟩ := h
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltOfReductionDomain p χ.S hd f hf⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
