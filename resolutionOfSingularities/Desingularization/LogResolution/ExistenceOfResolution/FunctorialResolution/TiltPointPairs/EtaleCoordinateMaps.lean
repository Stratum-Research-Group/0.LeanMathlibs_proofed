import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.FormallyEtaleEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime (p : ℕ) (S : Type u) [CommRing S] : Type u := S ⧸ Ideal.span {((p : ℕ) : S)}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime (p n : ℕ) : Type := MvPolynomial (Fin n) ℤ ⧸ Ideal.span {((p : ℕ) : MvPolynomial (Fin n) ℤ)}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift (p n : ℕ) : Type u := ULift.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_prime_eq_zero : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMapBase (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp C.τ) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp only [RingHom.comp_apply, map_mul, map_natCast]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_prime_eq_zero, zero_mul])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMapBase (p := p) C).comp ULift.ringEquiv.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_up_mk (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (q : MvPolynomial (Fin n) ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (ULift.up (Ideal.Quotient.mk _ q)) = Ideal.Quotient.mk _ (C.τ q) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.map_span_prime (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) :
    letI := C.τ.toAlgebra
    (Ideal.span {((p : ℕ) : MvPolynomial (Fin n) ℤ)}).map (algebraMap (MvPolynomial (Fin n) ℤ) S) =
      Ideal.span {((p : ℕ) : S)} := by
  letI := C.τ.toAlgebra
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMapBase_formallyEtale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMapBase (p := p) C).FormallyEtale := by
  letI := C.τ.toAlgebra
  have hS : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  set I := Ideal.span {((p : ℕ) : MvPolynomial (Fin n) ℤ)}
  have e1 := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  have h1 : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n) (S ⧸ I.map (algebraMap (MvPolynomial (Fin n) ℤ) S)) :=
    Algebra.FormallyEtale.of_equiv e1.symm
  have h2 : (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n) (S ⧸ I.map (algebraMap (MvPolynomial (Fin n) ℤ) S))).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.2 h1
  let e2 : (S ⧸ I.map (algebraMap (MvPolynomial (Fin n) ℤ) S)) ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S :=
    Ideal.quotEquivOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.map_span_prime (p := p) C)
  have h3 : e2.toRingHom.FormallyEtale := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ringEquiv_formallyEtale e2
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMapBase (p := p) C = e2.toRingHom.comp
      (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n) (S ⧸ I.map (algebraMap (MvPolynomial (Fin n) ℤ) S))) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      rfl
  rw [heq]
  exact h2.comp h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_formallyEtale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).FormallyEtale :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ringEquiv_formallyEtale ULift.ringEquiv).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMapBase_formallyEtale C)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.instIsNoetherianRingPolyModPrimeULift : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) :=
  isNoetherianRing_of_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n) ULift.ringEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.intCast_finiteType (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).FiniteType := by
  have hl := tb.Vb.lft
  have : LocallyOfFiniteType (Spec.map (Spec.preimage (tb.e.inv ≫ tb.Vb.s))) := by
    rw [Spec.map_preimage]; infer_instance
  have hφ := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have hZ : (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)).FiniteType := RingHom.FiniteType.of_surjective _ (by
    intro x
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective x.down
    exact ⟨z, ULift.down_injective (by simp [hz])⟩)
  have he : Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) =
      (Spec.preimage (tb.e.inv ≫ tb.Vb.s)).hom.comp (Int.castRingHom _) :=
    RingHom.ext_int _ _
  rw [he]
  exact hφ.comp hZ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_finiteType (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).FiniteType := by
  refine RingHom.FiniteType.of_comp_finiteType (f := Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n)) ?_
  rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp (Int.castRingHom _) = Int.castRingHom _ from RingHom.ext_int _ _]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.intCast_finiteType tb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_etale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).Etale := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).toAlgebra
  have h1 : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_formallyEtale C
  have h2 : Algebra.FinitePresentation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) :=
    RingHom.FinitePresentation.of_finiteType.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_finiteType C tb)
  exact RingHom.etale_algebraMap.2 { }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_smooth (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).Smooth :=
  ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_etale C tb)).2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
