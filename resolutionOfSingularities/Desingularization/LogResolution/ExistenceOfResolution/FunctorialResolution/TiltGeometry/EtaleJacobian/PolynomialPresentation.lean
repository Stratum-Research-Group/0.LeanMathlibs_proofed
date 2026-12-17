import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SpanningDifferentials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.FormallyEtaleEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.PolynomialPresentation
open MvPolynomial TensorProduct

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.natCast_p_eq_zero : ((p : ℕ) : MvPolynomial (Fin n) (ZMod p)) = 0 := by
  rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin n) (ZMod p)), ZMod.natCast_self, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.zmodToAlgebra : ZMod p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n :=
  (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom _) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_modP, zero_mul])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial : MvPolynomial (Fin n) (ZMod p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n :=
  eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.zmodToAlgebra (p := p)) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* MvPolynomial (Fin n) (ZMod p) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP (p := p) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.natCast_p_eq_zero X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial_ofMvPolynomial : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial.{u} (p := p) (n := n)).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact congrArg (fun f : ZMod p →+* MvPolynomial (Fin n) (ZMod p) => f r)
      (Subsingleton.elim (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial.{u} (p := p) (n := n)).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial).comp C) ((RingHom.id _).comp C))
  · intro i
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial_toMvPolynomial : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial.{u} (p := p) (n := n)).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial = RingHom.id _ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext
  intro i
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.mvPolynomialEquiv : MvPolynomial (Fin n) (ZMod p) ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n :=
  RingEquiv.ofRingHom _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial_toMvPolynomial _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial_ofMvPolynomial

variable {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : MvPolynomial (Fin n) (ZMod p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.mvPolynomialEquiv.{u} (p := p) (n := n)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom_X (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (p := p) C (X i) = Ideal.Quotient.mk _ (C.coord i) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.mvPolynomialEquiv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom_formallyEtale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (p := p) C).FormallyEtale :=
  RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ringEquiv_formallyEtale _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_formallyEtale C)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.map_coordinateHom_formallyEtale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (nB : ℕ) :
    (MvPolynomial.map (σ := Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (p := p) C)).FormallyEtale := by
  letI : Algebra (MvPolynomial (Fin n) (ZMod p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (p := p) C).toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) (ZMod p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom_formallyEtale C
  set R := MvPolynomial (Fin n) (ZMod p)
  set Bp := MvPolynomial (Fin nB) R
  let g : Bp ⊗[R] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p ≃+* MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) :=
    (Algebra.TensorProduct.comm R Bp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin nB) R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)).toRingEquiv
  have heq : MvPolynomial.map (σ := Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (p := p) C) =
      g.toRingHom.comp (algebraMap Bp (Bp ⊗[R] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) := by
    refine RingHom.ext fun x => ?_
    show _ = (MvPolynomial.algebraTensorAlgEquiv (σ := Fin nB) R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p))
      ((Algebra.TensorProduct.comm R Bp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (x ⊗ₜ[R] (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)))
    rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  rw [heq]
  exact RingHom.FormallyEtale.comp (RingHom.formallyEtale_algebraMap.2 inferInstance)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ringEquiv_formallyEtale g)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.PolynomialPresentation
