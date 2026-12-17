import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.JacobianDeterminant
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.PolynomialPresentation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SpanningDifferentials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.FormallyEtaleEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.SmoothCoordinateChange
open MvPolynomial KaehlerDifferential

universe u

section

variable {p : ℕ} [Fact p.Prime] {n nB : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) :
    MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away h1 :=
  (algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1)).comp
    ((MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom (p := p) C)).comp (sumAlgEquiv (ZMod p) (Fin nB) (Fin n)).toRingEquiv.toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom_formallyEtale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom C h1).FormallyEtale :=
  RingHom.FormallyEtale.comp (RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ringEquiv_formallyEtale _)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.map_coordinateHom_formallyEtale C nB)) (RingHom.formallyEtale_algebraMap.2 (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers h1)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom_inl (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (l : Fin nB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom C h1 (X (Sum.inl l)) = algebraMap _ _ (X l : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom_inr (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (k : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom C h1 (X (Sum.inr k)) = algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ (C.coord k)) : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateHom_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial_bijective : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial.{u} (p := p) (n := n)) := by
  refine ⟨fun x y h => ?_, fun y => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial y, RingHom.congr_fun _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial_ofMvPolynomial y⟩⟩
  calc x = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial) x := (RingHom.congr_fun _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial_toMvPolynomial x).symm
    _ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial) y := by rw [RingHom.comp_apply, h, ← RingHom.comp_apply]
    _ = y := RingHom.congr_fun _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.ofMvPolynomial_toMvPolynomial y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.rename_inr_smooth :
    ((rename (R := ZMod p) (Sum.inr : Fin n → Fin nB ⊕ Fin n)).toRingHom).Smooth := by
  have heq : (rename (R := ZMod p) (Sum.inr : Fin n → Fin nB ⊕ Fin n)).toRingHom =
      (sumAlgEquiv (ZMod p) (Fin nB) (Fin n)).symm.toRingEquiv.toRingHom.comp
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (MvPolynomial (Fin nB) (MvPolynomial (Fin n) (ZMod p)))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro k
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.algebraMap_eq]
      symm
      rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_ringEquiv,
        AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inr]
  rw [heq]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩)
    (RingHom.Smooth.of_bijective (sumAlgEquiv (ZMod p) (Fin nB) (Fin n)).symm.bijective)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.intCast_finiteType_localization (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p))
    (g : Localization.Away h1) : (Int.castRingHom (Localization.Away g)).FiniteType := by
  have e : Int.castRingHom (Localization.Away g) = (algebraMap (Localization.Away h1) (Localization.Away g)).comp
      ((algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1)).comp
        ((MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p →+* MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)).comp (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)))) :=
    RingHom.ext_int _ _
  rw [e]
  refine RingHom.FiniteType.comp ?_ (RingHom.FiniteType.comp ?_ (RingHom.FiniteType.comp ?_
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.intCast_finiteType tb)))
  · exact RingHom.FiniteType.of_finitePresentation
      (RingHom.finitePresentation_algebraMap.2 (IsLocalization.Away.finitePresentation (S := Localization.Away g) g))
  · exact RingHom.FiniteType.of_finitePresentation
      (RingHom.finitePresentation_algebraMap.2 (IsLocalization.Away.finitePresentation (S := Localization.Away h1) h1))
  · exact (RingHom.finiteType_algebraMap).2 inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChange_smooth (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)] (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (T : Fin n → Localization.Away h1)
    (hT : ∀ k, T k - algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ (C.coord k)) : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) ∈
      Ideal.span (Set.range fun l => algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1) (MvPolynomial.X l))) :
    ∃ Jd : Localization.Away h1,
      Jd - 1 ∈ Ideal.span (Set.range fun l => algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1) (MvPolynomial.X l)) ∧
      ∀ (f : Localization.Away h1) (hp : ((p : ℕ) : Localization.Away (Jd * f)) = 0),
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP (p := p) hp (fun k => algebraMap _ (Localization.Away (Jd * f)) (T k))).Smooth := by
  letI : Algebra (ZMod p) (Localization.Away h1) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom C h1).comp MvPolynomial.C).toAlgebra
  let ψ0 : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →ₐ[ZMod p] Localization.Away h1 :=
    { toRingHom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom C h1, commutes' := fun _ => rfl }
  have hψ0 : (ψ0 : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away h1).FormallyEtale := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom_formallyEtale C h1
  have hψ0u : (ψ0 : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away h1).FormallyUnramified := by
    letI := (ψ0 : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away h1).toAlgebra
    haveI : Algebra.FormallyEtale (MvPolynomial (Fin nB ⊕ Fin n) (ZMod p)) (Localization.Away h1) := hψ0
    exact inferInstanceAs (Algebra.FormallyUnramified (MvPolynomial (Fin nB ⊕ Fin n) (ZMod p)) (Localization.Away h1))
  have hsp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified_algHom ψ0 hψ0u
  have hbl : (fun l => ψ0 (X (Sum.inl l))) =
      fun l => algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1) (MvPolynomial.X l) :=
    funext fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom_inl C h1 l
  obtain ⟨Jd, hJd, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.exists_jacobian_determinant ψ0 hsp T (fun k => by
    rw [hbl]
    have e : ψ0 (X (Sum.inr k)) = algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ (C.coord k)) :
        MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChangeHom_inr C h1 k
    rw [e]
    exact hT k)
  refine ⟨Jd, by rw [← hbl]; exact hJd, fun f hp => ?_⟩
  have hu : IsUnit (algebraMap (Localization.Away h1) (Localization.Away (Jd * f)) Jd) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Jd * f)) (Jd * f)
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hloc : (algebraMap (Localization.Away h1) (Localization.Away (Jd * f))).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.2 (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (Jd * f)))
  set w : Fin nB ⊕ Fin n → Localization.Away h1 := Sum.elim (fun l => ψ0 (X (Sum.inl l))) T
  have hφ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.formallyEtale_of_localization ψ0 hψ0 w Jd hJ hu hloc
  set φD : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →ₐ[ZMod p] Localization.Away (Jd * f) :=
    aeval (fun j => algebraMap (Localization.Away h1) (Localization.Away (Jd * f)) (w j))
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP (p := p) hp (fun k => algebraMap _ (Localization.Away (Jd * f)) (T k)) =
      (φD : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away (Jd * f)).comp
        ((rename (R := ZMod p) (Sum.inr : Fin n → Fin nB ⊕ Fin n)).toRingHom.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext
    intro k
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial, φD, w]
  have hφs : (φD : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away (Jd * f)).Smooth := by
    rw [RingHom.smooth_def]
    refine ⟨?_, ?_⟩
    · letI := (φD : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away (Jd * f)).toAlgebra
      haveI : Algebra.FormallyEtale (MvPolynomial (Fin nB ⊕ Fin n) (ZMod p)) (Localization.Away (Jd * f)) := hφ
      exact inferInstanceAs (Algebra.FormallySmooth (MvPolynomial (Fin nB ⊕ Fin n) (ZMod p)) (Localization.Away (Jd * f)))
    · refine (RingHom.FinitePresentation.of_finiteType).1 ?_
      refine RingHom.FiniteType.of_comp_finiteType (f := Int.castRingHom _) ?_
      rw [show (φD : MvPolynomial (Fin nB ⊕ Fin n) (ZMod p) →+* Localization.Away (Jd * f)).comp (Int.castRingHom _) =
        Int.castRingHom _ from RingHom.ext_int _ _]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.intCast_finiteType_localization tb h1 (Jd * f)
  rw [heq]
  exact RingHom.Smooth.comp (RingHom.Smooth.comp (RingHom.Smooth.of_bijective _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.toMvPolynomial_bijective) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.rename_inr_smooth) hφs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.SmoothCoordinateChange
