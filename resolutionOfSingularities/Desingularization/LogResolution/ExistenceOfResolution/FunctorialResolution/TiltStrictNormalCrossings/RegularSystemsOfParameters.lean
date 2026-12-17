import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ExtendToMaximalIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularSystemOfParametersPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.PrimeSpanHeight.CoordinateImageSpan
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.RegularSystemsOfParameters
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.uliftZMod_ringHom_ext {T : Type*} [Semiring T] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* T) : f = g := by
  have h : f.comp (ULift.ringEquiv.symm.toRingHom : ZMod p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) =
      g.comp ULift.ringEquiv.symm.toRingHom := Subsingleton.elim _ _
  ext x
  exact congrArg (fun φ : ZMod p →+* T => φ x.down) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.intCast_p_eq_zero : (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n)) (p : ℤ) = 0 :=
  (Int.cast_natCast (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) p).trans _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_modP

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.uliftZModToModP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n :=
  ((Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.intCast_p_eq_zero, mul_zero])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom).comp
    (ULift.ringEquiv.toRingHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* ZMod p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.natCast_p_eq_zero_polynomial : ((p : ℕ) : MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) = 0 := by
  rw [← map_natCast (MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p))]
  have : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) = 0 := by
    apply ULift.down_injective
    simp
  rw [this, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP : MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n :=
  eval₂Hom _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.uliftZModToModP (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.natCast_p_eq_zero_polynomial (fun i => X i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP_comp_modPToPolynomial : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial = RingHom.id _ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext
  intro i
  simp only [RingHom.comp_apply, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP, eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP, coe_eval₂Hom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial_comp_polynomialToModP : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial.{u} (p := p) (n := n)).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    exact congrArg (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) => φ a)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.uliftZMod_ringHom_ext ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP).comp C) ((RingHom.id _).comp C))
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP, coe_eval₂Hom, eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.bijective_polynomialToModP : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)) := by
  refine ⟨fun a b h => ?_, fun a => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial a, ?_⟩⟩
  · have := congrArg _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial h
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.modPToPolynomial_comp_polynomialToModP.{u} (p := p) (n := n)
    rwa [← RingHom.comp_apply, e, ← RingHom.comp_apply, e] at this
  · rw [← RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP_comp_modPToPolynomial, RingHom.id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.smooth_polynomialToModP_comp_C : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)).comp C).Smooth := by
  have : Algebra.Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) := ⟨inferInstance, inferInstance⟩
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.2 this) (RingHom.Smooth.of_bijective _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.bijective_polynomialToModP)

variable {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isRegularLocalRing_stalk (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S) :
    IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S).presheaf.stalk x) := by
  have hs : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)).comp MvPolynomial.C)).Smooth :=
    RingHom.Smooth.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.smooth_polynomialToModP_comp_C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_smooth C tb)
  let f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) :=
    Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)).comp MvPolynomial.C)))
  have : Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact hs
  exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth f x

end

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.chartCoordHom_reduceModP_X (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (m : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X m)) = Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord m) := rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.trivSqZeroExtFstHom (κ : Type u) [CommRing κ] : TrivSqZeroExt κ κ →+* κ where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := rfl
  map_add' := TrivSqZeroExt.fst_add

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ker_trivSqZeroExtFstHom_sq (κ : Type u) [CommRing κ] : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.trivSqZeroExtFstHom κ) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [RingHom.mem_ker] at ha hb
  rw [Ideal.mem_bot]
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  ext
  · rw [TrivSqZeroExt.fst_mul, ha, zero_mul]; rfl
  · rw [TrivSqZeroExt.snd_mul, ha, hb, zero_smul, MulOpposite.op_zero, zero_smul, add_zero]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_derivation_dual_to_coord (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)) [P.IsPrime] (l : Fin n) :
    ∃ D : Localization.AtPrime P → ResidueField (Localization.AtPrime P),
      (∀ a b, D (a + b) = D a + D b) ∧
      (∀ a b, D (a * b) = residue _ a * D b + D a * residue _ b) ∧
      ∀ m, D (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord m))) = if m = l then 1 else 0 := by
  let L := Localization.AtPrime P
  let κ := ResidueField L
  let θL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* L := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) L).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C)
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).toAlgebra
  haveI : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_formallyEtale C
  haveI : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) L := Algebra.FormallyEtale.of_isLocalization P.primeCompl
  haveI : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) L := Algebra.FormallyEtale.comp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) _
  have hpκ : ((p : ℕ) : TrivSqZeroExt κ κ) = 0 := by
    have h1 : ((p : ℕ) : κ) = 0 := by
      rw [← map_natCast (residue L), ← map_natCast (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) L), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_prime_eq_zero, map_zero, map_zero]
    ext
    · rw [TrivSqZeroExt.fst_natCast, h1]; rfl
    · rw [TrivSqZeroExt.snd_natCast]; rfl
  let y : Fin n → TrivSqZeroExt κ κ := fun m =>
    TrivSqZeroExt.inl (residue L (θL (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X m)))) + if m = l then TrivSqZeroExt.inr 1 else 0
  let δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* TrivSqZeroExt κ κ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP hpκ y
  have hδ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.trivSqZeroExtFstHom κ).comp δ = (residue L).comp θL := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext
    intro i
    simp only [RingHom.comp_apply, δ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP, eval₂_X, y]
    change (TrivSqZeroExt.inl _ + _ : TrivSqZeroExt κ κ).fst = _
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl]
    split_ifs <;> simp
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) κ := ((residue L).comp θL).toAlgebra
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (TrivSqZeroExt κ κ) := δ.toAlgebra
  have hf : ∀ a, residue L (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) L a) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) κ a := fun a => by
    rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) L]; rfl
  let f : L →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n] κ := { residue L with commutes' := hf }
  let g : TrivSqZeroExt κ κ →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n] κ :=
    { _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.trivSqZeroExtFstHom κ with commutes' := fun a => congrArg (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* κ => φ a) hδ }
  have hg : Function.Surjective g := fun k => ⟨TrivSqZeroExt.inl k, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : TrivSqZeroExt κ κ →+* κ)) := ⟨2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ker_trivSqZeroExtFstHom_sq κ⟩
  let Φ := Algebra.FormallySmooth.liftOfSurjective f g hg hnil
  have hfst : ∀ a, (Φ a).fst = residue L a := fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply f g hg hnil a
  refine ⟨fun a => (Φ a).snd, fun a b => ?_, fun a b => ?_, fun m => ?_⟩
  · beta_reduce; rw [map_add, TrivSqZeroExt.snd_add]
  · beta_reduce; rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
  · have e : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) L (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord m)) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) L (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X m)) := by
      rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) L]; rfl
    beta_reduce; rw [e, Φ.commutes]
    change (δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X m))).snd = _
    simp only [δ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP, eval₂_X, y, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add]
    split_ifs <;> rfl

end

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isRegularLocalRing_localization (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S := ⟨P, inferInstance⟩
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isRegularLocalRing_stalk C tb x
  have : IsLocalization.AtPrime ((Spec.structureSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).presheaf.stalk x) P :=
    StructureSheaf.IsLocalization.to_stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) x
  let e := IsLocalization.algEquiv P.primeCompl ((Spec.structureSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).presheaf.stalk x)
    (Localization.AtPrime P)
  exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isPartOfRegularSystemOfParameters_localization (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)) [P.IsPrime] {k : ℕ} (ι : Fin k → Fin n)
    (hι : Function.Injective ι) (hmem : ∀ i, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord (ι i)) ∈ P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord (ι i)))) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_iff]
  have hm : ∀ i, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord (ι i))) ∈ maximalIdeal _ := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 (hmem i)
  refine ⟨hm, ?_⟩
  intro c hc j
  obtain ⟨D, hadd, hmul, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_derivation_dual_to_coord C P (ι j)
  have hD0 : D 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  let Dh : Localization.AtPrime P →+ ResidueField (Localization.AtPrime P) :=
    { toFun := D, map_zero' := hD0, map_add' := hadd }
  have hsq : ∀ w ∈ maximalIdeal (Localization.AtPrime P) ^ 2, D w = 0 := by
    intro w hw
    rw [pow_two] at hw
    refine Submodule.mul_induction_on hw (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [hmul, (residue_eq_zero_iff _).2 ha, (residue_eq_zero_iff _).2 hb]; ring
    · rw [hadd, ha, hb, add_zero]
  have h1 := hsq _ hc
  have h2 : D (∑ i, c i * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord (ι i)))) = residue _ (c j) := by
    change Dh _ = _
    rw [map_sum]
    change ∑ i, D _ = _
    simp only [hmul, (residue_eq_zero_iff _).2 (hm _), mul_zero, add_zero, ht, hι.eq_iff, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h2] at h1
  exact (residue_eq_zero_iff _).1 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_prime_separating_coords (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)) [P.IsPrime] (l l' : Fin n)
    (hll : l ≠ l') (hl : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l) ∈ P)
    (hl' : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l') ∈ P) :
    ∃ Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S), Q.IsPrime ∧ Q ≤ P ∧ Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l) ∈ Q ∧
      Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l') ∉ Q := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isRegularLocalRing_localization C tb P
  let ι : Fin 2 → Fin n := ![l, l']
  have hι : Function.Injective ι := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ι, eq_comm]
  have hmem : ∀ i, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord (ι i)) ∈ P := by
    intro i; fin_cases i
    · exact hl
    · exact hl'
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isPartOfRegularSystemOfParameters_localization C P ι hι hmem
  obtain ⟨c, y, -, hspan, hdim⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity.exists_append_span_eq_maximalIdeal _ hx _ subset_rfl
    (Ideal.span_eq (maximalIdeal _))
  set z := Fin.append (fun i => algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord (ι i)))) y with hz
  have hpr := _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image (z := z) hspan hdim {Fin.castAdd c 0}
  have hnm := _root_.Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem (z := z) hspan hdim {Fin.castAdd c 0} (Fin.castAdd c 1)
    (by simp [Fin.ext_iff])
  have hle := _root_.Desingularization.NormalCrossings.CoordinateIdeals.span_image_le_maximalIdeal (z := z) hspan {Fin.castAdd c 0}
  rw [Finset.coe_singleton, Set.image_singleton] at hpr hnm hle
  have h0 : z (Fin.castAdd c 0) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l)) := by
    rw [hz, Fin.append_left]; rfl
  have h1 : z (Fin.castAdd c 1) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l')) := by
    rw [hz, Fin.append_left]; rfl
  refine ⟨(Ideal.span {z (Fin.castAdd c 0)}).comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (Localization.AtPrime P)),
    Ideal.comap_isPrime _ _, ?_, ?_, ?_⟩
  · intro a ha
    have := hle ha
    rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff _ P] at this
  · rw [Ideal.mem_comap, ← h0]; exact Ideal.subset_span rfl
  · rw [Ideal.mem_comap, ← h1]; exact hnm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.RegularSystemsOfParameters
