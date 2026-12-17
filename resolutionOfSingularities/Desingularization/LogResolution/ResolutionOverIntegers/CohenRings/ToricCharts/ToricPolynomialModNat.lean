import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceChart
import Mathlib.RingTheory.TensorProduct.Quotient
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricPolynomialReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem uLiftInt_ringHom_ext {X : Type*} [Ring X] (f g : ULiftInt.{w} →+* X) : f = g := by
  have h : f.comp (ULift.ringEquiv.{0, w} (R := ℤ)).symm.toRingHom =
      g.comp (ULift.ringEquiv.{0, w} (R := ℤ)).symm.toRingHom := Subsingleton.elim _ _
  ext x
  obtain ⟨n⟩ := x
  exact RingHom.congr_fun h n

theorem toricPolynomialRing_ringHom_ext {X : Type*} [CommRing X] (f g : ToricPolynomialRing ULiftInt.{w} Q c →+* X)
    (hq : ∀ q : Q, f (toricMonomial ULiftInt Q c q) = g (toricMonomial ULiftInt Q c q))
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) hX
  have : f.comp MvPolynomial.C = g.comp MvPolynomial.C := by
    refine AddMonoidAlgebra.ringHom_ext (fun x => ?_) (fun q => ?_)
    · have := RingHom.congr_fun (uLiftInt_ringHom_ext ((f.comp MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom)
        ((g.comp MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom)) x
      simpa using this
    · simpa [toricMonomial] using hq q
  exact RingHom.congr_fun this a

noncomputable def reduceModNat (N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c →+* ToricPolynomialRing (ZMod N) Q c :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (AddMonoidAlgebra.liftNCRingHom
    (AddMonoidAlgebra.singleZeroRingHom.comp ((Int.castRingHom (ZMod N)).comp (ULift.ringEquiv.{0, w} (R := ℤ)).toRingHom))
    (AddMonoidAlgebra.of (ZMod N) Q) (fun _ _ => Commute.all _ _))) MvPolynomial.X

theorem reduceModNat_toricMonomial (N : ℕ) (q : Q) : reduceModNat.{w} (c := c) N (toricMonomial ULiftInt Q c q) = toricMonomial (ZMod N) Q c q := by
  simp [reduceModNat, toricMonomial]

theorem reduceModNat_X (N : ℕ) (i : Fin c) : reduceModNat.{w} (Q := Q) N (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [reduceModNat]

theorem natCast_quotient_span_natCast_eq_zero (N : ℕ) : ((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c ⧸ Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

noncomputable def zmodToQuotientNatCast (N : ℕ) : ToricPolynomialRing (ZMod N) Q c →+* ToricPolynomialRing ULiftInt.{w} Q c ⧸ Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)} :=
  ToricPolynomialNilpotentLift.zmodToricPolynomialLift N (natCast_quotient_span_natCast_eq_zero N)
    (((Ideal.Quotient.mk _).comp MvPolynomial.C : AddMonoidAlgebra ULiftInt.{w} Q →+* _).toMonoidHom.comp
      (AddMonoidAlgebra.of ULiftInt.{w} Q)) (fun i => Ideal.Quotient.mk _ (MvPolynomial.X i))

theorem zmodToQuotientNatCast_toricMonomial (N : ℕ) (q : Q) :
    zmodToQuotientNatCast.{w} (c := c) N (toricMonomial (ZMod N) Q c q) = Ideal.Quotient.mk _ (toricMonomial ULiftInt Q c q) := by
  rw [zmodToQuotientNatCast, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_toricMonomial]
  rfl

theorem zmodToQuotientNatCast_X (N : ℕ) (i : Fin c) : zmodToQuotientNatCast.{w} (Q := Q) N (MvPolynomial.X i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  rw [zmodToQuotientNatCast, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_X]

noncomputable def quotientNatCastEquivZMod (N : ℕ) : (ToricPolynomialRing ULiftInt.{w} Q c ⧸ Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)}) ≃+* ToricPolynomialRing (ZMod N) Q c :=
  RingEquiv.ofRingHom (Ideal.Quotient.lift _ (reduceModNat N) (ToricPolynomialNilpotentLift.map_eq_zero_of_mem_span_natCast N _ (by
    rw [← map_natCast (algebraMap (ZMod N) (ToricPolynomialRing (ZMod N) Q c)), ZMod.natCast_self, map_zero]))) (zmodToQuotientNatCast N)
    (ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext _ _ _ (fun q => by simp [zmodToQuotientNatCast_toricMonomial, reduceModNat_toricMonomial]) (fun i => by simp [zmodToQuotientNatCast_X, reduceModNat_X]))
    (Ideal.Quotient.ringHom_ext (toricPolynomialRing_ringHom_ext _ _ (fun q => by simp [zmodToQuotientNatCast_toricMonomial, reduceModNat_toricMonomial])
      (fun i => by simp [zmodToQuotientNatCast_X, reduceModNat_X])))

theorem quotientNatCastEquivZMod_mk_toricMonomial (N : ℕ) (q : Q) : quotientNatCastEquivZMod.{w} (c := c) N (Ideal.Quotient.mk _ (toricMonomial ULiftInt Q c q)) = toricMonomial (ZMod N) Q c q := by
  simp [quotientNatCastEquivZMod, reduceModNat_toricMonomial]

theorem quotientNatCastEquivZMod_mk_X (N : ℕ) (i : Fin c) : quotientNatCastEquivZMod.{w} (Q := Q) N (Ideal.Quotient.mk _ (MvPolynomial.X i)) = MvPolynomial.X i := by
  simp [quotientNatCastEquivZMod, reduceModNat_X]

variable {p : ℕ} {S : Type w} [CommRing S]

noncomputable def toricPolynomialEval (T : ToricFPair p Q c S) : ToricPolynomialRing ULiftInt.{w} Q c →+* S :=
  letI := algebraMonoidAlgebra T
  MvPolynomial.eval₂Hom (algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S) T.y

theorem toricPolynomialEval_toricMonomial (T : ToricFPair p Q c S) (q : Q) : toricPolynomialEval T (toricMonomial ULiftInt Q c q) = T.χ (Multiplicative.ofAdd q) := by
  letI : Algebra ULiftInt.{w} S := ((Int.castRingHom S).comp (ULift.ringEquiv.{0, w}).toRingHom).toAlgebra
  simp only [toricPolynomialEval, toricMonomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  unfold algebraMonoidAlgebra
  simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def, map_one, one_mul]

theorem toricPolynomialEval_X (T : ToricFPair p Q c S) (i : Fin c) : toricPolynomialEval T (MvPolynomial.X i) = T.y i := by
  simp [toricPolynomialEval]

theorem flat_iff_flat_quotientNatCast (T : ToricFPair p Q c S) (N : ℕ) (φ : ToricPolynomialRing (ZMod N) Q c →+* S ⧸ Ideal.span {((N : ℕ) : S)})
    (hc : IsToricPolynomialCompatible Q c N T.χ T.y φ) :
    letI := (toricPolynomialEval T).toAlgebra
    φ.Flat ↔ Module.Flat (ToricPolynomialRing ULiftInt.{w} Q c ⧸ Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)})
      (S ⧸ (Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)}).map (algebraMap (ToricPolynomialRing ULiftInt.{w} Q c) S)) := by
  letI := (toricPolynomialEval T).toAlgebra
  have hI : (Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)}).map (algebraMap (ToricPolynomialRing ULiftInt.{w} Q c) S) =
      Ideal.span {((N : ℕ) : S)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e2 := Ideal.quotEquivOfEq hI
  have key : e2.toRingHom.comp (algebraMap (ToricPolynomialRing ULiftInt.{w} Q c ⧸ Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)})
      (S ⧸ (Ideal.span {((N : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c)}).map (algebraMap (ToricPolynomialRing ULiftInt.{w} Q c) S))) =
      φ.comp (quotientNatCastEquivZMod.{w} (Q := Q) (c := c) N).toRingHom := by
    refine Ideal.Quotient.ringHom_ext (toricPolynomialRing_ringHom_ext _ _ (fun q => ?_) (fun i => ?_))
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.coe_toRingHom, quotientNatCastEquivZMod_mk_toricMonomial, hc.1 q, e2, Ideal.quotEquivOfEq_mk,
        Ideal.Quotient.algebraMap_quotient_map_quotient, RingHom.algebraMap_toAlgebra, toricPolynomialEval_toricMonomial]
      show Ideal.quotEquivOfEq hI (Ideal.Quotient.mk _ (toricPolynomialEval T (toricMonomial ULiftInt Q c q))) = _
      rw [Ideal.quotEquivOfEq_mk, toricPolynomialEval_toricMonomial]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.coe_toRingHom, quotientNatCastEquivZMod_mk_X, hc.2 i, e2, Ideal.quotEquivOfEq_mk,
        Ideal.Quotient.algebraMap_quotient_map_quotient, RingHom.algebraMap_toAlgebra, toricPolynomialEval_X]
      show Ideal.quotEquivOfEq hI (Ideal.Quotient.mk _ (toricPolynomialEval T (MvPolynomial.X i))) = _
      rw [Ideal.quotEquivOfEq_mk, toricPolynomialEval_X]
  rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left (g := e2.toRingHom) e2.bijective, key]
  have hb : Function.Bijective (quotientNatCastEquivZMod.{w} (Q := Q) (c := c) N).toRingHom := (quotientNatCastEquivZMod.{w} (Q := Q) (c := c) N).bijective
  exact (RingHom.Flat.comp_iff_of_bijective_right (f := φ) hb).symm

theorem isSMulRegular_natCast_uLiftInt {p : ℕ} (hp : p ≠ 0) : IsSMulRegular ULiftInt.{w} ((p : ℕ) : ULiftInt.{w}) := by
  intro a b h
  have h' : (p : ℤ) * a.down = (p : ℤ) * b.down := by simpa using congrArg ULift.down h
  exact ULift.ext (mul_left_cancel₀ (by exact_mod_cast hp) h')

theorem flat_toricPolynomialRing (hL : FlatOfFlatModRegularElement.{w}) (hp : p ≠ 0) (T : ToricFPair p Q c S) :
    letI := (toricPolynomialEval T).toAlgebra
    Module.Flat (ToricPolynomialRing ULiftInt.{w} Q c) S := by
  letI := (toricPolynomialEval T).toAlgebra
  haveI : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr T.toric.1
  haveI : IsNoetherianRing ULiftInt.{w} := isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv.{0, w} (R := ℤ)).symm
  haveI : IsNoetherianRing (AddMonoidAlgebra ULiftInt.{w} Q) := Algebra.FiniteType.isNoetherianRing ULiftInt.{w} _
  haveI := T.noeth
  haveI : Module.Flat ULiftInt.{w} (ToricPolynomialRing ULiftInt.{w} Q c) :=
    Module.Flat.trans ULiftInt.{w} (AddMonoidAlgebra ULiftInt.{w} Q) (ToricPolynomialRing ULiftInt.{w} Q c)
  refine hL _ S ((p : ℕ) : ToricPolynomialRing ULiftInt.{w} Q c) ?_ ?_ ?_ ?_
  · have := IsSMulRegular.of_flat (S := ToricPolynomialRing ULiftInt.{w} Q c) (isSMulRegular_natCast_uLiftInt.{w} hp)
    rwa [map_natCast] at this
  · rw [map_natCast]
    intro a b h
    have h' : (p : S) * (a - b) = 0 := by
      rw [mul_sub]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (T.ptf _ h')
  · rw [map_natCast]
    haveI := T.complete
    exact IsAdicComplete.le_jacobson_bot (Ideal.span {((p : ℕ) : S)}) (Ideal.mem_span_singleton_self _)
  · obtain ⟨φ, hc, hfl⟩ := T.flat1
    exact (flat_iff_flat_quotientNatCast T p φ hc).mp hfl

end ToricPolynomialReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPolynomialReduction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : ℕ} {S : Type w} [CommRing S]

theorem toricFPair_flat_monoidAlgebra (hL : FlatOfFlatModRegularElement.{w}) (hp : p ≠ 0) (T : ToricFPair p Q c S) :
    letI := algebraMonoidAlgebra T
    Module.Flat (AddMonoidAlgebra ULiftInt.{w} Q) S := by
  letI := algebraMonoidAlgebra T
  letI := (toricPolynomialEval T).toAlgebra
  haveI : IsScalarTower (AddMonoidAlgebra ULiftInt.{w} Q) (ToricPolynomialRing ULiftInt.{w} Q c) S :=
    IsScalarTower.of_algebraMap_eq fun a => by
      show _ = toricPolynomialEval T (MvPolynomial.C a)
      simp [toricPolynomialEval]
  haveI := flat_toricPolynomialRing hL hp T
  exact Module.Flat.trans (AddMonoidAlgebra ULiftInt.{w} Q) (ToricPolynomialRing ULiftInt.{w} Q c) S

theorem toricFPairFlatOverMonoidAlgebra (hL : FlatOfFlatModRegularElement.{w}) : ToricFPairFlatOverMonoidAlgebra.{w} p := by
  intro r c Q S _ T
  rcases eq_or_ne p 0 with rfl | hp
  · haveI : Subsingleton S := ⟨fun a b => by rw [T.ptf a (by simp), T.ptf b (by simp)]⟩
    letI := algebraMonoidAlgebra T
    infer_instance
  · exact toricFPair_flat_monoidAlgebra hL hp T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
