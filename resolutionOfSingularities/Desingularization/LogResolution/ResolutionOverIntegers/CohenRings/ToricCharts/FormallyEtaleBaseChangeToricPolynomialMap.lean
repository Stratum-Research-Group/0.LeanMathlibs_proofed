import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BaseChangeSquare
universe w
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricCompletedBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem addMonoidAlgebra_ringHom_ext {G : Type*} [AddMonoid G] {X : Type*} [CommRing X] (u v : AddMonoidAlgebra ULiftInt.{w} G →+* X)
    (h : ∀ g : G, u (AddMonoidAlgebra.single g 1) = v (AddMonoidAlgebra.single g 1)) : u = v :=
  AddMonoidAlgebra.ringHom_ext (fun z => RingHom.congr_fun
    (ToricPolynomialReduction.uLiftInt_ringHom_ext (u.comp AddMonoidAlgebra.singleZeroRingHom) (v.comp AddMonoidAlgebra.singleZeroRingHom)) z) h

section
variable {p r r' c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w} [CommRing S]
  [Algebra (AddMonoidAlgebra ULiftInt.{w} Q) S] [Algebra (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q')]

theorem natCast_toricPolynomialRing_eq_zero (N : ℕ) : ((N : ℕ) : ToricPolynomialRing (ZMod N) Q c) = 0 := by
  rw [← map_natCast (algebraMap (ZMod N) (ToricPolynomialRing (ZMod N) Q c)), ZMod.natCast_self, map_zero]

theorem baseChangeToricPolynomialMap_flat_formallyEtale_closure (T : ToricFPair p Q c S) (f : Q →+ Q')
    (hS : ∀ q : Q, algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S (AddMonoidAlgebra.single q 1) = T.χ (Multiplicative.ofAdd q))
    (hK : ∀ q : Q, algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q') (AddMonoidAlgebra.single q 1) =
      AddMonoidAlgebra.single (f q) 1)
    (n N : ℕ) (hN : p ^ n = N) (φ : ToricPolynomialRing (ZMod N) Q c →+* S ⧸ Ideal.span {((N : ℕ) : S)})
    (hφ : IsToricPolynomialCompatible Q c N T.χ T.y φ) :
    (φ.Flat → (baseChangeToricPolynomialMap (Q' := Q') T N).Flat) ∧ (φ.FormallyEtale → (baseChangeToricPolynomialMap (Q' := Q') T N).FormallyEtale) ∧
      ∀ z : CompletedBaseChange p Q Q' S ⧸ Ideal.span {((N : ℕ) : CompletedBaseChange p Q Q' S)},
        z ∈ AddSubmonoid.closure (Set.range fun ab : ToricPolynomialRing (ZMod N) Q' c × (S ⧸ Ideal.span {((N : ℕ) : S)}) =>
          baseChangeToricPolynomialMap T N ab.1 * quotientNatCastIncludeRight p Q Q' S N ab.2) := by
  let κ' : AddMonoidAlgebra ULiftInt.{w} Q' →+* ToricPolynomialRing (ZMod N) Q' c := (ToricPolynomialReduction.reduceModNat (Q := Q') (c := c) N).comp MvPolynomial.C
  have hκ : ∀ q : Q', κ' (AddMonoidAlgebra.single q 1) = toricMonomial (ZMod N) Q' c q := fun q => ToricPolynomialReduction.reduceModNat_toricMonomial N q
  have hrk : (baseChangeToQuotientPow (p := p) (Q := Q) (Q' := Q') (S := S) n N hN).comp Algebra.TensorProduct.includeLeftRingHom =
      (baseChangeToricPolynomialMap T N).comp κ' := by
    refine addMonoidAlgebra_ringHom_ext _ _ (fun q => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, hκ, baseChangeToricPolynomialMap_toricMonomial, Algebra.TensorProduct.includeLeftRingHom_apply, baseChangeToQuotientPow_apply]
  refine flat_formallyEtale_and_mem_closure_of_baseChange_square N (toricPolynomialMapDomain Q' f N) φ (baseChangeToricPolynomialMap T N) (quotientNatCastIncludeRight p Q Q' S N) κ'
    (baseChangeToQuotientPow (p := p) (Q := Q) (Q' := Q') (S := S) n N hN) (natCast_toricPolynomialRing_eq_zero N)
    (fun z => baseChangeToQuotientPow_surjective n N hN z) (mem_span_natCast_of_baseChangeToQuotientPow_eq_zero n N hN) (fun s => quotientNatCastIncludeRight_mk N s) (quotientNatCastIncludeRight_comp_eq T f hS hK N φ hφ)
    ?_ ?_ ?_
  · intro a
    exact RingHom.congr_fun hrk a
  · letI := (toricPolynomialMapDomain (c := c) Q' f N).toAlgebra
    letI := φ.toAlgebra
    intro k
    have h : ((Algebra.TensorProduct.includeLeftRingHom (R := ToricPolynomialRing (ZMod N) Q c)
        (B := S ⧸ Ideal.span {((N : ℕ) : S)})).comp κ').comp
        (algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q')) =
        ((Algebra.TensorProduct.includeRight (R := ToricPolynomialRing (ZMod N) Q c) (A := ToricPolynomialRing (ZMod N) Q' c)).toRingHom.comp
          (Ideal.Quotient.mk _)).comp (algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S) := by
      refine addMonoidAlgebra_ringHom_ext _ _ (fun q => ?_)
      rw [RingHom.comp_apply, RingHom.comp_apply, hK q, hκ, ← toricPolynomialMapDomain_toricMonomial, RingHom.comp_apply, RingHom.comp_apply, hS q,
        ← hφ.1 q, Algebra.TensorProduct.includeLeftRingHom_apply]
      have := algebraMap_tmul_eq_one_tmul_mul (B := ToricPolynomialRing (ZMod N) Q' c) (C := S ⧸ Ideal.span {((N : ℕ) : S)}) (toricMonomial (ZMod N) Q c q) 1
      rw [mul_one] at this
      exact this
    exact RingHom.congr_fun h k
  · intro u v h1 h2
    refine ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext N u v (fun q => ?_) (fun i => ?_)
    · rw [← hκ]; exact RingHom.congr_fun h1 _
    · rw [← toricPolynomialMapDomain_X (c := c) (Q' := Q') f N i]; exact RingHom.congr_fun h2 _

end

end ToricCompletedBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
