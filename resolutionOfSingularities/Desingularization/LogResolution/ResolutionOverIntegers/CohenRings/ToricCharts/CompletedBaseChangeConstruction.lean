import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FrobeniusSpan
universe w
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricCompletedBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {p r r' c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w} [CommRing S]
  [Algebra (AddMonoidAlgebra ULiftInt.{w} Q) S] [Algebra (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q')]

variable (p Q Q' S) in
abbrev BaseChange : Type w := AddMonoidAlgebra ULiftInt.{w} Q' ⊗[AddMonoidAlgebra ULiftInt.{w} Q] S

variable (p Q Q' S) in
abbrev CompletedBaseChange : Type w := AdicCompletion (Ideal.span {((p : ℕ) : BaseChange Q Q' S)}) (BaseChange Q Q' S)

theorem span_pow_natCast_eq_span_natCast (n N : ℕ) (hN : p ^ n = N) :
    Ideal.span {(algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) ((p : ℕ) : BaseChange Q Q' S)) ^ n} =
      Ideal.span {((N : ℕ) : CompletedBaseChange p Q Q' S)} := by
  rw [map_natCast, ← hN, Nat.cast_pow]

noncomputable def baseChangeToQuotientPow (n N : ℕ) (hN : p ^ n = N) : BaseChange Q Q' S →+* CompletedBaseChange p Q Q' S ⧸ Ideal.span {((N : ℕ) : CompletedBaseChange p Q Q' S)} :=
  (Ideal.quotEquivOfEq (span_pow_natCast_eq_span_natCast n N hN)).toRingHom.comp (toAdicCompletionQuotPow _ n)

theorem baseChangeToQuotientPow_apply (n N : ℕ) (hN : p ^ n = N) (x : BaseChange Q Q' S) :
    baseChangeToQuotientPow n N hN x = Ideal.Quotient.mk _ (algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) x) := rfl

theorem baseChangeToQuotientPow_surjective (n N : ℕ) (hN : p ^ n = N) (z : CompletedBaseChange p Q Q' S ⧸ Ideal.span {((N : ℕ) : CompletedBaseChange p Q Q' S)}) :
    ∃ x : BaseChange Q Q' S, baseChangeToQuotientPow n N hN x = z :=
  (Ideal.quotEquivOfEq (span_pow_natCast_eq_span_natCast (p := p) (Q := Q) (Q' := Q') (S := S) n N hN)).surjective.comp
    (toAdicCompletionQuotPow_surjective ((p : ℕ) : BaseChange Q Q' S) n) z

theorem mem_span_natCast_of_baseChangeToQuotientPow_eq_zero (n N : ℕ) (hN : p ^ n = N) (x : BaseChange Q Q' S) (h : baseChangeToQuotientPow n N hN x = 0) :
    x ∈ Ideal.span {((N : ℕ) : BaseChange Q Q' S)} := by
  have h1 : toAdicCompletionQuotPow ((p : ℕ) : BaseChange Q Q' S) n x = 0 := by
    have := congrArg (Ideal.quotEquivOfEq (span_pow_natCast_eq_span_natCast (p := p) (Q := Q) (Q' := Q') (S := S) n N hN)).symm h
    simpa [baseChangeToQuotientPow] using this
  have h2 := mem_span_pow_of_toAdicCompletionQuotPow_eq_zero _ n x h1
  rwa [← Nat.cast_pow, hN] at h2

theorem natCast_quotient_span_eq_zero {X : Type*} [CommRing X] (N : ℕ) : ((N : ℕ) : X ⧸ Ideal.span {((N : ℕ) : X)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

variable (p Q Q' S) in
noncomputable def baseChangeChart : Multiplicative Q' →* CompletedBaseChange p Q Q' S :=
  (algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S)).toMonoidHom.comp
    ((Algebra.TensorProduct.includeLeftRingHom (R := AddMonoidAlgebra ULiftInt.{w} Q)).toMonoidHom.comp
      (AddMonoidAlgebra.of ULiftInt.{w} Q'))

theorem baseChangeChart_apply (q : Q') : baseChangeChart p Q Q' S (Multiplicative.ofAdd q) =
    algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) (AddMonoidAlgebra.single q 1 ⊗ₜ 1) := rfl

noncomputable def baseChangeParameters (T : ToricFPair p Q c S) (i : Fin c) : CompletedBaseChange p Q Q' S :=
  algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) (1 ⊗ₜ T.y i)

noncomputable def baseChangeToricPolynomialMap (T : ToricFPair p Q c S) (N : ℕ) :
    ToricPolynomialRing (ZMod N) Q' c →+* CompletedBaseChange p Q Q' S ⧸ Ideal.span {((N : ℕ) : CompletedBaseChange p Q Q' S)} :=
  ToricPolynomialNilpotentLift.zmodToricPolynomialLift N (natCast_quotient_span_eq_zero N) ((Ideal.Quotient.mk _).toMonoidHom.comp (baseChangeChart p Q Q' S))
    (fun i => Ideal.Quotient.mk _ (baseChangeParameters (Q' := Q') T i))

theorem baseChangeToricPolynomialMap_toricMonomial (T : ToricFPair p Q c S) (N : ℕ) (q : Q') :
    baseChangeToricPolynomialMap (Q' := Q') T N (toricMonomial (ZMod N) Q' c q) =
      Ideal.Quotient.mk _ (algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) (AddMonoidAlgebra.single q 1 ⊗ₜ 1)) := by
  rw [baseChangeToricPolynomialMap, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_toricMonomial]; rfl

theorem baseChangeToricPolynomialMap_X (T : ToricFPair p Q c S) (N : ℕ) (i : Fin c) :
    baseChangeToricPolynomialMap (Q' := Q') T N (MvPolynomial.X i) =
      Ideal.Quotient.mk _ (algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) (1 ⊗ₜ T.y i)) := by
  rw [baseChangeToricPolynomialMap, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_X]; rfl

variable (p Q Q' S) in
noncomputable def quotientNatCastIncludeRight (N : ℕ) : S ⧸ Ideal.span {((N : ℕ) : S)} →+* CompletedBaseChange p Q Q' S ⧸ Ideal.span {((N : ℕ) : CompletedBaseChange p Q Q' S)} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp ((algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S)).comp
    (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ULiftInt.{w} Q) (A := AddMonoidAlgebra ULiftInt.{w} Q')).toRingHom))
    (ToricPolynomialNilpotentLift.map_eq_zero_of_mem_span_natCast N _ (natCast_quotient_span_eq_zero N))

theorem quotientNatCastIncludeRight_mk (N : ℕ) (s : S) : quotientNatCastIncludeRight p Q Q' S N (Ideal.Quotient.mk _ s) =
    Ideal.Quotient.mk _ (algebraMap (BaseChange Q Q' S) (CompletedBaseChange p Q Q' S) (1 ⊗ₜ s)) := rfl

variable (Q') in
noncomputable def toricPolynomialMapDomain (f : Q →+ Q') (N : ℕ) : ToricPolynomialRing (ZMod N) Q c →+* ToricPolynomialRing (ZMod N) Q' c :=
  MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom (ZMod N) f)

theorem toricPolynomialMapDomain_toricMonomial (f : Q →+ Q') (N : ℕ) (q : Q) : toricPolynomialMapDomain (c := c) Q' f N (toricMonomial (ZMod N) Q c q) = toricMonomial (ZMod N) Q' c (f q) := by
  simp [toricPolynomialMapDomain, toricMonomial, MvPolynomial.map_C, AddMonoidAlgebra.mapDomain_single]

theorem toricPolynomialMapDomain_X (f : Q →+ Q') (N : ℕ) (i : Fin c) : toricPolynomialMapDomain (c := c) Q' f N (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [toricPolynomialMapDomain]

theorem algebraMap_tmul_eq_one_tmul_mul {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] (a : A) (b : C) :
    algebraMap A B a ⊗ₜ[A] b = (1 : B) ⊗ₜ (algebraMap A C a * b) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]

theorem quotientNatCastIncludeRight_comp_eq (T : ToricFPair p Q c S) (f : Q →+ Q')
    (hS : ∀ q : Q, algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S (AddMonoidAlgebra.single q 1) = T.χ (Multiplicative.ofAdd q))
    (hK : ∀ q : Q, algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q') (AddMonoidAlgebra.single q 1) =
      AddMonoidAlgebra.single (f q) 1)
    (N : ℕ) (φ : ToricPolynomialRing (ZMod N) Q c →+* S ⧸ Ideal.span {((N : ℕ) : S)}) (hφ : IsToricPolynomialCompatible Q c N T.χ T.y φ) :
    (quotientNatCastIncludeRight p Q Q' S N).comp φ = (baseChangeToricPolynomialMap T N).comp (toricPolynomialMapDomain Q' f N) := by
  refine ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext N _ _ (fun q => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, hφ.1 q, quotientNatCastIncludeRight_mk, toricPolynomialMapDomain_toricMonomial, baseChangeToricPolynomialMap_toricMonomial, ← hK q, algebraMap_tmul_eq_one_tmul_mul, mul_one, hS q]
  · rw [RingHom.comp_apply, RingHom.comp_apply, hφ.2 i, quotientNatCastIncludeRight_mk, toricPolynomialMapDomain_X, baseChangeToricPolynomialMap_X]

end

end ToricCompletedBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
