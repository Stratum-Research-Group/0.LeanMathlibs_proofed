import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FormallyEtaleBaseChangeToricPolynomialMap
universe w
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricCompletedBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {p r r' c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w} [CommRing S]

noncomputable def monoidAlgebraAlgebraOfHom (f : Q →+ Q') : Algebra (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q') :=
  (AddMonoidAlgebra.mapDomainRingHom ULiftInt.{w} f).toAlgebra

theorem monoidAlgebraAlgebraOfHom_algebraMap_single (f : Q →+ Q') (q : Q) :
    letI := monoidAlgebraAlgebraOfHom.{w} f
    algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q') (AddMonoidAlgebra.single q 1) =
      AddMonoidAlgebra.single (f q) 1 := by
  show AddMonoidAlgebra.mapDomain f (AddMonoidAlgebra.single q 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]

theorem isNoetherianRing_baseChange (T : ToricFPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T
    letI := monoidAlgebraAlgebraOfHom.{w} f
    IsNoetherianRing (BaseChange Q Q' S) := by
  letI := algebraMonoidAlgebra T
  letI := monoidAlgebraAlgebraOfHom.{w} f
  haveI : IsNoetherianRing S := T.noeth
  haveI : AddMonoid.FG Q' := (AddMonoid.fg_iff_addSubmonoid_fg Q').mpr hQ'.1
  haveI : IsScalarTower ULiftInt.{w} (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q') :=
    IsScalarTower.of_algebraMap_eq' (ToricPolynomialReduction.uLiftInt_ringHom_ext _ _)
  haveI : Algebra.FiniteType (AddMonoidAlgebra ULiftInt.{w} Q) (AddMonoidAlgebra ULiftInt.{w} Q') :=
    Algebra.FiniteType.of_restrictScalars_finiteType ULiftInt.{w} _ _
  haveI := Algebra.FiniteType.isNoetherianRing S (S ⊗[AddMonoidAlgebra ULiftInt.{w} Q] AddMonoidAlgebra ULiftInt.{w} Q')
  exact isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm _ S (AddMonoidAlgebra ULiftInt.{w} Q')).toRingEquiv

theorem eq_zero_of_natCast_mul_eq_zero_completedBaseChange (hp : p ≠ 0) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{w} p) (T : ToricFPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T
    letI := monoidAlgebraAlgebraOfHom.{w} f
    ∀ s : CompletedBaseChange p Q Q' S, ((p : ℕ) : CompletedBaseChange p Q Q' S) * s = 0 → s = 0 := by
  letI := algebraMonoidAlgebra T
  letI := monoidAlgebraAlgebraOfHom.{w} f
  haveI := isNoetherianRing_baseChange T hQ' f
  haveI : Module.Flat (AddMonoidAlgebra ULiftInt.{w} Q) S := hToricFPairFlatOverMonoidAlgebra Q S T
  have h1 : IsSMulRegular (AddMonoidAlgebra ULiftInt.{w} Q') ((p : ℕ) : AddMonoidAlgebra ULiftInt.{w} Q') := by
    have := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (R := ULiftInt.{w}) (A := AddMonoidAlgebra ULiftInt.{w} Q') (ToricPolynomialReduction.isSMulRegular_natCast_uLiftInt hp)
    rwa [map_natCast] at this
  have h2 : IsSMulRegular (BaseChange Q Q' S) ((p : ℕ) : BaseChange Q Q' S) := by
    have := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (A := BaseChange Q Q' S) h1
    rwa [map_natCast] at this
  have h3 : IsSMulRegular (CompletedBaseChange p Q Q' S) ((p : ℕ) : CompletedBaseChange p Q Q' S) := by
    have := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (A := CompletedBaseChange p Q Q' S) h2
    rwa [map_natCast] at this
  intro s hs
  exact h3 (show ((p : ℕ) : CompletedBaseChange p Q Q' S) • s = ((p : ℕ) : CompletedBaseChange p Q Q' S) • 0 by rw [smul_eq_mul, hs, smul_zero])

theorem isAdicComplete_completedBaseChange (T : ToricFPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T
    letI := monoidAlgebraAlgebraOfHom.{w} f
    IsAdicComplete (Ideal.span {((p : ℕ) : CompletedBaseChange p Q Q' S)}) (CompletedBaseChange p Q Q' S) := by
  letI := algebraMonoidAlgebra T
  letI := monoidAlgebraAlgebraOfHom.{w} f
  have := AdicCompletion.isAdicComplete_self (Ideal.span {((p : ℕ) : BaseChange Q Q' S)}) (Submodule.fg_span_singleton _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this

theorem isToricPolynomialCompatible_completedBaseChange (T : ToricFPair p Q c S) (f : Q →+ Q') (N : ℕ) :
    letI := algebraMonoidAlgebra T
    letI := monoidAlgebraAlgebraOfHom.{w} f
    IsToricPolynomialCompatible Q' c N (baseChangeChart p Q Q' S) (baseChangeParameters T) (baseChangeToricPolynomialMap T N) := by
  letI := algebraMonoidAlgebra T
  letI := monoidAlgebraAlgebraOfHom.{w} f
  exact ⟨fun q => baseChangeToricPolynomialMap_toricMonomial T N q, fun i => baseChangeToricPolynomialMap_X T N i⟩

theorem frobenius_finite_completedBaseChange (hp : p.Prime) (T : ToricFPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T
    letI := monoidAlgebraAlgebraOfHom.{w} f
    ∃ F : CompletedBaseChange p Q Q' S ⧸ Ideal.span {((p : ℕ) : CompletedBaseChange p Q Q' S)} →+* CompletedBaseChange p Q Q' S ⧸ Ideal.span {((p : ℕ) : CompletedBaseChange p Q Q' S)},
      (∀ x, F x = x ^ p) ∧ F.Finite := by
  letI := algebraMonoidAlgebra T
  letI := monoidAlgebraAlgebraOfHom.{w} f
  obtain ⟨φ, hφ, -⟩ := T.flat1
  have hL := baseChangeToricPolynomialMap_flat_formallyEtale_closure (Q' := Q') T f (FaceRetraction.algebraMonoidAlgebra_single T) (monoidAlgebraAlgebraOfHom_algebraMap_single f) 1 p (pow_one p) φ hφ
  rcases subsingleton_or_nontrivial (CompletedBaseChange p Q Q' S ⧸ Ideal.span {((p : ℕ) : CompletedBaseChange p Q Q' S)}) with h | h
  · exact ⟨RingHom.id _, fun x => Subsingleton.elim _ _, RingHom.Finite.of_surjective _ (fun x => ⟨x, rfl⟩)⟩
  · haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP (CompletedBaseChange p Q Q' S ⧸ Ideal.span {((p : ℕ) : CompletedBaseChange p Q Q' S)}) p :=
      (CharP.charP_iff_prime_eq_zero hp).mpr (natCast_quotient_span_eq_zero p)
    obtain ⟨FA, hFA, hA⟩ := exists_frobenius_finite_toricPolynomialRing hp Q' c hQ'
    obtain ⟨FB, hFB, hB⟩ := T.ffin
    exact ⟨frobenius _ p, fun x => frobenius_def p x, frobenius_finite_of_mem_closure_mul FA hFA hA FB hFB hB (frobenius _ p)
      (fun x => frobenius_def p x) (baseChangeToricPolynomialMap T p) (quotientNatCastIncludeRight p Q Q' S p) hL.2.2⟩

noncomputable def baseChangeToricFPair (hp : p.Prime) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{w} p) (hCN : AdicCompletionNoetherian.{w}) (T : ToricFPair p Q c S)
    (hQ' : IsToric Q') (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T
    letI := monoidAlgebraAlgebraOfHom.{w} f
    ToricFPair p Q' c (CompletedBaseChange p Q Q' S) :=
  letI := algebraMonoidAlgebra T
  letI := monoidAlgebraAlgebraOfHom.{w} f
  haveI := isNoetherianRing_baseChange T hQ' f
  { toric := hQ'
    χ := baseChangeChart p Q Q' S
    y := baseChangeParameters T
    noeth := hCN _ _
    ptf := eq_zero_of_natCast_mul_eq_zero_completedBaseChange hp.ne_zero hToricFPairFlatOverMonoidAlgebra T hQ' f
    complete := isAdicComplete_completedBaseChange T f
    ffin := frobenius_finite_completedBaseChange hp T hQ' f
    flat1 := by
      obtain ⟨φ, hφ, hfl⟩ := T.flat1
      exact ⟨baseChangeToricPolynomialMap T p, isToricPolynomialCompatible_completedBaseChange T f p,
        (baseChangeToricPolynomialMap_flat_formallyEtale_closure (Q' := Q') T f (FaceRetraction.algebraMonoidAlgebra_single T) (monoidAlgebraAlgebraOfHom_algebraMap_single f) 1 p (pow_one p) φ hφ).1 hfl⟩
    fe := fun n hn => by
      obtain ⟨φ, hφ, hfe⟩ := T.fe n hn
      exact ⟨baseChangeToricPolynomialMap T (p ^ n), isToricPolynomialCompatible_completedBaseChange T f (p ^ n),
        (baseChangeToricPolynomialMap_flat_formallyEtale_closure (Q' := Q') T f (FaceRetraction.algebraMonoidAlgebra_single T) (monoidAlgebraAlgebraOfHom_algebraMap_single f) n (p ^ n) rfl φ hφ).2.1 hfe⟩ }

end ToricCompletedBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
