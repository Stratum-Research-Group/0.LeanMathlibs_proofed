import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonoidAlgebraAugmentation
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FlatToricModelOfRegularQuotient
open IsLocalRing RingTheory.Sequence Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable (κ : Type w) [Field κ] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))

theorem isRegularLocalRing_closedFiber (hs : IsSharp Q) {n : ℕ} (z : Ideal (MvPolynomial (Fin n) (AddMonoidAlgebra κ Q))) [z.IsPrime]
    (hz : (nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q)).map
      (algebraMap (AddMonoidAlgebra κ Q) (MvPolynomial (Fin n) (AddMonoidAlgebra κ Q))) ≤ z) :
    IsRegularLocalRing (Localization.AtPrime z ⧸ ((nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q)).map
      (algebraMap (AddMonoidAlgebra κ Q) (MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)))).map
      (algebraMap (MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)) (Localization.AtPrime z))) := by
  set K := AddMonoidAlgebra κ Q
  set T := MvPolynomial (Fin n) K
  set aaT := (nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q)).map (algebraMap K T) with haaT
  let φ : T →+* MvPolynomial (Fin n) κ := MvPolynomial.map (augmentation κ Q hs).toRingHom
  have hφ : Function.Surjective φ := MvPolynomial.map_surjective _ (augmentation_surjective κ Q hs)
  have hker : aaT = RingHom.ker φ := by
    rw [haaT, MvPolynomial.ker_map, ker_augmentation, MvPolynomial.algebraMap_eq]
  let e1 : T ⧸ aaT ≃+* MvPolynomial (Fin n) κ :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have : IsRegularRing (T ⧸ aaT) := IsRegularRing.of_ringEquiv e1.symm
  have hz' : (z.map (Ideal.Quotient.mk aaT)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hz)
  set z' := z.map (Ideal.Quotient.mk aaT)
  have hcomap : z'.comap (Ideal.Quotient.mk aaT) = z := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]; exact sup_eq_left.mpr hz
  have hsub : Algebra.algebraMapSubmonoid (T ⧸ aaT) z.primeCompl = z'.primeCompl := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩ h
      exact ht (by rw [← hcomap]; exact h)
    · intro hx
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨t, fun ht => hx (Ideal.mem_map_of_mem _ ht), rfl⟩
  have hloc : IsLocalization z'.primeCompl
      (Localization.AtPrime z ⧸ aaT.map (algebraMap T (Localization.AtPrime z))) := by
    rw [← hsub]; infer_instance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv z'.primeCompl (Localization.AtPrime z') _).toRingEquiv

end

section
variable {M : Type*} [AddCommMonoid M]

theorem nonzeroMonomialIdeal_le_maximalIdeal {A' B : Type*} [CommRing A'] [IsLocalRing A'] [CommRing B] [IsLocalRing B] (φ : A' →+* B)
    (χ' : Multiplicative M →* A') (h : ∀ q : M, q ≠ 0 → φ (χ' (Multiplicative.ofAdd q)) ∈ maximalIdeal B) :
    nonzeroMonomialIdeal χ' ≤ maximalIdeal A' := by
  rw [nonzeroMonomialIdeal, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal _).mp (h q hq) (hu.map φ)

theorem injective_to_quotient_span_monomial {O A' : Type w} [CommRing O] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] {M : Type*}
    [AddCancelCommMonoid M] [AddMonoid.FG M] (χ : Multiplicative M →* O) (lam : M →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0)
    (α : M) (hgr : IsGradedInjectiveOn χ lam Set.univ) (J : Ideal O) (hJ : J = Ideal.span {χ (Multiplicative.ofAdd α)})
    (χ' : Multiplicative M →* A') (hα : χ' (Multiplicative.ofAdd α) = 0) (haa : nonzeroMonomialIdeal χ' ≤ maximalIdeal A')
    (φ : A' →+* O ⧸ J) (hcomp : φ.toMonoidHom.comp χ' = (Ideal.Quotient.mk J).toMonoidHom.comp χ)
    (hbar : ∀ a, φ a ∈ nonzeroMonomialIdeal ((Ideal.Quotient.mk J).toMonoidHom.comp χ) → a ∈ nonzeroMonomialIdeal χ') : Function.Injective φ := by
  subst hJ; exact injective_of_isGradedInjectiveOn χ lam hlam α hgr χ' hα haa φ hcomp hbar

theorem injective_to_quotient_span_monomial_of_lattice {O A' : Type w} [CommRing O] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} [AddMonoid.FG Q] (χ : Multiplicative Q →* O) (lam : Q →+ ℕ)
    (hlam : ∀ q, lam q = 0 → q = 0)
    (α : Q) (hgr : IsGradedInjectiveOn χ lam Set.univ) (J : Ideal O) (hJ : J = Ideal.span {χ (Multiplicative.ofAdd α)})
    (χ' : Multiplicative Q →* A') (hα : χ' (Multiplicative.ofAdd α) = 0) (haa : nonzeroMonomialIdeal χ' ≤ maximalIdeal A')
    (φ : A' →+* O ⧸ J) (hcomp : φ.toMonoidHom.comp χ' = (Ideal.Quotient.mk J).toMonoidHom.comp χ)
    (hbar : ∀ a, φ a ∈ nonzeroMonomialIdeal ((Ideal.Quotient.mk J).toMonoidHom.comp χ) → a ∈ nonzeroMonomialIdeal χ') : Function.Injective φ := by
  let _ : AddCancelCommMonoid Q :=
    { (inferInstance : AddCommMonoid Q) with
      add_left_cancel := fun a b c h => Subtype.ext (add_left_cancel (congrArg Subtype.val h : (a : Fin r → ℤ) + b = a + c)) }
  exact injective_to_quotient_span_monomial χ lam hlam α hgr J hJ χ' hα haa φ hcomp hbar

end

end FlatToricModelOfRegularQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
