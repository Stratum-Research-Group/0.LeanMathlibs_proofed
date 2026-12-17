import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.DifferentialsLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.DifferentialsOfQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SpanningDifferentials
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleEvaluationLift
open KaehlerDifferential MvPolynomial

section

variable {Q A L : Type*} [CommRing Q] [CommRing A] [CommRing L] [Algebra Q A] [Algebra A L] [Algebra Q L]
  [IsScalarTower Q A L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_formallyEtale_aeval_lift (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime L q]
    {σ : Type*} [Fintype σ] (ψ : MvPolynomial σ Q →ₐ[Q] A) (hψ : (ψ : MvPolynomial σ Q →+* A).FormallyEtale)
    (J : Ideal A) (hJ : J ≤ q) (f : σ → A)
    (β : MvPolynomial σ Q →ₐ[Q] A ⧸ J) (hβ : (β : MvPolynomial σ Q →+* A ⧸ J).FormallyUnramified)
    (hβX : ∀ i, β (X i) = Ideal.Quotient.mk J (f i)) :
    ∃ y : σ → L, (∀ i, y i - algebraMap A L (f i) ∈ J.map (algebraMap A L)) ∧
      ((aeval y : MvPolynomial σ Q →ₐ[Q] L) : MvPolynomial σ Q →+* L).FormallyEtale := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified_algHom β hβ
  simp only [hβX] at hC
  have hH := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.differential_mem_span_of_span_quotient J f hC
  have hψu : (ψ : MvPolynomial σ Q →+* A).FormallyUnramified := by
    letI := (ψ : MvPolynomial σ Q →+* A).toAlgebra
    haveI : Algebra.FormallyEtale (MvPolynomial σ Q) A := hψ
    exact inferInstanceAs (Algebra.FormallyUnramified (MvPolynomial σ Q) A)
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified_algHom ψ hψu
  obtain ⟨y, hy, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_lift_span_differentials_eq_top (L := L) q (fun i => ψ (X i)) hg J hJ f hH
  refine ⟨y, hy, ?_⟩
  let ψL : MvPolynomial σ Q →ₐ[Q] L := (IsScalarTower.toAlgHom Q A L).comp ψ
  have hloc : (algebraMap A L).FormallyEtale := by
    rw [RingHom.formallyEtale_algebraMap]
    exact Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have hψL : (ψL : MvPolynomial σ Q →+* L).FormallyEtale := RingHom.FormallyEtale.comp hψ hloc
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_of_span_differentials_of_formallyEtale ψL _ hψL (by simpa using hspan)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleEvaluationLift
