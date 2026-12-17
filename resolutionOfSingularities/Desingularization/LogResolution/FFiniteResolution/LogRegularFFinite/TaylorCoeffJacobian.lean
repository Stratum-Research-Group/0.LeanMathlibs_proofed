import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

noncomputable def coeffDeriv {σ k : Type*} [CommRing k] (δ : Derivation ℤ k k) (g : MvPolynomial σ k) :
    MvPolynomial σ k :=
  ∑ d ∈ g.support, MvPolynomial.monomial d (δ (g.coeff d))

noncomputable def jacobianAt {k K : Type*} [Field k] [Field K] [Algebra k K] {q e ρ : ℕ} (δ : Fin e → Derivation ℤ k k)
    (θ : Fin q → K) (h : Fin ρ → MvPolynomial (Fin q) k) : Matrix (Fin ρ) (Fin q ⊕ Fin e) K :=
  fun r c => match c with
    | Sum.inl i => MvPolynomial.aeval θ (MvPolynomial.pderiv i (h r))
    | Sum.inr m => MvPolynomial.aeval θ (coeffDeriv (δ m) (h r))

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
