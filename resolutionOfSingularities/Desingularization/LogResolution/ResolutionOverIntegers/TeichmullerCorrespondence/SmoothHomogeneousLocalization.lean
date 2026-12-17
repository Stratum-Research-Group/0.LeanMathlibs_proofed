import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

noncomputable def jacobianMinor {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → MvPolynomial (Fin r ⊕ Fin N) Λ)
    (σ : Fin c → Fin N) : MvPolynomial (Fin r ⊕ Fin N) Λ :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.pderiv (Sum.inr (σ j)) (f i))

noncomputable def monomialX {Λ : Type u} [CommRing Λ] {r N : ℕ} (α : Fin r → ℕ) : MvPolynomial (Fin r ⊕ Fin N) Λ :=
  ∏ i, MvPolynomial.X (Sum.inl i) ^ α i

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
