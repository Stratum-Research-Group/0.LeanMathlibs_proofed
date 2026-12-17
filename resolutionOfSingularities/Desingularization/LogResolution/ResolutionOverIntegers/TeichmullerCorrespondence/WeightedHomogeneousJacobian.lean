import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SmoothHomogeneousLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSmoothHomogeneousLocalization
open MvPolynomial DirectSum

section
variable {Λ σ M : Type*} [CommRing Λ] [AddCommGroup M] (w : σ → M)

theorem isWeightedHomogeneous_monomialX {r N : ℕ} (w : Fin r ⊕ Fin N → M) (α : Fin r → ℕ) :
    IsWeightedHomogeneous w (monomialX (Λ := Λ) (N := N) α) (∑ i, α i • w (Sum.inl i)) := by
  unfold monomialX
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (isWeightedHomogeneous_X Λ w _).pow _

theorem isWeightedHomogeneous_natCast_sub_monomialX_mul {r N : ℕ} (w : Fin r ⊕ Fin N → M) (α : Fin r → ℕ) (p : ℕ)
    (g₀ : MvPolynomial (Fin r ⊕ Fin N) Λ)
    (hg : IsWeightedHomogeneous w g₀ (-(∑ i, α i • w (Sum.inl i)))) :
    IsWeightedHomogeneous w ((p : MvPolynomial (Fin r ⊕ Fin N) Λ) - monomialX α * g₀) 0 := by
  have h1 : IsWeightedHomogeneous w (p : MvPolynomial (Fin r ⊕ Fin N) Λ) 0 := by
    rw [← map_natCast (C : Λ →+* MvPolynomial (Fin r ⊕ Fin N) Λ)]
    exact isWeightedHomogeneous_C w _
  have h2 := (isWeightedHomogeneous_monomialX (Λ := Λ) w α).mul hg
  rw [add_neg_cancel] at h2
  exact h1.sub h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSmoothHomogeneousLocalization
