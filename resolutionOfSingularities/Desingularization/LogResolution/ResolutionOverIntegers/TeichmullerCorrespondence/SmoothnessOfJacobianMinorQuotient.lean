import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousJacobian

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSmoothHomogeneousLocalization
open MvPolynomial

section
variable (Λ : Type*) [CommRing Λ] (r N : ℕ)

noncomputable def sumVarsEquiv : MvPolynomial (Fin r ⊕ Fin N) Λ ≃ₐ[Λ] MvPolynomial (Fin N) (MvPolynomial (Fin r) Λ) :=
  (renameEquiv Λ (Equiv.sumComm (Fin r) (Fin N))).trans (sumAlgEquiv Λ (Fin N) (Fin r))

variable {Λ r N}

@[simp] theorem sumVarsEquiv_X_inr (j : Fin N) : sumVarsEquiv Λ r N (X (Sum.inr j)) = X j := by
  simp [sumVarsEquiv]

@[simp] theorem sumVarsEquiv_X_inl (i : Fin r) : sumVarsEquiv Λ r N (X (Sum.inl i)) = C (X i) := by
  simp [sumVarsEquiv]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSmoothHomogeneousLocalization
