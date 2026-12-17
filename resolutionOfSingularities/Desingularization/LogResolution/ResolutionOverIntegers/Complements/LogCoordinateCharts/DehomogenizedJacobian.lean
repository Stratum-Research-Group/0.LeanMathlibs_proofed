import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.JacobianMinorNorms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
import Mathlib.RingTheory.Kaehler.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ]

noncomputable def dehomogenize {N : ℕ} (a : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) Λ →ₐ[Λ] MvPolynomial (Fin N) Λ :=
  MvPolynomial.aeval (Fin.insertNth (α := fun _ => MvPolynomial (Fin N) Λ) a 1 (fun i => MvPolynomial.X i))

noncomputable def evalAffineChart {KY : Type u} [Field KY] [Algebra Λ KY] {N : ℕ} (s : Fin (N + 1) → KY) (a : Fin (N + 1)) :
    MvPolynomial (Fin N) Λ →ₐ[Λ] KY :=
  MvPolynomial.aeval (fun i => s (a.succAbove i) / s a)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
