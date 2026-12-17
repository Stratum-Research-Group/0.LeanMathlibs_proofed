import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Polynomial
universe u

namespace UntiltPointExtension
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

noncomputable def polynomialToField (S : Subalgebra Λ K) (T : K₂) : Polynomial S →+* K₂ :=
  (Polynomial.aeval T : Polynomial K →ₐ[K] K₂).toRingHom.comp (Polynomial.mapRingHom S.val.toRingHom)

theorem polynomialToField_injective (S : Subalgebra Λ K) {T : K₂} (hT : Transcendental K T) : Function.Injective (polynomialToField S T) := by
  unfold polynomialToField
  refine (transcendental_iff_injective.1 hT).comp ?_
  exact Polynomial.map_injective _ Subtype.val_injective

theorem polynomialToField_C (S : Subalgebra Λ K) (T : K₂) (s : S) : polynomialToField S T (C s) = algebraMap K K₂ (s : K) := by
  simp [polynomialToField]

theorem polynomialToField_X (S : Subalgebra Λ K) (T : K₂) : polynomialToField S T X = T := by
  simp [polynomialToField]

theorem coeff_mul_eq_of_polynomialToField_eq (S : Subalgebra Λ K) {T : K₂} (hT : Transcendental K T) {f : K} {a b : Polynomial S}
    (h : algebraMap K K₂ f * polynomialToField S T b = polynomialToField S T a) (i : ℕ) : f * (b.coeff i : K) = (a.coeff i : K) := by
  have hinj := transcendental_iff_injective.1 hT
  have e : C f * b.map S.val.toRingHom = a.map S.val.toRingHom := by
    apply hinj
    simpa [polynomialToField] using h
  have := congrArg (fun q => Polynomial.coeff q i) e
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_map] using this

end UntiltPointExtension

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
