import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CharpolyMulMatrixFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerApproxRoot
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Polynomial

universe u w

variable {p : ℕ} [Fact p.Prime]

namespace ExistsPolynomialApproximatingTiltValues

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def expansionPow (p m : ℕ) (x : (Fin n → Fin (p ^ m)) → S) : MvPolynomial (Fin n) S :=
  (∑ a, MvPolynomial.C (x a) * prodXPow (fun i => (a i : ℕ))) ^ (p ^ m)

theorem eval_map_expansionPow {B : Type*} [CommRing B] (η : S →+* B) (m : ℕ) (x : (Fin n → Fin (p ^ m)) → S) (θ : Fin n → B) :
    MvPolynomial.eval θ (MvPolynomial.map η (expansionPow p m x)) = (∑ a, η (x a) * ∏ i, θ i ^ (a i : ℕ)) ^ (p ^ m) := by
  simp [expansionPow, prodXPow, map_sum, map_mul, map_prod, map_pow]

theorem X_pow_add_sum_coeff_eq_of_monic {B : Type*} [CommRing B] (P : B[X]) (hP : P.Monic) {D : ℕ} (hD : P.natDegree = D) :
    X ^ D + ∑ i : Fin D, C (P.coeff (D - 1 - i)) * X ^ (D - 1 - (i : ℕ)) = P := by
  calc X ^ D + ∑ i : Fin D, C (P.coeff (D - 1 - i)) * X ^ (D - 1 - (i : ℕ))
      = X ^ D + ∑ j ∈ Finset.range D, C (P.coeff j) * X ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff (D - 1 - i)) * X ^ (D - 1 - i)) D,
          Finset.sum_range_reflect (fun j => C (P.coeff j) * X ^ j) D]
    _ = P := by rw [← hD]; exact hP.as_sum.symm

end ExistsPolynomialApproximatingTiltValues

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
