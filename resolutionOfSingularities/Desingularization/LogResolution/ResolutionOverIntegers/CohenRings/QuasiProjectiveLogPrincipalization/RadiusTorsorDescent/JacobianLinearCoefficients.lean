import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianOfComposition
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminantLinearPart
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

theorem coeff_single_one_subst {R : Type*} [CommRing R] {n n' : ℕ} (h : n = n') (Θ : Fin n → MvPowerSeries (Fin n') R)
    (hΘ : ∀ k, constantCoeff (Θ k) = 0) (f : MvPowerSeries (Fin n) R) (k : Fin n') :
    coeff (Finsupp.single k 1) (subst Θ f) =
      ∑ l, coeff (Finsupp.single l 1) f * coeff (Finsupp.single k 1) (Θ l) := by
  subst h
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_subst Θ hΘ f k

theorem coeff_single_one_algebraMap_add_mul {R : Type*} [CommRing R] {n : ℕ} (a b : R) (F : MvPowerSeries (Fin n) R) (l : Fin n) :
    coeff (Finsupp.single l 1) (algebraMap R _ a + algebraMap R _ b * F) = b * coeff (Finsupp.single l 1) F := by
  classical
  rw [← c_eq_algebraMap, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_C_mul]

theorem coeff_single_one_Phi {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (m : Fin n) :
    coeff (Finsupp.single m 1) (distinguishedPowerSeries π₀ h) = -(WittVector.teichmuller p π₀ * coeff (Finsupp.single m 1) h) := by
  classical
  unfold distinguishedPowerSeries
  rw [← c_eq_algebraMap, map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_sub, coeff_C_mul]

theorem untiltNorm_jacobianDet_eq_of_linear_congr {n n'' : ℕ} (h : n = n'') {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (E E' : Fin n → MvPowerSeries (Fin n'') (WittVector p O)) (N N' k z H : Fin n → WittVector p O)
    (G : Fin n'' → WittVector p O) (v0 : WittVector p O) (π₀ : O) (hv : IsUnit v0) (hπ : V.v π₀ < 1)
    (h1 : ∀ i l, N' i * coeff (Finsupp.single l 1) (E' i) -
      (N i * coeff (Finsupp.single l 1) (E i) + G l * k i) ∈ Ideal.span {ξ})
    (h2 : ∀ i, N' i - N i ∈ Ideal.span {ξ})
    (h3 : ∀ l, v0 * G l + WittVector.teichmuller p π₀ * ∑ m, H m * coeff (Finsupp.single l 1) (E m) ∈ Ideal.span {ξ})
    (h4 : ∀ i, k i - N i * z i ∈ Ideal.span {ξ})
    (h5 : ∀ i, N i ∉ Ideal.span {ξ}) :
    untiltNorm V ξ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h E') = untiltNorm V ξ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h E) := by
  subst h
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianComposition.jacobianDet_rfl, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianComposition.jacobianDet_rfl]
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.untiltNorm_jacobianDet_eq_of_congr V hξ E E' N N' k z H G v0 π₀ hv hπ h1 h2 h3 h4 h5

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminantLinearPart
