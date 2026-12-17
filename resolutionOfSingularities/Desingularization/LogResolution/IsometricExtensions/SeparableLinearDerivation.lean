import Desingularization.LogResolution.IsometricExtensions.FormalInverseSubst
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {P : Type u} [NormedField P]
  [Algebra k P] {σ : Type} [Fintype σ]

noncomputable def linearDerivation (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) : L →ₗ[k] P where
  toFun h := ∑ m, c m * coeff (Finsupp.single m 1) (Φ h)
  map_add' x y := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, LinearMap.map_smul_of_tower, mul_smul_comm,
      Finset.smul_sum]

lemma linearDerivation_apply (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) (h : L) :
    linearDerivation Φ c h = ∑ m, c m * coeff (Finsupp.single m 1) (Φ h) := rfl

lemma linearDerivation_mul (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (hc : ∀ h, constantCoeff (Φ h) = η h) (c : σ → P) (x y : L) :
    linearDerivation Φ c (x * y) = η x * linearDerivation Φ c y + linearDerivation Φ c x * η y := by
  simp only [linearDerivation_apply, map_mul, coeff_single_one_mul, hc, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring

lemma linearDerivation_eq_zero_of_eq_C (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) {h : L} {a : P}
    (hh : Φ h = C a) : linearDerivation Φ c h = 0 := by
  classical
  rw [linearDerivation_apply, hh]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), mul_zero]

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
