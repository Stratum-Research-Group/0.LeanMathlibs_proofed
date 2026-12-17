import Desingularization.LogResolution.IsometricExtensions.EvaluationInjectivity
import Desingularization.LogResolution.IsometricExtensions.MonomialPowExpansionOfInjective
import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem ultrametricInverseFunction : UltrametricInverseFunction.{u} := by
  intro j E _ _ _ f hf hlin
  refine ⟨NewtonFormalInverse.exists_subst_inverse_norm_coeff_le f (fun m => (hf m).1) (fun m => (hf m).2) hlin, ?_⟩
  intro z z' hz hz' heq
  exact NewtonFormalInverse.eq_of_evalTsum_eq_of_jacobianAtOrigin_ne_zero f (fun m => (hf m).1) (fun m => (hf m).2) hlin z z' hz hz' heq

theorem almostOrthonormalPBasisOfTaylorBound (p : ℕ) [Fact p.Prime] : AlmostOrthonormalPBasisOfTaylorBound.{u} p := by
  intro H _ _ _ j a f y φ ν hν0 hν1 hf hy hφ0 hφf hφν x
  have hy' : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p := by
    intro x
    obtain ⟨c, hc⟩ := hy x
    exact ⟨c, hc⟩
  have hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0 := by
    intro z hz
    apply NewtonFormalInverse.eq_of_sum_monomial_mul_pow_eq p f φ hφ0 hφf hν0 hν1 hf hφν a z 0
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero), mul_zero]
  obtain ⟨z, hz⟩ := NewtonFormalInverse.exists_eq_sum_monomial_mul_pow_of_injective p f y hy' a hind x
  refine ⟨z, ⟨hz, NewtonFormalInverse.norm_pow_coeff_le_of_eq_sum_monomial_mul_pow p f φ hφ0 hφf hν0 hν1 hf hφν a x z hz⟩, ?_⟩
  intro z' hz'
  exact NewtonFormalInverse.eq_of_sum_monomial_mul_pow_eq p f φ hφ0 hφf hν0 hν1 hf hφν a z' z (hz'.1.symm.trans hz)

end Desingularization.LogResolution.FiberSystems
