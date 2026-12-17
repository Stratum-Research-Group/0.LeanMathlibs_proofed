import Desingularization.SemistableReduction.TaylorPolydiscs.MonomialDifferenceNorm
import Desingularization.SemistableReduction.TaylorPolydiscs.PBasisExpansion
import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem integralInverseFunction : IntegralInverseFunction.{u} := by
  intro j E _ _ _ f hf hlin
  refine ⟨NewtonIteration.exists_integral_compositional_inverse f (fun m => (hf m).1) (fun m => (hf m).2) hlin, ?_⟩
  intro z z' hz hz' heq
  exact NewtonIteration.eq_of_evalAt_eq_of_norm_lt f (fun m => (hf m).1) (fun m => (hf m).2) hlin z z' hz hz' heq

theorem almostOrthonormalPBasisOfTaylorBound (p : ℕ) [Fact p.Prime] : AlmostOrthonormalPBasisOfTaylorBound.{u} p := by
  intro H _ _ _ j a f y φ ν hν0 hν1 hf hy hφ0 hφf hφν x
  have hy' : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p := by
    intro x
    obtain ⟨c, hc⟩ := hy x
    exact ⟨c, hc⟩
  have hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0 := by
    intro z hz
    apply NewtonIteration.eq_of_sum_mul_pow_char_pow_eq p f φ hφ0 hφf hν0 hν1 hf hφν a z 0
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero), mul_zero]
  obtain ⟨z, hz⟩ := NewtonIteration.exists_pBasis_expansion p f y hy' a hind x
  refine ⟨z, ⟨hz, NewtonIteration.norm_pow_le_of_eq_sum_mul_pow_char_pow p f φ hφ0 hφf hν0 hν1 hf hφν a x z hz⟩, ?_⟩
  intro z' hz'
  exact NewtonIteration.eq_of_sum_mul_pow_char_pow_eq p f φ hφ0 hφf hν0 hν1 hf hφν a z' z (hz'.1.symm.trans hz)

end Desingularization.SemistableReduction.UniversalPolydiscs
