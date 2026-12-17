import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.MonomialNormBounds
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.NewtonSolution
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem newton_lemma : NewtonPolygon.{u} := by
  intro j E _ _ _ f hf hlin
  refine ⟨NewtonInversion.exists_inverse f (fun m => (hf m).1) (fun m => (hf m).2) hlin, ?_⟩
  intro z z' hz hz' heq
  exact NewtonInversion.injective_of_linear f (fun m => (hf m).1) (fun m => (hf m).2) hlin z z' hz hz' heq

theorem pullback_bound (p : ℕ) [Fact p.Prime] : pullbackBound.{u} p := by
  intro H _ _ _ j a f y φ ν hν0 hν1 hf hy hφ0 hφf hφν x
  have hy' : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p := by
    intro x
    obtain ⟨c, hc⟩ := hy x
    exact ⟨c, hc⟩
  have hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0 := by
    intro z hz
    apply NewtonInversion.solution_unique p f φ hφ0 hφf hν0 hν1 hf hφν a z 0
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero), mul_zero]
  obtain ⟨z, hz⟩ := NewtonInversion.exists_solution p f y hy' a hind x
  refine ⟨z, ⟨hz, NewtonInversion.norm_solution_le p f φ hφ0 hφf hν0 hν1 hf hφν a x z hz⟩, ?_⟩
  intro z' hz'
  exact NewtonInversion.solution_unique p f φ hφ0 hφf hν0 hν1 hf hφν a z' z (hz'.1.symm.trans hz)

end Desingularization.SemistableReduction.RegularModels.HullDynamics
