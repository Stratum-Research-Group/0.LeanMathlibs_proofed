import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussNormMultiplicative
import Desingularization.SemistableReduction.AbhyankarInequality.SpectralValuation
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {F : Type*} [Field F] (σ : Ω →+* F)

theorem mem_range_of_eval_map_eq_zero (g : Polynomial Ω) (hg : g ≠ 0) {z : F} (hz : (g.map σ).eval z = 0) :
    z ∈ Set.range σ := by
  induction hn : g.natDegree generalizing g with
  | zero =>
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨a, rfl⟩ := hn
    simp only [Polynomial.map_C, Polynomial.eval_C] at hz
    have ha : a ≠ 0 := by rintro rfl; exact hg (by simp)
    exact absurd hz (by simpa using ha)
  | succ m ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (by
      rw [Polynomial.degree_eq_natDegree hg, hn]; exact_mod_cast Nat.succ_ne_zero m)
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul] at hz
    rcases mul_eq_zero.1 hz with h1 | h1
    · refine ⟨r, ?_⟩
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h1
      exact (sub_eq_zero.1 h1).symm
    · have hq : g /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfac; exact hg hfac.symm
      refine ih _ hq h1 ?_
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
        Polynomial.natDegree_X_sub_C]; rfl

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def toCompletion : Ω →+* Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.Completion w :=
  UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv (Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.toAbsoluteValue w)).symm.toRingHom

theorem nnnorm_toCompletion (x : Ω) : ‖toCompletion w x‖₊ = w x := by
  apply NNReal.eq
  rw [coe_nnnorm]
  exact Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.norm_completion_coe_eq w x

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
