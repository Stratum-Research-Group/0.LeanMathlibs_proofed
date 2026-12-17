import Desingularization.SemistableReduction.InitialFrames.RestrictionCompletion
open scoped NNReal Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma exists_mem_coeffField_norm_eq_forall_exists_pow_eq (T : TangentSetting p η n n' j) :
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ T.K', y ^ p ^ e = x := by
  intro r hr
  obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
  refine ⟨x, T.le₁ hx, hxr, fun e => ?_⟩
  have : ∃ y ∈ T.P₀, y ^ p ^ e = x := by
    induction e with
    | zero => exact ⟨x, hx, by simp⟩
    | succ e ih =>
      obtain ⟨y, hy, hye⟩ := ih
      obtain ⟨z, hz, hzp⟩ := T.P₀_perf y hy
      exact ⟨z, hz, by rw [pow_succ', pow_mul, hzp, hye]⟩
  obtain ⟨y, hy, hye⟩ := this
  exact ⟨y, T.le₁ hy, hye⟩

lemma isClosed_coeffField (T : TangentSetting p η n n' j) : IsClosed (T.K' : Set P) := by
  haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
  exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
