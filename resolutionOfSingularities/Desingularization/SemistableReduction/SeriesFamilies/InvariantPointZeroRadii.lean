import Desingularization.SemistableReduction.SeriesFamilies.SpanInBasic
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem restrict_of_subset {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : F.IsAdmissibleIdeal W J) (hVW : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A hA hAV => h.1 A hA (hAV.trans hVW), fun A hA hAi hAV => h.2.1 A hA hAi (hAV.trans hVW),
    fun R hR => h.2.2 R (hVW hR)⟩

theorem isUnit_of_one_mem_rad {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ Desingularization.LogRegularModels.radical R {m}) : Desingularization.LogRegularModels.IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
  rw [Subalgebra.smul_def] at ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨hm, hm0, ?_⟩
  have hinv : m⁻¹ = (a : K) := (eq_inv_of_mul_eq_one_left ha).symm
  rw [hinv]
  exact a.2

end

end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
