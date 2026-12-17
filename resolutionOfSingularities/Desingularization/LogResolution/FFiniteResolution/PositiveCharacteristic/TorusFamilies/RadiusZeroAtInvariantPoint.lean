import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInMembership
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isAdmissibleIdeal_of_subset {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} {J : IdealSheaf k K} (h : F.IsAdmissibleIdeal W J) (hVW : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A hA hAV => h.1 A hA (hAV.trans hVW), fun A hA hAi hAV => h.2.1 A hA hAi (hAV.trans hVW),
    fun R hR => h.2.2 R (hVW hR)⟩

theorem isUnitIn_of_one_mem_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ radicalIn R {m}) : IsUnitIn R m := by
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

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
