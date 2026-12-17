import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AlgClosedUltraproduct
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowBases
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CompositumNorm
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

noncomputable def normValuation (C : Type u) [NormedField C] [IsUltrametricDist C] :
    Valuation C ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact IsUltrametricDist.norm_add_le_max x y

theorem sphericallyComplete_trivial (C : Type u) [NormedField C] (h : ∀ x : C, x ≠ 0 → ‖x‖ = 1) :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C := by
  have hsmall : ∀ a b : C, ‖a - b‖ < 1 → a = b := fun a b hab => by
    by_contra hne
    rw [h _ (sub_ne_zero.2 hne)] at hab
    exact lt_irrefl _ hab
  have hle : ∀ a : C, ‖a‖ ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · rw [h a ha]
  intro S hS hmeet
  by_cases hlt : ∃ a ∈ S, a.2 < 1
  · obtain ⟨a, ha, ha1⟩ := hlt
    refine ⟨a.1, Set.mem_iInter₂.2 fun b hb => ?_⟩
    obtain ⟨p, hpa, hpb⟩ := hmeet a ha b hb
    rw [Metric.mem_closedBall, dist_eq_norm] at hpa
    have := hsmall p a.1 (lt_of_le_of_lt hpa ha1)
    rw [← this]; exact hpb
  · push_neg at hlt
    refine ⟨0, Set.mem_iInter₂.2 fun b hb => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    exact (hle _).trans (hlt b hb)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

theorem exists_maximalImmediateExtension : MaximalImmediate.{u} := by
  intro C _ _
  by_cases htriv : ∀ x : C, x ≠ 0 → ‖x‖ = 1
  · exact ⟨C, inferInstance, inferInstance, NormedAlgebra.id C, sphericallyComplete_trivial C htriv,
      fun x hx => ⟨x, by simpa using norm_pos_iff.2 hx⟩⟩
  · push_neg at htriv
    obtain ⟨x0, hx0, hx1⟩ := htriv
    have hv : ∃ x, normValuation C x ≠ 0 ∧ normValuation C x ≠ 1 := by
      refine ⟨x0, fun h => hx0 ?_, fun h => hx1 ?_⟩
      · have := congrArg NNReal.toReal h
        simpa [normValuation] using this
      · have := congrArg NNReal.toReal h
        simpa [normValuation] using this
    obtain ⟨L, _, _, w, ι, hι⟩ := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.exists_extension (normValuation C) hv
    letI : Algebra C (indexUltrafilter w) := ((diagonal w).comp ι).toAlgebra
    haveI : IsAlgClosed (indexUltrafilter w) := isAlgClosed w
    exact isMaximalImmediate_of_sphericallyComplete C (Ω := indexUltrafilter w) (fun c => by
      show ‖diagonal w (ι c)‖ = ‖c‖
      rw [norm_diagonalSeq, hι]; rfl) (exists_mem_nested_balls w)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
