import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.OrbitDensity
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem norm_attained {k : Type u} [Field k] : HullAttracting k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hy hfib hJ
  exact HullDensity.attained_of B y hy η Ψ hfib.ctr hbig.onto hJ

theorem isDense {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFV : fiberVolume k p) (hFG : genericFiber k p) (hTM : tensorMul.{u}) (hUE : universalEmbedding.{u})
    (hGlobalFrame : AdditiveCurves.GlobalFrames.ExistsGlobalFrame k p) (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) : HullDense k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hy hfib hJ hCC Q _ _ _ i hQ hi hcard Ψ' hΨ'
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxSp, hxC⟩ := hJ
    exact ⟨fun a => map (i : P →+* Q) (x a), fun a => HullDensity.map_mem_boundedSubring i Ψ Ψ' hΨ' (hxSp a),
      HullDensity.columnIndex_map (i : P →+* Q) hi hxC⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro r c h
      refine ⟨AlgEquiv.refl, ⟨fun a ha => by simpa using norm_pos_iff.2 ha, fun b _ => rfl,
        fun r c h => rfl⟩, ?_⟩
      have hsup : ∀ f : MvPowerSeries (Fin 0) Q, supNorm f = ‖coeff 0 f‖ := by
        intro f; unfold supNorm; rw [ciSup_unique]; rfl
      rw [hsup, map_sum]
      refine congrArg norm (Finset.sum_congr rfl fun s _ => ?_)
      rw [coeff_smul, hΨ', coeff_map, coeff_zero_eq_constantCoeff_apply, hfib.ctr.const]
      rfl
    · exact HullDensity.orbitDensity_pos hFV hFG hTM hUE hGlobalFrame hL hm B y η Ψ hbig hy hfib hJ hCC Q i hQ hi
        hcard Ψ' hΨ'

end Desingularization.SemistableReduction.RegularModels.HullDynamics
