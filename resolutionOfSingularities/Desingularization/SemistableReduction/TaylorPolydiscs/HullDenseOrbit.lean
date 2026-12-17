import Desingularization.SemistableReduction.TaylorPolydiscs.DenseOrbitOfFiberSystem
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem hullSupNormAttained {k : Type u} [Field k] : HullSupNormAttained k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hy hfib hJ
  exact CoeffNormBounds.supNormAttained_of_hasIndependentSpanCoords B y hy η Ψ hfib.ctr hbig.onto hJ

theorem hullDenseOrbitAfterExtension_of_fiberSystems {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFV : UniversalPolydiscFiberBaseChangeAndVolume k p) (hFG : GenericTaylorPolydiscIsFiber k p) (hTM : TensorNormMultiplicative.{u}) (hUE : SmallExtensionEmbeds.{u})
    (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : HullDenseOrbitAfterExtension k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hy hfib hJ hCC Q _ _ _ i hQ hi hcard Ψ' hΨ'
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxSp, hxC⟩ := hJ
    exact ⟨fun a => map (i : P →+* Q) (x a), fun a => CoeffNormBounds.map_mem_tensorSpan i Ψ Ψ' hΨ' (hxSp a),
      CoeffNormBounds.reductionsAlgIndependent_map_of_isometry (i : P →+* Q) hi hxC⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro r c h
      refine ⟨AlgEquiv.refl, ⟨fun a ha => by simpa using norm_pos_iff.2 ha, fun b _ => rfl,
        fun r c h => rfl⟩, ?_⟩
      have hsup : ∀ f : MvPowerSeries (Fin 0) Q, Desingularization.NonarchimedeanAnalysis.supNorm f = ‖coeff 0 f‖ := by
        intro f; unfold Desingularization.NonarchimedeanAnalysis.supNorm; rw [ciSup_unique]; rfl
      rw [hsup, map_sum]
      refine congrArg norm (Finset.sum_congr rfl fun s _ => ?_)
      rw [coeff_smul, hΨ', coeff_map, coeff_zero_eq_constantCoeff_apply, hfib.ctr.const]
      rfl
    · exact CoeffNormBounds.denseOrbitOrigin_map_of_isFiberSystem hFV hFG hTM hUE hGaussField hL hm B y η Ψ hbig hy hfib hJ hCC Q i hQ hi
        hcard Ψ' hΨ'

end Desingularization.SemistableReduction.UniversalPolydiscs
