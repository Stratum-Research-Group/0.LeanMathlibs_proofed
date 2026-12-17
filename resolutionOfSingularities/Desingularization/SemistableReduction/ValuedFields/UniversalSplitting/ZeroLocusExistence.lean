import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ActionFormula
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.MultiplicityBounds
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.StandardFormSurjective
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem zeroLocus_exists (hSpecializationCoord : specializationCoord k p) (hA4 : ChartAlgebra k p) (hPB : transformedBasis k p) : ExistsReductionSetting k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hs Y W Z hprim
  obtain ⟨χ, hχA, hχ⟩ := hSpecializationCoord K P v η n t s j hj hv hfr hs Y W Z
  have horth : Y.T.toReductionSetting.orthogonalComplement := (hA4 K P v η hfr.vff hfr.thick hv n 0 (j + 1) (n - (j + 1)) Y.T).1
  obtain ⟨tt, htt, htay', hspan⟩ := hPB K P v η n t s j hj hv hfr hs Y
  have hstZ : ∀ l, specializationZero Z l = specializationOf (fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
      (fun l' => map (Z.E.i : P →+* Z.E.Q) (W.φ l')) χ l := fun l => hχ l _ rfl
  haveI : CompleteSpace Z.E.Q := completeSpace_of_sphericallyComplete Z.E.big.sph
  have hS0 : ∀ l, constantCoeff (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l)) = 0 := fun l => by
    rw [constantCoeff_map, constantCoeff_standardFormY, map_zero]
  have hφ0 : ∀ l, constantCoeff (W.φ l) = 0 := fun l => (W.flow.1 l).2
  refine zeroLocus_mk v s hv hfr hs Z hprim ?_ ?_ ?_
  · intro g hg
    have e : (specializationZero Z) = fun m => subst (fun l => subst (psi fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
        (map (Z.E.i : P →+* Z.E.Q) (W.φ l))) (χ m) := funext hstZ
    rw [e]
    refine supNorm_standardForm _ hS0 (fun l => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm.isIntegral_map _ Z.E.iso (isIntegral_standardFormY l)) (orthogonal_one horth Z.E) _
      (fun m => ⟨Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm.isIntegral_map _ Z.E.iso (W.flow.1 m).1, by rw [constantCoeff_map, hφ0, map_zero]⟩)
      (fun m I => ?_) χ hχA hg
    rw [coeff_map, W.flow.2.1 m I, ← coeff_map, map_X]
  · intro E z hz
    haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
    have heχ : autIdentityComponent fun m => map (E.i : Z.E.Q →+* E.Q) (χ m) :=
      ⟨QuotientAdmissibility.isAutomorphism_map _ E.iso hχA.1, fun m => by rw [constantCoeff_map, hχA.2, map_zero]⟩
    obtain ⟨a, ha, hae⟩ := standardForm_surjective (fun l => map ((E.i : Z.E.Q →+* E.Q).comp (Z.E.i : P →+* Z.E.Q)) (Y.T.st l))
      (fun l => by rw [constantCoeff_map, constantCoeff_standardFormY, map_zero])
      (fun l => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm.isIntegral_map _ (fun x => by show ‖E.i (Z.E.i x)‖ = _; rw [E.iso, Z.E.iso]) (isIntegral_standardFormY l))
      (fun z' hz' => Y.T.st_surj (extensionComp Z.E E) z' hz')
      (fun l => map ((E.i : Z.E.Q →+* E.Q).comp (Z.E.i : P →+* Z.E.Q)) (W.φ l))
      (fun m => ⟨Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm.isIntegral_map _ (fun x => by show ‖E.i (Z.E.i x)‖ = _; rw [E.iso, Z.E.iso]) (W.flow.1 m).1,
        by rw [constantCoeff_map, hφ0, map_zero]⟩)
      (fun m I => by rw [coeff_map, W.flow.2.1 m I, ← coeff_map, map_X])
      (fun m => map (E.i : Z.E.Q →+* E.Q) (χ m)) heχ z hz
    refine ⟨a, ha, fun i => ?_⟩
    rw [hstZ, map_standardFormOf _ (fun l => hS0 l) (fun l => by rw [constantCoeff_map, hφ0, map_zero])]
    simp only [map_map]
    exact hae i
  · intro E g hg
    obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6, -⟩ := action_apply Z horth χ hχA hstZ tt htt htay' hspan E g hg
    exact ⟨τ, σ, h1, h2, h3, h4, h5, h6⟩

end

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem action_compatible (hSpecializationCoord : specializationCoord k p) (hA4 : ChartAlgebra k p) (hPB : transformedBasis k p) : seriesAction k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hs Y W Z T hT g hg
  obtain ⟨χ, hχA, hχ⟩ := hSpecializationCoord K P v η n t s j hj hv hfr hs Y W Z
  have horth : Y.T.toReductionSetting.orthogonalComplement := (hA4 K P v η hfr.vff hfr.thick hv n 0 (j + 1) (n - (j + 1)) Y.T).1
  obtain ⟨tt, htt, htay', hspan⟩ := hPB K P v η n t s j hj hv hfr hs Y
  have hstZ : ∀ l, specializationZero Z l = specializationOf (fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
      (fun l' => map (Z.E.i : P →+* Z.E.Q) (W.φ l')) χ l := fun l => hχ l _ rfl
  obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    action_apply Z horth χ hχA hstZ tt htt htay' hspan (extensionId Z.E.Q Z.E.big) g hg
  have hid : ∀ F : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q,
      map ((extensionId (k := k) Z.E.Q Z.E.big).i : Z.E.Q →+* Z.E.Q) F = F := fun F => by ext; simp
  have hgid : ∀ F : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q,
      map ((g : Z.E.Q →+* Z.E.Q).comp ((extensionId (k := k) Z.E.Q Z.E.big).i : Z.E.Q →+* Z.E.Q)) F =
        map (g : Z.E.Q →+* Z.E.Q) F := fun F => rfl
  have hmem : ∀ x : T.KK, (x : Z.E.Q) ∈ Z.N := fun x => hT.KK ▸ x.2
  have htay : ∀ x : T.KK, T.taylorExpansion x = Z.taylorExpansion ⟨x, hmem x⟩ := fun x => hT.taylorExpansion x _ rfl
  have hst : ∀ i, T.st i = specializationZero Z i := by
    intro i
    rw [T.st_eq, htay, specializationZero]
    have hu := hT.u i
    congr 2
    exact Subtype.ext hu
  refine ⟨τ, σ, h1, h2, h3, h4, fun h => ?_, fun i => ?_, fun x c hc hx => ?_⟩
  · rw [htay, ← hgid, h5 h _ rfl, hid]
  · have e : (T.st) = specializationZero Z := funext hst
    rw [e, ← hgid, h6 i]
    congr 1
  · rw [htay, ← hgid]
    have := h7 ⟨x, hmem x⟩ c hc hx
    rw [hid] at this
    exact this

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
