import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.AevalMapCoeffNorm
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem stateBaseChangeExists_of_existsNormOneRetraction {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hR : ExistsNormOneRetraction.{u}) : StateBaseChangeExists k p := by
  intro K P _ _ _ _ _ v G η _ _ _ _ n t j S E hP
  refine ⟨⟨S.M, S.a, S.pow_mem, S.base_mem, CoefficientMaps.mapCoeffAlgHom E.i S.Φ, ?_, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact CoefficientMaps.isVirtualCoordinates_mapCoeffAlgHom p E.i E.iso (η.comp S.M.val) S.Φ S.vc
  · intro m
    exact CoefficientMaps.varsSubset_map _ _ _ (S.base m)
  · intro h h' hh
    have hEq : h' = h := Subtype.ext hh
    subst hEq
    rfl
  · rintro ⟨y, hy, hJ⟩
    obtain ⟨π, hπ1, hπ2⟩ := hR E.Q (E.i : P →+* E.Q).fieldRange
      (CoefficientMaps.sphericallyComplete_fieldRange _ (fun x => E.iso x) hP.sph)
    refine ⟨fun l => MvPowerSeries.map (E.i : P →+* E.Q) (y l), fun l => ⟨?_, ?_⟩,
      CoefficientMaps.exists_norm_coeff_le_norm_coeff_aeval_map _ (fun x => E.iso x) π hπ1 hπ2 y hJ⟩
    · have hspan := CoefficientMaps.map_mem_span_range_map (E.i : P →+* E.Q)
        (fun h : S.M => restrictToFiber (j := j) (S.Φ h)) _ (hy l).1
      show _ ∈ Submodule.span E.Q (Set.range fun h : S.M =>
        restrictToFiber (j := j) (MvPowerSeries.map (E.i : P →+* E.Q) (S.Φ h)))
      simp only [CoefficientMaps.restrictToFiber_map]
      exact hspan
    · intro I
      rw [MvPowerSeries.coeff_map]
      exact (E.iso _).trans_le ((hy l).2 I)

end Desingularization.LogResolution.DeckTransformations
