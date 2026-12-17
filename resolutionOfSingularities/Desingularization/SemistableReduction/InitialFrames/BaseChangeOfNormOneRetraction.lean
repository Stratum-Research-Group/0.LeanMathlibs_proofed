import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.AevalCoefficientNorms
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem stateBaseChangeExists_of_existsNormOneRetraction {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hR : ExistsNormOneRetraction.{u}) : StateBaseChangeExists k p := by
  intro K P _ _ _ _ _ v η _ _ _ n t j S E hP
  refine ⟨⟨S.M, S.a, S.pow_mem, S.base_mem, CoefficientBaseChange.mapCoeffsAlgHom E.i S.Φ, ?_, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact CoefficientBaseChange.isVC_comp_mapCoeffsAlgHom_of_isometry p E.i E.iso (η.comp S.M.val) S.Φ S.vc
  · intro m
    exact CoefficientBaseChange.onlyIn_map _ _ _ (S.base m)
  · intro h h' hh
    have hEq : h' = h := Subtype.ext hh
    subst hEq
    rfl
  · rintro ⟨y, hy, hJ⟩
    obtain ⟨π, hπ1, hπ2⟩ := hR E.Q (E.i : P →+* E.Q).fieldRange
      (CoefficientBaseChange.sphericallyComplete_fieldRange_of_isometry _ (fun x => E.iso x) hP.sph)
    refine ⟨fun l => MvPowerSeries.map (E.i : P →+* E.Q) (y l), fun l => ⟨?_, ?_⟩,
      CoefficientBaseChange.exists_norm_coeff_le_norm_coeff_aeval_map _ (fun x => E.iso x) π hπ1 hπ2 y hJ⟩
    · have hspan := CoefficientBaseChange.map_mem_span_map (E.i : P →+* E.Q)
        (fun h : S.M => restrictToFrameVariables (j := j) (S.Φ h)) _ (hy l).1
      show _ ∈ Submodule.span E.Q (Set.range fun h : S.M =>
        restrictToFrameVariables (j := j) (MvPowerSeries.map (E.i : P →+* E.Q) (S.Φ h)))
      simp only [CoefficientBaseChange.restrictFiber_mvPowerSeriesMap]
      exact hspan
    · intro I
      rw [MvPowerSeries.coeff_map]
      exact (E.iso _).trans_le ((hy l).2 I)

end Desingularization.SemistableReduction.AffinoidFrames
