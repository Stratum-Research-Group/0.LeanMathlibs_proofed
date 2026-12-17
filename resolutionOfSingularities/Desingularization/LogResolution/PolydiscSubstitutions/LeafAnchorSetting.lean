import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.TaylorCoordChange
import Desingularization.LogResolution.PolydiscSubstitutions.CompatibleSetting
import Desingularization.LogResolution.PolydiscSubstitutions.EvalTsumSubst
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowBounds
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem existsCompatibleSetting_of_existsLeafAnchor (hBaseSeriesCoordChange : ExistsBaseSeriesCoordChange k p) (hA4 : OrthonormalFrameExtension k p) (hPB : ExistsNormalFormPBasis k p) (hLA : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsLeafAnchor k p) :
    ExistsCompatibleSetting k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hs Y hsF heF hkap F Δ hWd W Z hprim
  obtain ⟨χ, hχA, hχ⟩ := hBaseSeriesCoordChange K P v G η n t s e' j hj hv hfr hs Y hsF heF hkap W Z
  have horth : Y.T.toUltrametricSetting.OrthonormalOverUnitBall := (hA4 K P v G η hfr.vff hfr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n 0 (j + 1)
    (n - (j + 1)) Y.T).1
  obtain ⟨tt, htt, htay', hspan⟩ := hPB K P v G η n t s e' j hj hv hfr hs Y hsF heF hkap
  obtain ⟨an, hkst, hal, hs0⟩ := hLA K P v G η n t s e' j hj hv hfr hs Y hsF heF hkap F Δ hWd W Z
  have hstZ : ∀ l, baseSeriesAtStart Z l = baseSeriesOfFlow (fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
      (fun l' => map (Z.E.i : P →+* Z.E.Q) (W.φ l')) χ l := fun l => hχ l _ rfl
  haveI : CompleteSpace Z.E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  have hS0 : ∀ l, constantCoeff (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l)) = 0 := fun l => by
    rw [constantCoeff_map, constantCoeff_fieldSetup_baseSeries, map_zero]
  have hφ0 : ∀ l, constantCoeff (W.φ l) = 0 := fun l => (W.flow.1 l).2
  refine exists_isCompatibleSetting_of_valuedPBasisFrame v s hv hfr hs Z hprim an hkst hal hs0 ?_ ?_ ?_
  · intro g hg
    have e : (baseSeriesAtStart Z) = fun m => subst (fun l => subst (baseSeriesNegVarSubst fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
        (map (Z.E.i : P →+* Z.E.Q) (W.φ l))) (χ m) := funext hstZ
    rw [e]
    refine supNorm_subst_baseSeriesNegVarSubst_comp_eq _ hS0 (fun l => coeffNormLeOne_map_of_isometry _ Z.E.iso (coeffNormLeOne_fieldSetup_baseSeries l)) (supNorm_le_supNorm_subst_baseSeries_of_orthonormal horth Z.E) _
      (fun m => ⟨coeffNormLeOne_map_of_isometry _ Z.E.iso (W.flow.1 m).1, by rw [constantCoeff_map, hφ0, map_zero]⟩)
      (fun m I => ?_) χ hχA hg
    rw [coeff_map, W.flow.2.1 m I, ← coeff_map, map_X]
  · intro E z hz
    haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
    have heχ : IsAutFixingOrigin fun m => map (E.i : Z.E.Q →+* E.Q) (χ m) :=
      ⟨QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ E.iso hχA.1, fun m => by rw [constantCoeff_map, hχA.2, map_zero]⟩
    obtain ⟨a, ha, hae⟩ := exists_evalTsum_subst_eq_of_forall_exists_evalTsum_eq (fun l => map ((E.i : Z.E.Q →+* E.Q).comp (Z.E.i : P →+* Z.E.Q)) (Y.T.st l))
      (fun l => by rw [constantCoeff_map, constantCoeff_fieldSetup_baseSeries, map_zero])
      (fun l => coeffNormLeOne_map_of_isometry _ (fun x => by show ‖E.i (Z.E.i x)‖ = _; rw [E.iso, Z.E.iso]) (coeffNormLeOne_fieldSetup_baseSeries l))
      (fun z' hz' => Y.T.st_surj (extensionComp Z.E E) z' hz')
      (fun l => map ((E.i : Z.E.Q →+* E.Q).comp (Z.E.i : P →+* Z.E.Q)) (W.φ l))
      (fun m => ⟨coeffNormLeOne_map_of_isometry _ (fun x => by show ‖E.i (Z.E.i x)‖ = _; rw [E.iso, Z.E.iso]) (W.flow.1 m).1,
        by rw [constantCoeff_map, hφ0, map_zero]⟩)
      (fun m I => by rw [coeff_map, W.flow.2.1 m I, ← coeff_map, map_X])
      (fun m => map (E.i : Z.E.Q →+* E.Q) (χ m)) heχ z hz
    refine ⟨a, ha, fun i => ?_⟩
    rw [hstZ, map_baseSeriesOfFlow _ (fun l => hS0 l) (fun l => by rw [constantCoeff_map, hφ0, map_zero])]
    simp only [map_map]
    exact hae i
  · intro E g hg
    obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6, -⟩ := exists_coordChange_taylor_comp_isometry Z horth χ hχA hstZ tt htt htay' hspan E g hg
    exact ⟨τ, σ, h1, h2, h3, h4, h5, h6⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows
