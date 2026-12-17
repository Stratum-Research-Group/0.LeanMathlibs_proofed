import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.RecenteredVirtualCoordinates
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsVirtualCoordinatesPolydisc {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ExistsOrthoPBasisOfThick k p) (hT : TaylorMapBound k p) : ExistsVirtualCoordinatesPolydisc k p := by
  intro K _ _ v hvff hth n t ht P _ _ _ hbig η hη
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  have hch : HasOrthogonalTaylorCharts (k := k) p v n := hasOrthogonalTaylorCharts_of_isSeparatingBasis hO hT v hvff.2.1 hth t ht
  refine ⟨exists_isVirtualCoordinates hbig.sph hbig.onto η hη (hasTaylorCharts_of_hasOrthogonalTaylorCharts hch), fun Φ hΦ => ⟨fun Q hQ => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨a, ha, hQa⟩ := exists_mem_openUnitPolydisc_evalTsum_eq v η hη hch Φ hΦ Q hQ
    refine ⟨a, ⟨ha, hQa⟩, fun a' ⟨ha', hQa'⟩ => ?_⟩
    exact (eq_of_evalTsum_eq_of_isVirtualCoordinates hΦ ha ha' (fun g => by rw [← hQa, ← hQa'])).symm
  · have hb := hasBoundedCoeffs_of_isVirtualCoordinates hΦ
    obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    refine ⟨evalFamily Φ hb a ha, recentre Φ hb a ha, fun h => rfl, ⟨ρ, h1, distLE_evalFamily hΦ ha h0 h1.le hρ⟩,
      isVirtualCoordinates_recentre v η hη Φ hΦ a ha, fun h b hbb => ?_⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hbb (hb h)]
    rfl

end Desingularization.LogResolution.AlgClosedValuedFields
