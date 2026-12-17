import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RecenteringVirtualCoordinates
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsVirtualCoordinates_of_existsTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ExistsAlmostOrthogonalPBasis k p) (hT : ExistsTaylorMapWithHasseBound k p) : ExistsVirtualCoordinates k p := by
  intro K _ _ v hvff hth n t ht P _ _ _ hbig η hη
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  have hch : HasOrthogonalTaylorCharts (k := k) p v n := hasOrthogonalTaylorCharts_of_isSeparatingTranscendenceBasis hO hT v hvff.1 hth t ht
  refine ⟨exists_isVirtualCoordinates hbig.sph hbig.onto η hη (hasTaylorCharts_of_hasOrthogonalTaylorCharts hch),
    fun Φ hΦ => ⟨fun Q hQ => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨a, ha, hQa⟩ := exists_inDisc_apply_eq_evalAt_of_near v η hη hch Φ hΦ Q hQ
    refine ⟨a, ⟨ha, hQa⟩, fun a' ⟨ha', hQa'⟩ => ?_⟩
    exact (eq_of_evalAt_eq hΦ ha ha' (fun g => by rw [← hQa, ← hQa'])).symm
  · have hb := isBdd_of_isVirtualCoordinates hΦ
    obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    refine ⟨evalAtPolydisc Φ hb a ha, recentre Φ hb a ha, fun h => rfl,
      ⟨ρ, h1, dLe_evalAtPolydisc hΦ ha h0 h1.le hρ⟩,
      isVC_recentre v η hη Φ hΦ a ha, fun h b hbb => ?_⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hbb (hb h)]
    rfl

end Desingularization.SemistableReduction.AlgClosedValuedFields
