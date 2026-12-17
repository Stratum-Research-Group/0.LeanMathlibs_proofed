import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteringCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem initialDatum_of_existsAdaptedBasis {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ExistsAdaptedBasis k p) (hT : TaylorExpansion k p) : InitialDatum k p := by
  intro K _ _ v hvff hth n t ht P _ _ _ hbig η hη
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hbig.sph
  have hch : RefinedChartIndex (k := k) p v n := refinedChartIndex_of_isSeparatingBasis hO hT v hvff.1 hth t ht
  refine ⟨exists_center hbig.sph hbig.onto η hη (chartIndex_of_refinedChartIndex hch),
    fun Φ hΦ => ⟨fun Q hQ => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨a, ha, hQa⟩ := exists_point v η hη hch Φ hΦ Q hQ
    refine ⟨a, ⟨ha, hQa⟩, fun a' ⟨ha', hQa'⟩ => ?_⟩
    exact (point_unique hΦ ha ha' (fun g => by rw [← hQa, ← hQa'])).symm
  · have hb := hasBoundedCoeffs_of_center hΦ
    obtain ⟨ρ, h0, h1, hρ⟩ := exists_radius ha
    refine ⟨evalQuotient Φ hb a ha, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes.recenter Φ hb a ha, fun h => rfl,
      ⟨ρ, h1, evalQuotient_near hΦ ha h0 h1.le hρ⟩,
      recenter_coeff v η hη Φ hΦ a ha, fun h b hbb => ?_⟩
    show evalAt b (GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (Φ h)) = _
    rw [evalAt_recenter ha hbb (hb h)]
    rfl

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
