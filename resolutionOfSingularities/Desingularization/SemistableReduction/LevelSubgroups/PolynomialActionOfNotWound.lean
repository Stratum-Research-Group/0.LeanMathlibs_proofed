import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.PolynomialFamiliesFromFlows
import Desingularization.SemistableReduction.LevelSubgroups.ResidueIdealSpanNotWound
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

theorem polyActOfNotWound_of_forallFrameBall {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : ExistsFrameSettingOfTangentSetting k p) (hC : ResiduePointsCountableOfHull k p) (hCG : ApproxSubringWithCurveOfNotWound k p) (hG : HasPolynomialFamilyOfApproxSubring k p) (hT : TensorIsometric k p)
    (hK : AffinoidFrames.ResidueConstant k p) (hB : ForallFrameBall k p) : AffinoidFrames.PolyActOfNotWound k p := by
  intro K P _ _ _ _ _ v η hv ht hη n n' j m T F Δ ho hc hw
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨U, ⟨hF⟩, hA, hCnt⟩ := exists_frameSetting_of_hullSetting hU hC hT hK hB T F hv ht hη ho hc
  obtain ⟨J, hJ, hJw⟩ := LinearSubstitutionReduction.exists_span_eq_residueIdeal_not_isWound U T.toTangentSetting F Δ hF hw
  exact hG K P v η j U hη hv ht (hCG K P v η j U hη hCnt hA J hJ hJw)

end Desingularization.SemistableReduction.AnalyticFrames
