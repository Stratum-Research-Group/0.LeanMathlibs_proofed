import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupActions
import Desingularization.SemistableReduction.LevelSubgroups.FlowInvariants
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]

theorem hasPolynomialFamilyOfApproxSubring_of_preArc (h1 : NonemptySettingOfApproxSubringWithCurve k p) (h2 : PreArcExistsOfBoundedDerivations k p) (h3 : PolyActOfPreArcLargeResidue k p) : HasPolynomialFamilyOfApproxSubring k p := by
  intro K P _ _ _ _ _ _ v η j U hη hv ht hG
  exact h3 K v hv ht (h2 K v hv ht (h1 K P v η j U hη hG))

theorem exists_frameSetting_of_hullSetting [CharP k p] (hU : ExistsFrameSettingOfTangentSetting k p) (hC : ResiduePointsCountableOfHull k p) (hT : TensorIsometric k p) (hK : AffinoidFrames.ResidueConstant k p) (hB : ForallFrameBall k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    {v : Valuation K NNReal} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : HullSetting p η n n' j m) (F : OrthonormalFlagFrame T.toTangentSetting)
    (hv : Desingularization.IsRankOneFunctionFieldValuation k v) (ht : HasBoundedDerivations k v) (hη : ∀ g, ‖η g‖ = v g) (ho : T.toTangentSetting.OrthonormalPreserved) (hc : T.HasCountableHullParametrization) :
    ∃ U : FrameSetting k p η j, Nonempty (U.DerivedFrom T.toTangentSetting F) ∧ U.ActsSatisfying (fun _ _ => True) ∧ U.ResiduePointsCountable := by
  obtain ⟨U, h1, h2⟩ := hU K P v η n n' j T.toTangentSetting hv ht hη T.big F ho
    (fun g hg => by
      obtain ⟨c, hc1, hc2⟩ := hK K P η n n' j m T hv.1 ⟨F⟩ g hg
      exact ⟨0, c, hc1, by simpa using hc2⟩)
    (fun D => hT K P η n n' j m T hv.1 D)
  refine ⟨U, h1, h2, ?_⟩
  exact hC K P v η n n' j T.toTangentSetting hv ht hη T.big m T F U h1
    (hB K P v η hv ht hη n n' j m T F) hc

theorem polyActOfInfiniteDecks_of_deckGroup [CharP k p] (hU : ExistsFrameSettingOfTangentSetting k p) (hC : ResiduePointsCountableOfHull k p) (hT : TensorIsometric k p) (hK : AffinoidFrames.ResidueConstant k p)
    (hB : ForallFrameBall k p) (h1 : ExistsDeckGroupAction k p) (h2 : ForallResidueClassesAreDecks k p) (h3 : ForallDeckGroupOfResidueClasses k p) (h4 : ExistsAdaptedSetOfDeckGroup k p)
    (h5 : ApproxSubringWithCurveOfDeckGroupExhaustion k p) (h6 : HasPolynomialFamilyOfApproxSubring k p) : PolyActOfInfiniteDecks k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη fr hs Y d0 d1 hinf ho ⟨F⟩
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨U, u1, _, u3⟩ := exists_frameSetting_of_hullSetting hU hC hT hK hB Y.T F fr.vff fr.thick hη ho Y.cnt
  obtain ⟨D, hD⟩ := h1 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 hinf
  have c := h2 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 D hD
  have g := h3 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 D c
  have a := h4 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 D hD g
  exact h6 K P v η j U hη fr.vff fr.thick (h5 K P v η j U hη u3 a)

end Desingularization.SemistableReduction.AnalyticFrames
