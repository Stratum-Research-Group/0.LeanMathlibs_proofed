import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckAction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.StabilizerAction
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]

theorem groupAction_spec (h1 : orthogonalBasisDataOfCurveAction k p) (h2 : ExistsSemistableReduction k p) (h3 : NormalizedPreArcToAction k p) : groupAction k p := by
  intro K P _ _ _ _ _ _ v η j U hη hv ht hG
  exact h3 K v hv ht (h2 K v hv ht (h1 K P v η j U hη hG))

theorem unitSet_spec [CharP k p] (hU : ofLiftedReductionData k p) (hC : countSet k p) (hT : TensorProductStable k p) (hK : AffineSemistableModels.ConstantExtension k p) (hB : BallContainment k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    {v : Valuation K NNReal} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : LiftedReductionData p η n n' j m) (F : OrthogonalFrame T.toReductionSetting)
    (hv : IsValuedFunctionFieldOverGround k v) (ht : IsBroad k v) (hη : ∀ g, ‖η g‖ = v g) (ho : T.toReductionSetting.orthogonalComplement) (hc : T.count) :
    ∃ U : UnitData k p η j, Nonempty (U.EquivData T.toReductionSetting F) ∧ U.ActsOn (fun _ _ => True) ∧ U.count := by
  obtain ⟨U, h1, h2⟩ := hU K P v η n n' j T.toReductionSetting hv ht hη T.big F ho
    (fun g hg => by
      obtain ⟨c, hc1, hc2⟩ := hK K P η n n' j m T hv.1 ⟨F⟩ g hg
      exact ⟨0, c, hc1, by simpa using hc2⟩)
    (fun D => hT K P η n n' j m T hv.1 D)
  exact ⟨U, h1, h2, hC K P v η n n' j T.toReductionSetting hv ht hη T.big m T F U h1
    (hB K P v η hv ht hη n n' j m T F) hc⟩

theorem alpha_spec [CharP k p] (hU : ofLiftedReductionData k p) (hC : countSet k p) (hT : TensorProductStable k p) (hK : AffineSemistableModels.ConstantExtension k p)
    (hB : BallContainment k p) (h1 : ExistsDeckAction k p) (h2 : DeckClass k p) (h3 : IsFreeDeckAction k p) (h4 : DeckNormalizer k p)
    (h5 : curveActionDataOfGroupAction k p) (h6 : groupAction k p) : ExponentCondition k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη fr hs Y d0 d1 hinf ho ⟨F⟩
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨U, u1, _, u3⟩ := unitSet_spec hU hC hT hK hB Y.T F fr.vff fr.thick hη ho Y.cnt
  obtain ⟨D, hD⟩ := h1 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 hinf
  have c := h2 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 D hD
  have g := h3 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 D c
  have a := h4 K P v η n t s j hj hη fr hs Y d0 d1 F U u1 D hD g
  exact h6 K P v η j U hη fr.vff fr.thick (h5 K P v η j U hη u3 a)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
