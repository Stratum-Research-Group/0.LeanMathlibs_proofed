import Foliation.AllRanks.Global.ListedStructures.CutDivisorsEffectiveCartier
import Foliation.Curves.GlobalStep.SecondBlowupBasics

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def TauBlowupAgreesBelowEight (RC : IdealResolutionRel K F X π) : Prop :=
  SecondStagePiecesListed K F X π RC → FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (S : BlowupChoice RC ff),
    preimageModel S.tauBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) = S.second.middlePreimage ∧
      ∀ l, ∀ R ∈ S.second.middlePreimage, tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l R = upperListIdeal S.second l R

theorem blowupChoice_isOpenIn_le_eight_preimageModel_eq (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (S : BlowupChoice RC ff) :
    IsOpenSubspace (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.second.first.upperRegion ∧
      preimageModel S.second.upperPreimageAboveFive (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) = S.second.middlePreimage := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS S.second.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS S.second.first
  have hss8 := seesPresentationStrongly_mono (S.second.first.seeψ₁ 8 eight_mem_thresholdLevels) (fun R (h : R ∈ S.second.first.upperRegion) => h.1.1)
  refine ⟨isOpenIn_of_subset (GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ oY (GluingDivisorData.sees_neg hss8.1)) (fun R h => h.1), ?_⟩
  have hneg := (strongSeeingNeg k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM oY _ _
    (S.second.first.ψ_N 8 eight_mem_thresholdLevels) hss8).2
  have hE11 := (h11 hS ff S.second).2.2.2.2
  have hpt : ∀ R ∈ S.second.upperPreimageAboveFive, IsPoint R := by
    intro R hR
    obtain ⟨W', hW'⟩ := hE11.2.2.1.1.1
    obtain ⟨hB', hYo, -⟩ := hW'.1 hBne
    obtain ⟨J, hJ, rfl⟩ := hB'
    exact Seeing.isPoint_of_mem_isVariety ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1 (hYo.1 hR)
  exact (nonnegLocusPreimageEq k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM oY _ _ hneg S.second.upperPreimageAboveFive hpt
    hE11.2.2.2.2.2.2.2).symm

theorem tauBlowupCompatible_of_tauBlowupAgreesBelowEight (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) (h24 : TauBlowupAgreesBelowEight K F X π RC) : TauBlowupCompatible K F X π RC := by
  intro hS ff S
  obtain ⟨h1, h3⟩ := blowupChoice_isOpenIn_le_eight_preimageModel_eq K F X π RC hβ h9 h11 hS S
  obtain ⟨h2, h4⟩ := h24 h11 hS ff S
  obtain ⟨hiv, hv, ht⟩ := blowupChoice_trivial_over_ge_nine_and_tube_eq K F X π RC hβ h9 hS S
  exact ⟨blowupChoice_cutDivisor_isCartierOn_effective K F X π RC hβ h9 hS S, ⟨h1, h2, h3, h4⟩, hiv, hv, ht⟩

theorem tauDataAdmissible_of_secondStagePiecesListed (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) : TauDataAdmissible K F X π RC := fun hS ff S =>
  tauDataAdmissible_single_of_cartier_trivial K F X π RC hβ h9 h11 hS S (blowupChoice_cutDivisor_isCartierOn_effective K F X π RC hβ h9 hS S) (blowupChoice_trivial_over_ge_nine_and_tube_eq K F X π RC hβ h9 hS S).1

theorem blowupChoiceExists_of_upperPreimageIsBlowup_secondStagePiecesListed (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) (h15 : UpperPreimageIsBlowup K F X π RC) : BlowupChoiceExists K F X π RC :=
  blowupChoiceExists_of_upperPreimageIsBlowup_pushforwardIdealsExist K F X π RC hβ h9 h15 (pushforwardIdealsExist_of_secondStagePiecesListed K F X π RC hβ h9 h11)

theorem upperRegionListed_of_offBBookkeeping (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) : UpperRegionListed K F X π :=
  upperRegionListed_of_offBBookkeeping_of_restrict K F X π hβ h9 (isListedPiece_restrict K F X π)

end Foliation.AllRanks.Global.ListedStructures
