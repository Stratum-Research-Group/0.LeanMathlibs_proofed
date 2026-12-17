import Foliation.AllRanks.Global.ListedStructures.ResolutionPieceFromInterpolation

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem pushforwardIdealsExistForKummer_of_secondStagePiecesListedForKummer (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) (h11 : SecondStagePiecesListedForKummer K F X π) :
    PushforwardIdealsExistForKummer K F X π :=
  pushforwardIdealsExist_of_secondStagePiecesListed K F X π _ hβ h9 h11

theorem blowupChoiceExistsForKummer_of_secondStagePiecesListedForKummer_upperPreimageIsBlowupForKummer (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) (h11 : SecondStagePiecesListedForKummer K F X π)
    (h15 : UpperPreimageIsBlowupForKummer K F X π) : BlowupChoiceExistsForKummer K F X π :=
  blowupChoiceExists_of_upperPreimageIsBlowup_secondStagePiecesListed K F X π _ hβ h9 h11 h15

theorem tauDataAdmissibleForKummer_of_secondStagePiecesListedForKummer (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) (h11 : SecondStagePiecesListedForKummer K F X π) :
    TauDataAdmissibleForKummer K F X π :=
  tauDataAdmissible_of_secondStagePiecesListed K F X π _ hβ h9 h11

theorem tauBlowupCompatibleForKummer_of_tauBlowupAgreesBelowEight (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) (h11 : SecondStagePiecesListedForKummer K F X π)
    (h24 : TauBlowupAgreesBelowEight K F X π (kummerResolutionRel K F X π)) : TauBlowupCompatibleForKummer K F X π :=
  tauBlowupCompatible_of_tauBlowupAgreesBelowEight K F X π _ hβ h9 h11 h24

theorem secondGluingStage_listed_effective_of_resolutionInterpolationForKummer (hβ : FrameReducedIdealIsIdeal.{u}) (h6a : ResolutionInterpolationForKummer K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (G : SecondGluingStage (kummerResolutionRel K F X π) ff) :
    (IsListedPiece ff G.resolvedPiece G.resolvedList ∧ DivisorList.IsEffective G.resolvedPiece G.resolvedList ∧
      (∃ c : IdealSheaf k K, IsCoherentIdeal G.first.enlargedV₀ c ∧ IsCosupportedIn G.first.enlargedV₀ c (pullback ff.model ff.β) ∧ G.resolvedPiece = normalizedBlowup G.first.enlargedV₀ c) ∧
      tube ff.model ff.β G.resolvedPiece = tube ff.model ff.β G.first.enlargedV₀) ∧
    preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀) = effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀ ∧
    (∀ R ∈ preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 3) G.first.enlargedV₀), IsPrincipalAt (pullback ff.model G.first.ideal₁) R) :=
  secondGluingStage_listed_effective_of_resolutionInterpolation K F X π _ hβ h6a
    (fun ff V La aa Y La' hLP hI hC hRC hE => ((hL4 hS ff V La aa hLP hI hC).2 Y La' hRC).2.2.2.2.2.2.1 hE) hS G

end Foliation.AllRanks.Global.ListedStructures
