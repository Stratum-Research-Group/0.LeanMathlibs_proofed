import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements
import Foliation.AllRanks.Global.JoinOfModels.GluingTwoListedPieces

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Defs

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

variable (K F X π) in

abbrev IdealResolutionRel : Type u :=
  FrameData K F X π → Model k K → DivisorList k K → IdealSheaf k K → Model k K → DivisorList k K → Prop

variable (K F X π) in

abbrev ListResolutionRel : Type u :=
  FrameData K F X π → Model k K → DivisorList k K → IdealSheaf k K → DivisorList k K → Model k K → DivisorList k K → Prop

def IsPreGoodPiece (ff : FrameData K F X π) (V : Model k K) : Prop :=
  ff.IsFrameOpen V ∧ InvariantIdeals.IsPreGood K F (pullback X π) V

def thresholdLevels : Finset ℚ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26/5, 29/5, 36/5, 39/5}

def slab {W : Model k K} {β : IdealSheaf k K} (χ ψ : AnalyticFrameLocus W β → ℝ) (a b : ℝ) : Set (AnalyticFrameLocus W β) :=
  {w | 0 ≤ χ w ∧ a ≤ ψ w ∧ ψ w ≤ b}

structure FirstGluingStage (ff : FrameData K F X π) where
  set₀ : Set (AnalyticFrameLocus ff.model ff.β)
  set₁ : Set (AnalyticFrameLocus ff.model ff.β)
  ideal₀ : IdealSheaf k K
  ideal₁ : IdealSheaf k K
  V₀ : Model k K
  V₁ : Model k K
  list₀ : DivisorList k K
  list₁ : DivisorList k K
  ψ : AnalyticFrameLocus ff.model ff.β → ℝ
  χ : AnalyticFrameLocus ff.model ff.β → ℝ
  pχ : IdealQuotientPresentation k K
  pχm : IdealQuotientPresentation k K
  pψ : ℚ → IdealQuotientPresentation k K
  pψm : ℚ → IdealQuotientPresentation k K
  isCompact_set₀ : IsCompact set₀
  isCompact_set₁ : IsCompact set₁
  listedStructure₀ : IsFrameSupportedIdeal ff.model ff.β ideal₀ ∧ IsListedStructure ff set₀ (normalizedBlowup ff.model ideal₀) V₀ list₀ ∧ DivisorList.IsEffective V₀ list₀
  listedStructure₁ : IsFrameSupportedIdeal ff.model ff.β ideal₁ ∧ IsListedStructure ff set₁ (normalizedBlowup ff.model ideal₁) V₁ list₁ ∧ DivisorList.IsEffective V₁ list₁
  ψ_QQ : ψ ∈ rationalIdealFunctions ff.model ff.β
  χ_QQ : χ ∈ rationalIdealFunctions ff.model ff.β
  ψ_neg : ∀ w ∈ (set₀ ∪ set₁) \ interiorTube ff.model ff.β V₁, ψ w < 0
  ψ_big : ∀ w ∈ (set₀ ∪ set₁) \ interiorTube ff.model ff.β V₀, 11 < ψ w
  isCompact_middle : IsCompact ((set₀ ∪ set₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 11})
  middle_subset_interiors : (set₀ ∪ set₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 11} ⊆ interiorTube ff.model ff.β V₀ ∩ interiorTube ff.model ff.β V₁
  χ_pos : ∀ w ∈ (set₀ ∪ set₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 11}, 0 < χ w
  χ_sub : {w | 0 ≤ χ w} ⊆ interiorTube ff.model ff.β V₀ ∩ interiorTube ff.model ff.β V₁
  χ_fn : pχ.toFun ff.model ff.β = χ
  χ_N : pχm.N = pχ.N
  ψ_fn : ∀ q ∈ thresholdLevels, (pψ q).toFun ff.model ff.β = fun w => ψ w - (q : ℝ)
  ψ_N : ∀ q ∈ thresholdLevels, (pψm q).N = (pψ q).N
  seeβ₀ : SeesPresentation ff.model ff.β V₀ (frameIdealPresentation ff.β)
  seeβ₁ : SeesPresentation ff.model ff.β V₁ (frameIdealPresentation ff.β)
  seeχ₀ : SeesPresentationStrongly ff.model ff.β V₀ pχ pχm
  seeχ₁ : SeesPresentationStrongly ff.model ff.β V₁ pχ pχm
  seeψ₀ : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β V₀ (pψ q) (pψm q)
  seeψ₁ : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β V₁ (pψ q) (pψm q)

namespace FirstGluingStage
variable {ff : FrameData K F X π} (G : FirstGluingStage ff)

def unionSet : Set (AnalyticFrameLocus ff.model ff.β) := G.set₀ ∪ G.set₁

def chiNonneg₀ : Model k K := effectiveLocus ff.model G.pχ G.V₀
def chiNonneg₁ : Model k K := effectiveLocus ff.model G.pχ G.V₁

def psiGe₀ (q : ℚ) : Model k K := effectiveLocus ff.model (G.pψ q) G.V₀
def psiLe₀ (q : ℚ) : Model k K := effectiveLocus ff.model (G.pψ q).neg G.V₀
def psiGe₁ (q : ℚ) : Model k K := effectiveLocus ff.model (G.pψ q) G.V₁
def psiLe₁ (q : ℚ) : Model k K := effectiveLocus ff.model (G.pψ q).neg G.V₁

def enlargedV₀ : Model k K := G.chiNonneg₀ ∪ G.psiLe₀ 2

def overBOrCommon₀ : Model k K := {R | R ∈ G.chiNonneg₀ ∧ (ff.IsOverResidualLocus R ∨ R ∈ G.V₁)}
def overBOrCommon₁ : Model k K := {R | R ∈ G.chiNonneg₁ ∧ (ff.IsOverResidualLocus R ∨ R ∈ G.V₀)}

def upperRegion : Model k K := {R | R ∈ G.chiNonneg₁ ∧ R ∈ G.psiGe₁ 5 ∧ R ∈ G.overBOrCommon₁}

def upperRegionExtended : Model k K := G.upperRegion ∪ G.psiGe₁ 9

def trivialLocus : Model k K := effectiveLocus ff.model (G.pψ 9) G.upperRegion ∪ {R | R ∈ G.upperRegion ∧ ¬ ff.IsOverResidualLocus R}

end FirstGluingStage

structure SecondGluingStage (RC : IdealResolutionRel K F X π) (ff : FrameData K F X π) where
  first : FirstGluingStage ff
  cutConstant : ℕ
  cutConstant_pos : 0 < cutConstant
  dvd_cutConstant : (first.pψ 2).N ∣ cutConstant
  val_le_cutConstant : ∀ w ∈ tube ff.model ff.β first.enlargedV₀, negLogIdealNorm first.enlargedV₀ (pullback ff.model first.ideal₁) w.pt ≤ cutConstant
  resolvedPiece : Model k K
  resolvedList : DivisorList k K
  isResolution : RC ff first.enlargedV₀ first.list₀ (addIdeal (pullback ff.model first.ideal₁) (cutOffIdealPos ff.model (first.pψ 2) (first.pψm 2) cutConstant)) resolvedPiece resolvedList

namespace SecondGluingStage
variable {RC : IdealResolutionRel K F X π} {ff : FrameData K F X π} (G : SecondGluingStage RC ff)

def upperPreimage : Model k K := preimageModel G.resolvedPiece (G.first.overBOrCommon₀ ∩ G.first.psiGe₀ 3)
def upperPreimageList : DivisorList k K := G.resolvedList

def upperPreimageAboveFive : Model k K := effectiveLocus ff.model (G.first.pψ 5) G.upperPreimage
def middlePreimage : Model k K := effectiveLocus ff.model (G.first.pψ 8).neg G.upperPreimageAboveFive

end SecondGluingStage

section SBdefs
variable {RC : IdealResolutionRel K F X π} {ff : FrameData K F X π}

noncomputable def upperListIdeal (G : SecondGluingStage RC ff) (l : Fin G.upperPreimageList.length) : IdealSheaf k K := G.upperPreimageList.divisor l

noncomputable def pushforwardIdeal (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d : ℕ) (l : Fin G.upperPreimageList.length) : IdealSheaf k K :=
  extendByClosure G.upperPreimageAboveFive (mulIdeal (upperListIdeal G l) (powIdeal (pullback G.first.upperRegion c) d))

def cutIdealAtNine (G : SecondGluingStage RC ff) (Cb : ℕ) : IdealSheaf k K := cutOffIdealNeg ff.model (G.first.pψm 9) Cb

noncomputable def tauIdeal (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d Cb : ℕ) : IdealSheaf k K :=
  mulIdeal (addIdeal c (cutIdealAtNine G Cb)) (idealListProd (List.ofFn fun l => addIdeal (pushforwardIdeal G c d l) (powIdeal (cutIdealAtNine G Cb) d)))

noncomputable def tauBlowup (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d Cb : ℕ) : Model k K := normalizedBlowup G.first.upperRegion (tauIdeal G c d Cb)

noncomputable def tauDivisor (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d Cb : ℕ) (l : Fin G.upperPreimageList.length) : IdealSheaf k K :=
  cartierQuotient G.first.upperRegion (addIdeal (pushforwardIdeal G c d l) (powIdeal (cutIdealAtNine G Cb) d)) (powIdeal (addIdeal c (cutIdealAtNine G Cb)) d)

noncomputable def tauDivisorList (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d Cb : ℕ) : DivisorList k K := ⟨G.upperPreimageList.length, tauDivisor G c d Cb, G.upperPreimageList.order⟩

noncomputable def tauList (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d Cb : ℕ) : DivisorList k K :=
  DivisorList.concat (G.first.list₁.pullback G.first.upperRegion) (tauDivisorList G c d Cb)

def PushforwardIdealsGood (G : SecondGluingStage RC ff) (c : IdealSheaf k K) (d : ℕ) : Prop :=
  ∀ l, IsCoherentIdeal G.first.upperRegion (pushforwardIdeal G c d l) ∧ IsCosupportedIn G.first.upperRegion (pushforwardIdeal G c d l) (pullback ff.model ff.β) ∧
    (∀ R ∈ G.upperPreimageAboveFive, pullback G.first.upperRegion (pushforwardIdeal G c d l) R = mulIdeal (upperListIdeal G l) (powIdeal (pullback G.first.upperRegion c) d) R) ∧
    ∀ R ∈ G.first.upperRegion, pushforwardIdeal G c d l R ⊆ integralClosureIdeal R (powIdeal c d R)

end SBdefs

structure BlowupChoice (RC : IdealResolutionRel K F X π) (ff : FrameData K F X π) where
  second : SecondGluingStage RC ff
  blowupIdeal : IdealSheaf k K
  blowupIdeal_spec : IsCoherentIdeal second.first.upperRegion blowupIdeal ∧ IsCosupportedIn second.first.upperRegion blowupIdeal (pullback ff.model ff.β) ∧ second.upperPreimageAboveFive = normalizedBlowup second.first.upperRegion blowupIdeal
  exponent : ℕ
  one_le_exponent : 1 ≤ exponent
  pushforwardIdealsGood_exponent : PushforwardIdealsGood second blowupIdeal exponent
  cutConstantNine : ℕ
  cutConstantNine_pos : 0 < cutConstantNine
  dvd_cutConstantNine : (second.first.pψ 9).N ∣ cutConstantNine
  val_le_cutConstantNine : ∀ w ∈ tube ff.model ff.β second.first.upperRegion,
    negLogIdealNorm second.first.upperRegion blowupIdeal w.pt ≤ cutConstantNine ∧ ∀ l, negLogIdealNorm second.first.upperRegion (pushforwardIdeal second blowupIdeal exponent l) w.pt ≤ (cutConstantNine : ℝ) * exponent

namespace BlowupChoice
variable {RC : IdealResolutionRel K F X π} {ff : FrameData K F X π} (S : BlowupChoice RC ff)
noncomputable def tauIdeal : IdealSheaf k K := ListedStructures.tauIdeal S.second S.blowupIdeal S.exponent S.cutConstantNine
noncomputable def tauBlowup : Model k K := ListedStructures.tauBlowup S.second S.blowupIdeal S.exponent S.cutConstantNine
noncomputable def tauDivisorList : DivisorList k K := ListedStructures.tauDivisorList S.second S.blowupIdeal S.exponent S.cutConstantNine
noncomputable def tauList : DivisorList k K := ListedStructures.tauList S.second S.blowupIdeal S.exponent S.cutConstantNine
end BlowupChoice

structure ListResolutionChoice (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) (ff : FrameData K F X π) where
  blowupChoice : BlowupChoice RC ff
  resolvedPiece : Model k K
  resolvedList : DivisorList k K
  isListResolution : RL ff blowupChoice.second.first.upperRegion blowupChoice.second.first.list₁ blowupChoice.tauIdeal blowupChoice.tauDivisorList resolvedPiece resolvedList
  blowupIdeal : IdealSheaf k K
  blowupIdeal_spec : IsCoherentIdeal blowupChoice.tauBlowup blowupIdeal ∧ IsCosupportedIn blowupChoice.tauBlowup blowupIdeal (pullback ff.model ff.β) ∧
                  (∀ R ∈ preimageModel blowupChoice.tauBlowup blowupChoice.second.first.trivialLocus, blowupIdeal R = (R : Set K)) ∧ resolvedPiece = normalizedBlowup blowupChoice.tauBlowup blowupIdeal

namespace ListResolutionChoice
variable {RC : IdealResolutionRel K F X π} {RL : ListResolutionRel K F X π} {ff : FrameData K F X π} (G : ListResolutionChoice RC RL ff)

def extendedPiece : Model k K := G.resolvedPiece ∪ G.blowupChoice.second.first.psiGe₁ 9

noncomputable def extendedList : DivisorList k K where
  length := G.resolvedList.length
  divisor := fun b R => if R ∈ G.resolvedPiece then G.resolvedList.divisor b R else
          if h : b.val < G.blowupChoice.second.first.list₁.length then pullback G.blowupChoice.second.first.V₁ (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R else (R : Set K)
  order := G.resolvedList.order

def middleResolvedPart : Model k K := preimageModel G.resolvedPiece G.blowupChoice.second.middlePreimage

end ListResolutionChoice

structure FinalGluingStage (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) (ff : FrameData K F X π) where
  resolution : ListResolutionChoice RC RL ff
  cutConstantSix : ℕ
  cutConstantSix_pos : 0 < cutConstantSix
  dvd_cutConstantSix : (resolution.blowupChoice.second.first.pψ 6).N ∣ cutConstantSix
  val_le_cutConstantSix : ∀ w ∈ tube ff.model ff.β resolution.blowupChoice.second.middlePreimage, negLogIdealNorm resolution.blowupChoice.second.middlePreimage resolution.blowupIdeal w.pt ≤ cutConstantSix

namespace FinalGluingStage
variable {RC : IdealResolutionRel K F X π} {RL : ListResolutionRel K F X π} {ff : FrameData K F X π} (G : FinalGluingStage RC RL ff)

def first : FirstGluingStage ff := G.resolution.blowupChoice.second.first
def second : SecondGluingStage RC ff := G.resolution.blowupChoice.second

def lowerPiece : Model k K := G.second.resolvedPiece
def lowerList : DivisorList k K := G.second.resolvedList

def middlePiece : Model k K := normalizedBlowup G.second.middlePreimage (addIdeal G.resolution.blowupIdeal (cutOffIdealPos ff.model (G.first.pψ 6) (G.first.pψm 6) G.cutConstantSix))
def middleList : DivisorList k K := G.second.upperPreimageList.pullback G.second.middlePreimage

def upperPiece : Model k K := G.resolution.extendedPiece
noncomputable def upperList : DivisorList k K := G.resolution.extendedList
end FinalGluingStage

end Defs

end Foliation.AllRanks.Global.ListedStructures
