import Foliation.AllRanks.Global.ListedStructures.GluingStages
import Foliation.AllRanks.Global.FieldCriterion.Statements

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ResolutionInterpolation (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (ψ : AnalyticFrameLocus ff.model ff.β → ℝ) (q : ℚ)
    (p p' p1 p1' : IdealQuotientPresentation k K) (aa : IdealSheaf k K) (C : ℕ),
    ff.residualLocus.Nonempty → IsListedPiece ff V La →
    p'.N = p.N → SeesPresentationStrongly ff.model ff.β V p p' → p.toFun ff.model ff.β = (fun w => ψ w - q) →
    p1'.N = p1.N → SeesPresentationStrongly ff.model ff.β V p1 p1' → p1.toFun ff.model ff.β = (fun w => ψ w - (q + 1 : ℚ)) →
    IsCoherentIdeal V aa → IsCosupportedIn V aa (pullback ff.model ff.β) →
    0 < C → p.N ∣ C → (∀ w ∈ tube ff.model ff.β V, negLogIdealNorm V aa w.pt ≤ C) →
    ∀ (Sg : Model k K) (Lp : DivisorList k K), RC ff V La (addIdeal aa (cutOffIdealPos ff.model p p' C)) Sg Lp →
      IsListedPiece ff Sg Lp ∧
      (∃ c : IdealSheaf k K, IsCoherentIdeal V c ∧ IsCosupportedIn V c (pullback ff.model ff.β) ∧ Sg = normalizedBlowup V c) ∧
      tube ff.model ff.β Sg = tube ff.model ff.β V ∧
      preimageModel Sg (effectiveLocus ff.model p.neg V) = effectiveLocus ff.model p.neg V ∧
      (∀ b : Fin Lp.length, ∀ R ∈ effectiveLocus ff.model p.neg V,
        IsDivisorZeroAt (Lp.divisor b) R ∨ ∃ a : Fin La.length, Lp.divisor b R = (La.pullback V).divisor a R ∧ Lp.order b = La.order a) ∧
      (∀ a : Fin La.length, ∃ b : Fin Lp.length, Lp.order b = La.order a ∧ ∀ R ∈ effectiveLocus ff.model p.neg V, Lp.divisor b R = (La.pullback V).divisor a R) ∧
      ∀ R ∈ preimageModel Sg (effectiveLocus ff.model p1 V), IsPrincipalAt (pullback V aa) R

def InvariantInterpolation : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (ψ : AnalyticFrameLocus ff.model ff.β → ℝ) (q : ℚ)
    (p p' p1 p1' : IdealQuotientPresentation k K) (c : IdealSheaf k K) (C : ℕ),
    ff.residualLocus.Nonempty → IsListedPiece ff V La →
    p'.N = p.N → SeesPresentationStrongly ff.model ff.β V p p' → p.toFun ff.model ff.β = (fun w => ψ w - q) →
    p1'.N = p1.N → SeesPresentationStrongly ff.model ff.β V p1 p1' → p1.toFun ff.model ff.β = (fun w => ψ w - (q + 1 : ℚ)) →
    IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) → InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c →
    0 < C → p.N ∣ C → (∀ w ∈ tube ff.model ff.β V, negLogIdealNorm V c w.pt ≤ C) →
      IsListedPiece ff (normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C))) (La.pullback V) ∧
      tube ff.model ff.β (normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C))) = tube ff.model ff.β V ∧
      preimageModel (normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C))) (effectiveLocus ff.model p.neg V) = effectiveLocus ff.model p.neg V ∧
      preimageModel (normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C))) (effectiveLocus ff.model p1 V) = preimageModel (normalizedBlowup V c) (effectiveLocus ff.model p1 V)

def FirstStageExists : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc₀ Kc₁ : Set (AnalyticFrameLocus ff.model ff.β)) (J₀ J₁ : IdealSheaf k K)
    (V₀ V₁ : Model k K) (La₀ La₁ : DivisorList k K), IsCompact Kc₀ → IsCompact Kc₁ →
    IsFrameSupportedIdeal ff.model ff.β J₀ → IsListedStructure ff Kc₀ (normalizedBlowup ff.model J₀) V₀ La₀ →
    IsFrameSupportedIdeal ff.model ff.β J₁ → IsListedStructure ff Kc₁ (normalizedBlowup ff.model J₁) V₁ La₁ →
    ∃ G : FirstGluingStage ff, G.set₀ = Kc₀ ∧ G.set₁ = Kc₁ ∧ tube ff.model ff.β G.V₀ = tube ff.model ff.β V₀ ∧
      tube ff.model ff.β G.V₁ = tube ff.model ff.β V₁

def OffBBookkeeping : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : FirstGluingStage ff),
    IsOpenSubspace G.overBOrCommon₀ G.chiNonneg₀ ∧ IsOpenSubspace G.overBOrCommon₁ G.chiNonneg₁ ∧
    {R | R ∈ G.overBOrCommon₀ ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ G.V₀ ∧ R ∈ G.V₁ ∧ ¬ ff.IsOverResidualLocus R} ∧
    {R | R ∈ G.overBOrCommon₁ ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ G.V₀ ∧ R ∈ G.V₁ ∧ ¬ ff.IsOverResidualLocus R} ∧
    tube ff.model ff.β G.chiNonneg₀ = {w | 0 ≤ G.χ w} ∧ tube ff.model ff.β G.chiNonneg₁ = {w | 0 ≤ G.χ w} ∧
    tube ff.model ff.β G.overBOrCommon₀ = {w | 0 ≤ G.χ w} ∧ tube ff.model ff.β G.overBOrCommon₁ = {w | 0 ≤ G.χ w}

def SecondStageExists (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : FirstGluingStage ff),
    IsListedPiece ff G.enlargedV₀ G.list₀ ∧ DivisorList.IsEffective G.enlargedV₀ G.list₀ ∧ ∃ G₂ : SecondGluingStage RC ff, G₂.first = G

def SecondStagePiecesListed (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : SecondGluingStage RC ff),
    (IsListedPiece ff G.resolvedPiece G.resolvedList ∧ DivisorList.IsEffective G.resolvedPiece G.resolvedList ∧
      (∃ c : IdealSheaf k K, IsCoherentIdeal G.first.enlargedV₀ c ∧ IsCosupportedIn G.first.enlargedV₀ c (pullback ff.model ff.β) ∧ G.resolvedPiece = normalizedBlowup G.first.enlargedV₀ c) ∧
      tube ff.model ff.β G.resolvedPiece = tube ff.model ff.β G.first.enlargedV₀) ∧
    preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀) = effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀ ∧
    (∀ R ∈ preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 3) G.first.enlargedV₀), IsPrincipalAt (pullback ff.model G.first.ideal₁) R) ∧
    (IsPreGoodPiece ff G.upperPreimage ∧ tube ff.model ff.β G.upperPreimage = {w | 0 ≤ G.first.χ w ∧ 3 ≤ G.first.ψ w} ∧
      ∀ R ∈ G.upperPreimage, ∃ R₁ ∈ G.first.overBOrCommon₁, Dominates R R₁) ∧
    (IsListedPiece ff G.upperPreimage G.upperPreimageList ∧ DivisorList.IsEffective G.upperPreimage G.upperPreimageList ∧
      IsListedPiece ff G.upperPreimageAboveFive G.upperPreimageList ∧ DivisorList.IsEffective G.upperPreimageAboveFive G.upperPreimageList ∧
      IsListedPiece ff G.middlePreimage G.upperPreimageList ∧ DivisorList.IsEffective G.middlePreimage G.upperPreimageList ∧
      tube ff.model ff.β G.upperPreimageAboveFive = {w | 0 ≤ G.first.χ w ∧ 5 ≤ G.first.ψ w} ∧
      ∀ R ∈ G.upperPreimageAboveFive, ∃ R₁ ∈ G.first.upperRegion, Dominates R R₁)

def UpperPreimageIsBlowup (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : SecondGluingStage RC ff),
    ∃ c : IdealSheaf k K, IsCoherentIdeal G.first.upperRegion c ∧ IsCosupportedIn G.first.upperRegion c (pullback ff.model ff.β) ∧ G.upperPreimageAboveFive = normalizedBlowup G.first.upperRegion c

def UpperRegionListed : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : FirstGluingStage ff),
    IsOpenSubspace G.upperRegion G.V₁ ∧ tube ff.model ff.β G.upperRegion = {w | 0 ≤ G.χ w ∧ 5 ≤ G.ψ w} ∧
    {R | R ∈ G.upperRegion ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ G.V₀ ∧ R ∈ G.V₁ ∧ ¬ ff.IsOverResidualLocus R} ∧
    IsListedPiece ff G.upperRegion G.list₁ ∧ DivisorList.IsEffective G.upperRegion G.list₁ ∧
    IsOpenSubspace G.upperRegionExtended G.V₁ ∧ G.upperRegion ∩ G.psiGe₁ 9 = effectiveLocus ff.model (G.pψ 9) G.upperRegion

def PushforwardIdealsExist (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : SecondGluingStage RC ff) (c : IdealSheaf k K),
    IsCoherentIdeal G.first.upperRegion c → IsCosupportedIn G.first.upperRegion c (pullback ff.model ff.β) → G.upperPreimageAboveFive = normalizedBlowup G.first.upperRegion c →
    ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → PushforwardIdealsGood G c d

def BlowupChoiceExists (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : SecondGluingStage RC ff), ∃ S : BlowupChoice RC ff, S.second = G

def TauBlowupCompatible (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (S : BlowupChoice RC ff),
    (∀ l, IsCartierOn S.tauBlowup (tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l) ∧ ∀ R ∈ S.tauBlowup, tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l R ⊆ (R : Set K)) ∧
    (IsOpenSubspace (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.second.first.upperRegion ∧
      preimageModel S.tauBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) = S.second.middlePreimage ∧
      preimageModel S.second.upperPreimageAboveFive (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) = S.second.middlePreimage ∧
      ∀ l, ∀ R ∈ S.second.middlePreimage, tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l R = upperListIdeal S.second l R) ∧
    ((∀ R ∈ S.second.first.trivialLocus, S.tauIdeal R = (R : Set K)) ∧ preimageModel S.tauBlowup S.second.first.trivialLocus = S.second.first.trivialLocus ∧
      ∀ l, ∀ R ∈ S.second.first.trivialLocus, IsDivisorZeroAt (tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l) R) ∧
    (∃ W'' : Model k K, IsFrameBlowupModel ff.model ff.β W'' ∧ IsOpenSubspace S.tauBlowup W'') ∧
    tube ff.model ff.β S.tauBlowup = tube ff.model ff.β S.second.first.upperRegion

def TauDataAdmissible (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (S : BlowupChoice RC ff),
    IsListedPiece ff S.second.first.upperRegion S.second.first.list₁ ∧ IsCoherentIdeal S.second.first.upperRegion S.tauIdeal ∧ IsCosupportedIn S.second.first.upperRegion S.tauIdeal (pullback ff.model ff.β) ∧
    IsFrameList ff S.tauBlowup S.tauDivisorList ∧ DivisorList.IsEffective S.tauBlowup S.tauDivisorList ∧ IsFrameList ff S.tauBlowup S.tauList ∧
    (∀ R ∈ S.second.first.trivialLocus, S.tauIdeal R = (R : Set K)) ∧
    ∀ l, ∀ R ∈ preimageModel S.tauBlowup S.second.first.trivialLocus, IsDivisorZeroAt (S.tauDivisorList.divisor l) R

def ListResolutionExists (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (S : BlowupChoice RC ff), ∃ G : ListResolutionChoice RC RL ff, G.blowupChoice = S

def ListResolutionListed (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : ListResolutionChoice RC RL ff),
    IsListedPiece ff G.resolvedPiece G.resolvedList ∧ DivisorList.IsEffective G.resolvedPiece G.resolvedList ∧
    preimageModel G.resolvedPiece G.blowupChoice.second.first.trivialLocus = G.blowupChoice.second.first.trivialLocus ∧
    G.blowupChoice.second.first.list₁.length ≤ G.resolvedList.length ∧
    (∀ b : Fin G.resolvedList.length, ∀ h : b.val < G.blowupChoice.second.first.list₁.length,
      G.resolvedList.order b = G.blowupChoice.second.first.list₁.order ⟨b.val, h⟩ ∧
      ∀ R ∈ G.resolvedPiece, G.resolvedList.divisor b R = pullback G.blowupChoice.second.first.upperRegion (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R) ∧
    ∀ b : Fin G.resolvedList.length, G.blowupChoice.second.first.list₁.length ≤ b.val → ∀ R ∈ G.blowupChoice.second.first.trivialLocus, IsDivisorZeroAt (G.resolvedList.divisor b) R

def TauListMiddleListed (RC : IdealResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (S : BlowupChoice RC ff),
    IsListedPiece ff S.second.middlePreimage S.tauList ∧
    ∀ R ∈ S.second.middlePreimage, ∃ (A : Subalgebra k K) (h : Fin S.tauList.length → K) (hY : Fin S.second.upperPreimageList.length → K),
      IsTrivializedAffine S.second.middlePreimage S.tauList A h ∧ R ∈ spec A ∧ IsTrivializedAffine S.second.middlePreimage S.second.upperPreimageList A hY ∧
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (frameKummerChart ff A S.tauList h) (piGens K X π A) ∧
      InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A S.tauList h) (piGens K X π A) =
        InvariantIdeals.derivationSpan (frameKummerChart ff A S.tauList h : Set E)
          (InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A S.second.upperPreimageList hY) (piGens K X π A))

def ListResolutionExtends (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : ListResolutionChoice RC RL ff),
    (IsPreGoodPiece ff G.resolvedPiece ∧
      (∃ c' : IdealSheaf k K, IsCoherentIdeal G.blowupChoice.second.first.upperRegion c' ∧ IsCosupportedIn G.blowupChoice.second.first.upperRegion c' (pullback ff.model ff.β) ∧ G.resolvedPiece = normalizedBlowup G.blowupChoice.second.first.upperRegion c') ∧
      tube ff.model ff.β G.resolvedPiece = {w | 0 ≤ G.blowupChoice.second.first.χ w ∧ 5 ≤ G.blowupChoice.second.first.ψ w}) ∧
    preimageModel G.resolvedPiece (effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion) = effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion ∧
    (∃ j₁ : IdealSheaf k K, IsCoherentIdeal G.blowupChoice.second.first.upperRegion j₁ ∧ IsCosupportedIn G.blowupChoice.second.first.upperRegion j₁ (pullback ff.model ff.β) ∧
      (∀ R ∈ effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion, j₁ R = (R : Set K)) ∧ G.resolvedPiece = normalizedBlowup G.blowupChoice.second.first.upperRegion j₁ ∧
      G.extendedPiece = normalizedBlowup G.blowupChoice.second.first.upperRegionExtended (extendByUnitIdeal G.blowupChoice.second.first.upperRegion j₁)) ∧
    (IsPreGoodPiece ff G.extendedPiece ∧
      tube ff.model ff.β G.extendedPiece = {w | 0 ≤ G.blowupChoice.second.first.χ w ∧ 5 ≤ G.blowupChoice.second.first.ψ w} ∪
        (tube ff.model ff.β G.blowupChoice.second.first.V₁ ∩ {w | 9 ≤ G.blowupChoice.second.first.ψ w}) ∧
      IsOpenSubspace G.resolvedPiece G.extendedPiece ∧ preimageModel G.extendedPiece (G.blowupChoice.second.first.psiGe₁ 9) = G.blowupChoice.second.first.psiGe₁ 9) ∧
    (IsCosupportedIn G.blowupChoice.second.middlePreimage G.blowupIdeal (pullback ff.model ff.β) ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) G.blowupChoice.second.middlePreimage G.blowupIdeal ∧
      G.middleResolvedPart = normalizedBlowup G.blowupChoice.second.middlePreimage G.blowupIdeal) ∧
    DivisorList.IsEffective G.extendedPiece G.extendedList ∧ IsListedPiece ff G.extendedPiece G.extendedList

def FinalStageExists (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : ListResolutionChoice RC RL ff), ∃ G₄ : FinalGluingStage RC RL ff, G₄.resolution = G

def FinalStagePiecesListed (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : FinalGluingStage RC RL ff),
    (IsListedPiece ff G.upperPiece G.upperList ∧ DivisorList.IsEffective G.upperPiece G.upperList ∧
      tube ff.model ff.β G.upperPiece = {w | 0 ≤ G.first.χ w ∧ 5 ≤ G.first.ψ w} ∪ (tube ff.model ff.β G.first.V₁ ∩ {w | 9 ≤ G.first.ψ w}) ∧
      preimageModel G.upperPiece (G.first.psiGe₁ 9) = G.first.psiGe₁ 9 ∧
      preimageModel G.upperPiece G.second.middlePreimage = G.resolution.middleResolvedPart ∧ G.resolution.middleResolvedPart = normalizedBlowup G.second.middlePreimage G.resolution.blowupIdeal ∧
      InvariantIdeals.IsInvariantIdeal K F (pullback X π) G.second.middlePreimage G.resolution.blowupIdeal ∧ IsCosupportedIn G.second.middlePreimage G.resolution.blowupIdeal (pullback ff.model ff.β)) ∧
    (IsListedPiece ff G.middlePiece G.middleList ∧ DivisorList.IsEffective G.middlePiece G.middleList ∧
      tube ff.model ff.β G.middlePiece = slab G.first.χ G.first.ψ 5 8 ∧
      preimageModel G.middlePiece (effectiveLocus ff.model (G.first.pψ 6).neg G.second.middlePreimage) = effectiveLocus ff.model (G.first.pψ 6).neg G.second.middlePreimage ∧
      preimageModel G.middlePiece (effectiveLocus ff.model (G.first.pψ 7) G.second.middlePreimage) = preimageModel G.resolution.middleResolvedPart (effectiveLocus ff.model (G.first.pψ 7) G.second.middlePreimage))

def StagesCoincideOnSlabs (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : FinalGluingStage RC RL ff),
    (slab G.first.χ G.first.ψ 5 6 ⊆ tube ff.model ff.β G.lowerPiece ∩ tube ff.model ff.β G.middlePiece ∧
      ∀ w ∈ slab G.first.χ G.first.ψ 5 6, ∀ R ∈ G.lowerPiece, ∀ R' ∈ G.middlePiece, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') ∧
    (slab G.first.χ G.first.ψ 7 8 ⊆ tube ff.model ff.β G.middlePiece ∩ tube ff.model ff.β G.upperPiece ∧
      ∀ w ∈ slab G.first.χ G.first.ψ 7 8, ∀ R ∈ G.middlePiece, ∀ R' ∈ G.upperPiece, w.pt.HasCenter R → w.pt.HasCenter R' → R = R')

def ListedStructuresGlue : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc₀ Kc₁ : Set (AnalyticFrameLocus ff.model ff.β)) (W₀ V₀ W₁ V₁ : Model k K)
    (La₀ La₁ : DivisorList k K), IsCompact Kc₀ → IsCompact Kc₁ →
    IsListedStructure ff Kc₀ W₀ V₀ La₀ → IsListedStructure ff Kc₁ W₁ V₁ La₁ →
    ∃ (W' V : Model k K) (La : DivisorList k K), IsListedStructure ff (Kc₀ ∪ Kc₁) W' V La ∧ DivisorList.IsEffective V La

def divListOfEffList (La : EffectiveDivisorList k K) : DivisorList k K := ⟨La.length, La.ideal, La.order⟩

def ListedPiecesGlueRelative [CharZero k] : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π,
    ListedPiecesGlueRel ff.model ff.β (fun V La => IsListedPiece ff V (divListOfEffList K La))

theorem mem_thresholdLevels_used : (2 : ℚ) ∈ thresholdLevels ∧ (3 : ℚ) ∈ thresholdLevels ∧ (5 : ℚ) ∈ thresholdLevels ∧ (6 : ℚ) ∈ thresholdLevels ∧ (7 : ℚ) ∈ thresholdLevels ∧
    (8 : ℚ) ∈ thresholdLevels ∧ (9 : ℚ) ∈ thresholdLevels ∧ (26/5 : ℚ) ∈ thresholdLevels ∧ (29/5 : ℚ) ∈ thresholdLevels ∧ (36/5 : ℚ) ∈ thresholdLevels ∧
    (39/5 : ℚ) ∈ thresholdLevels := by
  simp [thresholdLevels]

theorem tauList_length {RC : IdealResolutionRel K F X π} {ff : FrameData K F X π} (S : BlowupChoice RC ff) :
    S.tauList.length = S.second.first.list₁.length + S.second.upperPreimageList.length := rfl

theorem extendedList_length_orders {RC : IdealResolutionRel K F X π} {RL : ListResolutionRel K F X π} {ff : FrameData K F X π} (G : ListResolutionChoice RC RL ff) :
    G.extendedList.length = G.resolvedList.length ∧ G.extendedList.order = G.resolvedList.order := ⟨rfl, rfl⟩

theorem extendedList_apply_of_mem {RC : IdealResolutionRel K F X π} {RL : ListResolutionRel K F X π} {ff : FrameData K F X π} (G : ListResolutionChoice RC RL ff)
    (b : Fin G.extendedList.length) (R : Subalgebra k K) (hR : R ∈ G.resolvedPiece) : G.extendedList.divisor b R = G.resolvedList.divisor b R := by
  simp [ListResolutionChoice.extendedList, hR]

theorem listedStructuresGlue_forget_effective (h : ListedStructuresGlue K F X π) : FoliationSetting K F X π → ∀ (ff : FrameData K F X π)
    (Kc₀ Kc₁ : Set (AnalyticFrameLocus ff.model ff.β)) (W₀ V₀ W₁ V₁ : Model k K) (La₀ La₁ : DivisorList k K), IsCompact Kc₀ →
    IsCompact Kc₁ → IsListedStructure ff Kc₀ W₀ V₀ La₀ → IsListedStructure ff Kc₁ W₁ V₁ La₁ →
    ∃ (W' V : Model k K) (La : DivisorList k K), IsListedStructure ff (Kc₀ ∪ Kc₁) W' V La := by
  intro hS ff Kc₀ Kc₁ W₀ V₀ W₁ V₁ La₀ La₁ h₀ h₁ s₀ s₁
  obtain ⟨W', V, La, hL, -⟩ := h hS ff Kc₀ Kc₁ W₀ V₀ W₁ V₁ La₀ La₁ h₀ h₁ s₀ s₁
  exact ⟨W', V, La, hL⟩

def kummerResolutionRel : IdealResolutionRel K F X π := fun ff => FieldCriterion.IsResolutionAlongIdeal K F X π ff

def kummerListResolutionRel : ListResolutionRel K F X π := fun ff V La af Mb Y La' =>
  ∃ (CS : Stages.ChartSystem k E K) (S : Stages.ResolutionSequence k E K),
    FieldCriterion.IsKummerChartSystem K F X π ff V La af Mb CS ∧
    Stages.IsCoveredPair K FieldCriterion.goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS ∧ FieldCriterion.IsResolutionOutput K F X π (normalizedBlowup V af) CS S ∧
    Y = S.coarseSpace S.length ∧ La' = FieldCriterion.resolvedList V La Mb af S

theorem kummerResolutionRel_eq : kummerResolutionRel K F X π = fun ff => FieldCriterion.IsResolutionAlongIdeal K F X π ff := rfl

theorem kummerListResolutionRel_empty_iff (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Y : Model k K)
    (La' : DivisorList k K) : kummerListResolutionRel K F X π ff V La af DivisorList.empty Y La' ↔ kummerResolutionRel K F X π ff V La af Y La' := Iff.rfl

def ResolutionInterpolationForKummer : Prop := ResolutionInterpolation K F X π (kummerResolutionRel K F X π)

def SecondStageExistsForKummer : Prop := SecondStageExists K F X π (kummerResolutionRel K F X π)

def FinalStageExistsForKummer : Prop := FinalStageExists K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)

def SecondStagePiecesListedForKummer : Prop := SecondStagePiecesListed K F X π (kummerResolutionRel K F X π)

def UpperPreimageIsBlowupForKummer : Prop := UpperPreimageIsBlowup K F X π (kummerResolutionRel K F X π)

def PushforwardIdealsExistForKummer : Prop := PushforwardIdealsExist K F X π (kummerResolutionRel K F X π)

def BlowupChoiceExistsForKummer : Prop := BlowupChoiceExists K F X π (kummerResolutionRel K F X π)

def TauBlowupCompatibleForKummer : Prop := TauBlowupCompatible K F X π (kummerResolutionRel K F X π)

def TauDataAdmissibleForKummer : Prop := TauDataAdmissible K F X π (kummerResolutionRel K F X π)

def ListResolutionExistsForKummer : Prop := ListResolutionExists K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)

def ListResolutionListedForKummer : Prop := ListResolutionListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)

def TauListMiddleListedForKummer : Prop := TauListMiddleListed K F X π (kummerResolutionRel K F X π)

def ListResolutionExtendsForKummer : Prop := ListResolutionExtends K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)

def FinalStagePiecesListedForKummer : Prop := FinalStagePiecesListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)

def StagesCoincideOnSlabsForKummer : Prop := StagesCoincideOnSlabs K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)

end Foliation.AllRanks.Global.ListedStructures
