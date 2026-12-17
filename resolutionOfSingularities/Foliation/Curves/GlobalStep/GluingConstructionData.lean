import Foliation.Curves.GlobalStep.FrameTubeStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep
open scoped Classical

universe u

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def psiThresholds : Finset ℚ := {1, 2, 3, 4, 5, 6, 16/5, 17/5, 18/5, 19/5}

def IdealQuotientPresentation.negMin (p p' : IdealQuotientPresentation k K) : IdealQuotientPresentation k K := ⟨mulIdeal p'.J₁ p.J₂, mulIdeal p'.J₂ p.J₁, p.N⟩

def LiesOverB (W : Model k K) (β : IdealSheaf k K) (R : Subalgebra k K) : Prop := (1 : K) ∉ pullback W β R

def interiorTube (W : Model k K) (β : IdealSheaf k K) (V : Model k K) : Set (AnalyticFrameLocus W β) := interior (tube W β V)

def extendByUnitIdeal (V : Model k K) (c : IdealSheaf k K) : IdealSheaf k K := fun R => if R ∈ V then c R else (R : Set K)

structure GluingPairData (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) where
  compactSet₀ : Set (AnalyticFrameLocus W β)
  compactSet₁ : Set (AnalyticFrameLocus W β)
  modelIdeal₀ : IdealSheaf k K
  modelIdeal₁ : IdealSheaf k K
  structureSpace₀ : Model k K
  structureSpace₁ : Model k K
  ψ : AnalyticFrameLocus W β → ℝ
  χ : AnalyticFrameLocus W β → ℝ
  pχ : IdealQuotientPresentation k K
  pχm : IdealQuotientPresentation k K
  pψ : ℚ → IdealQuotientPresentation k K
  pψm : ℚ → IdealQuotientPresentation k K
  isCompact_compactSet₀ : IsCompact compactSet₀
  isCompact_compactSet₁ : IsCompact compactSet₁
  isFrameSupportedIdeal_isStructure₀ : IsFrameSupportedIdeal W β modelIdeal₀ ∧ IsPreGoodStructureNear D X W β compactSet₀ (normalizedBlowup W modelIdeal₀) structureSpace₀
  isFrameSupportedIdeal_isStructure₁ : IsFrameSupportedIdeal W β modelIdeal₁ ∧ IsPreGoodStructureNear D X W β compactSet₁ (normalizedBlowup W modelIdeal₁) structureSpace₁
  ψ_neg : ∀ w ∈ (compactSet₀ ∪ compactSet₁) \ interiorTube W β structureSpace₁, ψ w < 0
  ψ_big : ∀ w ∈ (compactSet₀ ∪ compactSet₁) \ interiorTube W β structureSpace₀, 7 < ψ w
  χ_pos : ∀ w ∈ compactSet₀ ∪ compactSet₁, 0 ≤ ψ w → ψ w ≤ 7 → 0 < χ w
  χ_sub : {w | 0 ≤ χ w} ⊆ interiorTube W β structureSpace₀ ∩ interiorTube W β structureSpace₁
  χ_fn : pχ.toFun W β = χ
  χ_N : pχm.N = pχ.N
  ψ_fn : ∀ q ∈ psiThresholds, (pψ q).toFun W β = fun w => ψ w - (q : ℝ)
  ψ_N : ∀ q ∈ psiThresholds, (pψm q).N = (pψ q).N
  seeβ₀ : SeesPresentation W β structureSpace₀ (frameIdealPresentation β)
  seeβ₁ : SeesPresentation W β structureSpace₁ (frameIdealPresentation β)
  seeχ₀ : SeesPresentationStrongly W β structureSpace₀ pχ pχm
  seeχ₁ : SeesPresentationStrongly W β structureSpace₁ pχ pχm
  seeψ₀ : ∀ q ∈ psiThresholds, SeesPresentationStrongly W β structureSpace₀ (pψ q) (pψm q)
  seeψ₁ : ∀ q ∈ psiThresholds, SeesPresentationStrongly W β structureSpace₁ (pψ q) (pψm q)

namespace GluingPairData
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (G : GluingPairData D X W β)

def compactUnion : Set (AnalyticFrameLocus W β) := G.compactSet₀ ∪ G.compactSet₁

def normalizedBlowup₀ : Model k K := normalizedBlowup W G.modelIdeal₀
def normalizedBlowup₁ : Model k K := normalizedBlowup W G.modelIdeal₁
def normalizedBlowupMul : Model k K := normalizedBlowup W (mulIdeal G.modelIdeal₀ G.modelIdeal₁)

def chiNonnegPart₀ : Model k K := effectiveLocus W G.pχ G.structureSpace₀
def chiNonnegPart₁ : Model k K := effectiveLocus W G.pχ G.structureSpace₁

def preimageChiNonnegPart₀ : Model k K := preimageModel G.normalizedBlowupMul G.chiNonnegPart₀
def preimageChiNonnegPart₁ : Model k K := preimageModel G.normalizedBlowupMul G.chiNonnegPart₁

def psiGePart (q : ℚ) : Model k K := effectiveLocus W (G.pψ q) G.structureSpace₀
def psiLePart (q : ℚ) : Model k K := effectiveLocus W (G.pψ q).neg G.structureSpace₀

def chiOrPsiLeOnePart : Model k K := G.chiNonnegPart₀ ∪ G.psiLePart 1

def mergeIdeal (m₀ C₀ : ℕ) : IdealSheaf k K :=
  fun R => if R ∈ G.preimageChiNonnegPart₁ then deltaComparisonIdeal D X W β G.modelIdeal₀ G.modelIdeal₁ G.structureSpace₀ G.structureSpace₁ m₀ C₀ R else (R : Set K)

def mergeBlowup (m₀ C₀ : ℕ) : Model k K := normalizedBlowup G.preimageChiNonnegPart₀ (G.mergeIdeal m₀ C₀)

def PreimageOpenAndAgreeOverB : Prop :=
  IsOpenSubspace G.preimageChiNonnegPart₀ G.normalizedBlowupMul ∧ IsOpenSubspace (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁) G.normalizedBlowupMul ∧ ∀ R ∈ G.normalizedBlowupMul, LiesOverB W β R → (R ∈ G.preimageChiNonnegPart₀ ↔ R ∈ G.preimageChiNonnegPart₁)

def IsDeltaCartierMultiple (m₀ : ℕ) : Prop :=
  0 < m₀ ∧ (∀ R ∈ G.structureSpace₀, ∃ g : K, IsDeltaLocalEquation D X G.normalizedBlowup₀ m₀ R g) ∧ (∀ R ∈ G.structureSpace₁, ∃ g : K, IsDeltaLocalEquation D X G.normalizedBlowup₁ m₀ R g)

def MergeIdealCosuppOverB (m₀ C₀ : ℕ) : Prop :=
  IsCoherentIdeal G.preimageChiNonnegPart₀ (G.mergeIdeal m₀ C₀) ∧ IsCosupportedIn G.preimageChiNonnegPart₀ (G.mergeIdeal m₀ C₀) (pullback W β) ∧
    ∀ R ∈ G.preimageChiNonnegPart₀, ¬ LiesOverB W β R → G.mergeIdeal m₀ C₀ R = (R : Set K)

def MergeBlowupPreGoodInModel (m₀ C₀ : ℕ) (W01 : Model k K) : Prop :=
  IsFrameBlowupModel W β W01 ∧ IsOpenSubspace (G.mergeBlowup m₀ C₀) W01 ∧ IsPreGood D X W01 (G.mergeBlowup m₀ C₀) ∧
    ∀ R'' ∈ G.mergeBlowup m₀ C₀, ∀ R₀ ∈ G.structureSpace₀, Dominates R'' R₀ → ∀ g₀ : K, IsDeltaLocalEquation D X G.normalizedBlowup₀ m₀ R₀ g₀ →
      (¬ LiesOverB W β R'' → IsDeltaLocalEquation D X W01 m₀ R'' g₀) ∧
      ∀ R₁ ∈ G.structureSpace₁, Dominates R'' R₁ → ∀ g₁ : K, IsDeltaLocalEquation D X G.normalizedBlowup₁ m₀ R₁ g₁ →
        (g₁ / g₀ ∈ R'' ∨ g₀ / g₁ ∈ R'') ∧ (g₁ / g₀ ∈ R'' → IsDeltaLocalEquation D X W01 m₀ R'' g₀) ∧
          (g₀ / g₁ ∈ R'' → IsDeltaLocalEquation D X W01 m₀ R'' g₁)

def MergeBlowupIsNormalizedBlowupOfChiPart (m₀ C₀ : ℕ) (a : IdealSheaf k K) : Prop :=
  IsCoherentIdeal G.chiNonnegPart₀ a ∧ IsCosupportedIn G.chiNonnegPart₀ a (pullback W β) ∧ normalizedBlowup G.chiNonnegPart₀ a = G.mergeBlowup m₀ C₀ ∧
    tube W β (G.mergeBlowup m₀ C₀) = {w | 0 ≤ G.χ w}

def IsMirror (G' : GluingPairData D X W β) : Prop :=
  G'.compactSet₀ = G.compactSet₁ ∧ G'.compactSet₁ = G.compactSet₀ ∧ G'.modelIdeal₀ = G.modelIdeal₁ ∧ G'.modelIdeal₁ = G.modelIdeal₀ ∧ G'.structureSpace₀ = G.structureSpace₁ ∧ G'.structureSpace₁ = G.structureSpace₀ ∧
    G'.ψ = (fun w => 7 - G.ψ w) ∧ G'.χ = G.χ ∧ G'.pχ = G.pχ ∧ G'.pχm = G.pχm ∧
    ∀ q ∈ psiThresholds, G'.pψ q = (G.pψ (7 - q)).neg ∧ G'.pψm q = IdealQuotientPresentation.negMin (G.pψ (7 - q)) (G.pψm (7 - q))

end GluingPairData

structure GluingBlowupData (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) where
  pairData : GluingPairData D X W β
  cartierMult : ℕ
  betaExp : ℕ
  mergeModel : Model k K
  mergeCentre : IdealSheaf k K
  preimageOpenAndAgreeOverB : pairData.PreimageOpenAndAgreeOverB
  isDeltaCartierMultiple : pairData.IsDeltaCartierMultiple cartierMult
  mergeIdealCosuppOverB : pairData.MergeIdealCosuppOverB cartierMult betaExp
  mergeBlowupPreGoodInModel : pairData.MergeBlowupPreGoodInModel cartierMult betaExp mergeModel
  mergeBlowupIsNormalizedBlowupOfChiPart : pairData.MergeBlowupIsNormalizedBlowupOfChiPart cartierMult betaExp mergeCentre

namespace GluingBlowupData
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (G : GluingBlowupData D X W β)

def mergeBlowup : Model k K := G.pairData.mergeBlowup G.cartierMult G.betaExp

def IsDeltaDiffIdeal (N : ℕ) (Ih : IdealSheaf k K) : Prop :=
  0 < N ∧ IsCoherentIdeal G.mergeBlowup Ih ∧ IsCosupportedIn G.mergeBlowup Ih (pullback W β) ∧
    ∀ R ∈ G.mergeBlowup, ∃ e : K, Ih R = spanIn R {e} ∧
      ∀ R₀ ∈ G.pairData.structureSpace₀, Dominates R R₀ → ∀ g₀ g₀₁ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.cartierMult R₀ g₀ →
        IsDeltaLocalEquation D X G.mergeModel G.cartierMult R g₀₁ → IsUnitIn R (e ^ G.cartierMult * g₀₁ ^ N / g₀ ^ N)

def deltaDiffVal (N : ℕ) (Ih : IdealSheaf k K) (w : AnalyticFrameLocus W β) : ℝ := negLogIdealNorm G.mergeBlowup Ih w.pt / N

def DeltaDiffValBound (N : ℕ) (Ih : IdealSheaf k K) (C : ℚ) : Prop :=
  0 < C ∧ ∀ w : AnalyticFrameLocus W β, 0 ≤ G.pairData.χ w → G.deltaDiffVal N Ih w ≤ C

def twistedPowIdeal (Ih : IdealSheaf k K) (M : ℕ) : IdealSheaf k K := extendByClosure G.mergeBlowup (mulIdeal Ih (powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M))

def TwistedPowIdealCondition (Ih : IdealSheaf k K) (M : ℕ) : Prop :=
  0 < M ∧ IsCoherentIdeal G.pairData.chiNonnegPart₀ (G.twistedPowIdeal Ih M) ∧
    (∀ R ∈ G.mergeBlowup, pullback G.pairData.chiNonnegPart₀ (G.twistedPowIdeal Ih M) R = mulIdeal Ih (powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M) R) ∧
    (∀ R ∈ G.pairData.chiNonnegPart₀, G.twistedPowIdeal Ih M R ⊆ integralClosureIdeal R (powIdeal G.mergeCentre M R)) ∧ IsCosupportedIn G.pairData.chiNonnegPart₀ (G.twistedPowIdeal Ih M) (pullback W β)

def CentreValBound (Ih : IdealSheaf k K) (M : ℕ) (C₁ : ℚ) : Prop :=
  0 < C₁ ∧ ∀ w : AnalyticFrameLocus W β, 0 ≤ G.pairData.χ w →
    negLogIdealNorm G.pairData.chiNonnegPart₀ G.mergeCentre w.pt ≤ C₁ ∧ negLogIdealNorm G.pairData.chiNonnegPart₀ (G.twistedPowIdeal Ih M) w.pt ≤ M * C₁

def IsTauAndBIdeals (C C₁ : ℚ) (m : ℕ) (Iτ Ib : IdealSheaf k K) : Prop :=
  0 < m ∧ G.cartierMult ∣ m ∧ (∀ R ∈ G.pairData.structureSpace₀, ∃ g : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ m R g) ∧
    IsCoherentIdeal G.pairData.structureSpace₀ Iτ ∧ (∀ R ∈ G.pairData.structureSpace₀, IsPrincipalAt Iτ R) ∧ IsCosupportedIn G.pairData.structureSpace₀ Iτ (pullback W β) ∧
    (∀ w ∈ tube W β G.pairData.structureSpace₀, negLogIdealNorm G.pairData.structureSpace₀ Iτ w.pt = m * ((C : ℝ) * max 0 (G.pairData.ψ w - 2))) ∧
    IsCoherentIdeal G.pairData.structureSpace₀ Ib ∧ (∀ R ∈ G.pairData.structureSpace₀, IsPrincipalAt Ib R) ∧ IsCosupportedIn G.pairData.structureSpace₀ Ib (pullback W β) ∧
    (∀ w ∈ tube W β G.pairData.structureSpace₀, negLogIdealNorm G.pairData.structureSpace₀ Ib w.pt = m * ((C₁ : ℝ) * max 0 (G.pairData.ψ w - 1)))

end GluingBlowupData

structure GluingDivisorData (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) where
  blowupData : GluingBlowupData D X W β
  deltaDiffMult : ℕ
  deltaDiffIdeal : IdealSheaf k K
  deltaDiffBound : ℚ
  twistExp : ℕ
  centreValBound : ℚ
  tauMult : ℕ
  Iτ : IdealSheaf k K
  bIdeal : IdealSheaf k K
  tauBracket : IdealSheaf k K
  twistedTauBracket : IdealSheaf k K
  isDeltaDiffIdeal : blowupData.IsDeltaDiffIdeal deltaDiffMult deltaDiffIdeal
  deltaDiffVal_le : blowupData.DeltaDiffValBound deltaDiffMult deltaDiffIdeal deltaDiffBound
  twistedPowIdeal_spec : blowupData.TwistedPowIdealCondition deltaDiffIdeal twistExp
  centreVal_le : blowupData.CentreValBound deltaDiffIdeal twistExp centreValBound
  isTauAndBIdeals : blowupData.IsTauAndBIdeals deltaDiffBound centreValBound tauMult Iτ bIdeal
  isTwistedBracketPower_centre : IsTwistedBracketPower D X blowupData.pairData.normalizedBlowup₀ blowupData.pairData.chiNonnegPart₀ tauMult blowupData.mergeCentre Iτ tauBracket
  isTwistedBracketPower_twisted : IsTwistedBracketPower D X blowupData.pairData.normalizedBlowup₀ blowupData.pairData.chiNonnegPart₀ tauMult (blowupData.twistedPowIdeal deltaDiffIdeal twistExp) Iτ twistedTauBracket

namespace GluingDivisorData
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (G : GluingDivisorData D X W β)

def tauFun (w : AnalyticFrameLocus W β) : ℝ := (G.deltaDiffBound : ℝ) * max 0 (G.blowupData.pairData.ψ w - 2)
def bFun (w : AnalyticFrameLocus W β) : ℝ := (G.centreValBound : ℝ) * max 0 (G.blowupData.pairData.ψ w - 1)

def tauBracketVal (w : AnalyticFrameLocus W β) : ℝ := negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ G.tauBracket w.pt / G.tauMult
def twistedTauBracketVal (w : AnalyticFrameLocus W β) : ℝ := negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ G.twistedTauBracket w.pt / G.tauMult

def tauBracketValMin (w : AnalyticFrameLocus W β) : ℝ := min (G.tauBracketVal w) (G.bFun w)
def twistedTauBracketValMin (w : AnalyticFrameLocus W β) : ℝ := min (G.twistedTauBracketVal w) (G.twistExp * G.bFun w)
def defectFun (w : AnalyticFrameLocus W β) : ℝ := (G.twistedTauBracketValMin w - G.twistExp * G.tauBracketValMin w) / G.deltaDiffMult
def tauMinDefect (w : AnalyticFrameLocus W β) : ℝ := min (G.tauFun w) (G.defectFun w)

def deltaDiffVal (w : AnalyticFrameLocus W β) : ℝ := G.blowupData.deltaDiffVal G.deltaDiffMult G.deltaDiffIdeal w

def firstCentreIdeal : IdealSheaf k K := addIdeal G.tauBracket G.bIdeal
def secondCentreIdeal : IdealSheaf k K := addIdeal G.twistedTauBracket (powIdeal G.bIdeal G.twistExp)

def centreBlowup : Model k K :=
  normalizedBlowup G.blowupData.pairData.chiOrPsiLeOnePart (mulIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal))

def defectIdeal (m' : ℕ) : IdealSheaf k K := fun R =>
  spanIn R {x | ∃ e₁ e₂ : K, e₁ ≠ 0 ∧ pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) R = spanIn R {e₁} ∧
    pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R = spanIn R {e₂} ∧ x = (e₂ / e₁ ^ G.twistExp) ^ (m' / (G.tauMult * G.deltaDiffMult))}

def tauPowIdeal (m' : ℕ) : IdealSheaf k K := pullback G.blowupData.pairData.structureSpace₀ (powIdeal G.Iτ (m' / G.tauMult))

def secondBlowupCentre (m' : ℕ) : IdealSheaf k K := addIdeal (G.tauPowIdeal m') (G.defectIdeal m')

def secondBlowupGlued (m' : ℕ) : Model k K := normalizedBlowup G.centreBlowup (G.secondBlowupCentre m') ∪ G.blowupData.pairData.psiLePart 1

def IsSecondBlowupMultiple (m' : ℕ) : Prop := 0 < m' ∧ G.tauMult * G.deltaDiffMult ∣ m'

def SecondBlowupOpenInModel (m' : ℕ) (J'₀ : IdealSheaf k K) : Prop :=
  IsFrameSupportedIdeal W β J'₀ ∧ IsOpenSubspace (G.secondBlowupGlued m') (normalizedBlowup W J'₀) ∧ tube W β (G.secondBlowupGlued m') = tube W β G.blowupData.pairData.chiOrPsiLeOnePart

end GluingDivisorData

structure GluingSecondBlowupData (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) where
  divisorData : GluingDivisorData D X W β
  secondMult : ℕ
  secondModelIdeal : IdealSheaf k K
  isSecondBlowupMultiple : divisorData.IsSecondBlowupMultiple secondMult
  secondBlowupOpenInModel : divisorData.SecondBlowupOpenInModel secondMult secondModelIdeal

namespace GluingSecondBlowupData
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (G : GluingSecondBlowupData D X W β)

def pairData : GluingPairData D X W β := G.divisorData.blowupData.pairData

def secondBlowupGlued : Model k K := G.divisorData.secondBlowupGlued G.secondMult
def centreBlowup : Model k K := G.divisorData.centreBlowup
def secondBlowupCentre : IdealSheaf k K := G.divisorData.secondBlowupCentre G.secondMult

def mergeBlowup : Model k K := G.divisorData.blowupData.mergeBlowup

def chiPsiGeThreePart : Model k K := G.pairData.chiNonnegPart₀ ∩ G.pairData.psiGePart 3

def mergeBlowupOverOverlap : Model k K := preimageModel G.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁)
end GluingSecondBlowupData

def MirrorGluingConstants {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (G G' : GluingSecondBlowupData D X W β) (C₂ N' : ℕ) : Prop :=
  0 < C₂ ∧ 0 < N' ∧ (G.pairData.pψ (19/5)).N ∣ N' * C₂ ∧ (G.pairData.pψ (16/5)).N ∣ N' * C₂ ∧
    ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W G.secondModelIdeal w.pt < (C₂ : ℝ) / 5 ∧ negLogIdealNorm W G'.secondModelIdeal w.pt < (C₂ : ℝ) / 5

structure GluingTwoSidedData (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) where
  side : GluingSecondBlowupData D X W β
  mirrorSide : GluingSecondBlowupData D X W β
  isMirror : side.pairData.IsMirror mirrorSide.pairData
  modelIdealValBound : ℕ
  gluingExponent : ℕ
  mirrorGluingConstants : MirrorGluingConstants side mirrorSide modelIdealValBound gluingExponent

namespace GluingTwoSidedData
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (E : GluingTwoSidedData D X W β)

def pairData : GluingPairData D X W β := E.side.pairData

def expHigh : ℕ := E.gluingExponent * E.modelIdealValBound / (E.pairData.pψ (19/5)).N
def expLow : ℕ := E.gluingExponent * E.modelIdealValBound / (E.pairData.pψ (16/5)).N

def numIdeal₀ : IdealSheaf k K := powIdeal (E.pairData.pψm (19/5)).J₂ E.expHigh
def denIdeal₀ : IdealSheaf k K := powIdeal (E.pairData.pψm (19/5)).J₁ E.expHigh

def numIdeal₁ : IdealSheaf k K := powIdeal (mulIdeal (E.pairData.pψ (16/5)).J₁ (E.pairData.pψm (16/5)).J₂) E.expLow
def denIdeal₁ : IdealSheaf k K := powIdeal (mulIdeal (E.pairData.pψ (16/5)).J₂ (E.pairData.pψm (16/5)).J₁) E.expLow

def sumIdeal₀ : IdealSheaf k K := addIdeal (mulIdeal (powIdeal E.side.secondModelIdeal E.gluingExponent) E.denIdeal₀) E.numIdeal₀
def sumIdeal₁ : IdealSheaf k K := addIdeal (mulIdeal (powIdeal E.mirrorSide.secondModelIdeal E.gluingExponent) E.denIdeal₁) E.numIdeal₁

def gluingIdeal : IdealSheaf k K := mulIdeal (mulIdeal (mulIdeal (mulIdeal (mulIdeal E.sumIdeal₀ E.sumIdeal₁) E.numIdeal₀) E.denIdeal₀) E.numIdeal₁) E.denIdeal₁
def gluedModel : Model k K := normalizedBlowup W E.gluingIdeal

def secondBlowup₀ : Model k K := E.side.secondBlowupGlued
def secondBlowup₁ : Model k K := E.mirrorSide.secondBlowupGlued
def chiOrPsiLeOnePart₀ : Model k K := E.side.pairData.chiOrPsiLeOnePart
def chiOrPsiLeOnePart₁ : Model k K := E.mirrorSide.pairData.chiOrPsiLeOnePart

def psiLeLowPart : Model k K := effectiveLocus W (E.pairData.pψ (16/5)).neg E.secondBlowup₀
def psiGeHighPart : Model k K := effectiveLocus W (E.pairData.pψ (19/5)) E.secondBlowup₁

def middlePart : Model k K :=
  effectiveLocus W E.pairData.pχ (effectiveLocus W (E.pairData.pψ 3) (effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap))
def middleBlowup : Model k K := normalizedBlowup E.middlePart (pullback W (mulIdeal E.sumIdeal₀ E.sumIdeal₁))

def coveredSet : Set (AnalyticFrameLocus W β) :=
  (tube W β E.chiOrPsiLeOnePart₀ ∩ {w | E.pairData.ψ w ≤ 16/5}) ∪ {w | 0 ≤ E.pairData.χ w ∧ 3 ≤ E.pairData.ψ w ∧ E.pairData.ψ w ≤ 4} ∪
    (tube W β E.chiOrPsiLeOnePart₁ ∩ {w | 19/5 ≤ E.pairData.ψ w})
end GluingTwoSidedData

end

end Foliation.Curves.GlobalStep
