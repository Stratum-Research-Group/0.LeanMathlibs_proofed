import Foliation.Curves.GlobalStep.GluingConstructionData

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

def StrongSeeingOfNeg : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p p' : IdealQuotientPresentation k K, p'.N = p.N →
      SeesPresentationStrongly W β V p p' →
        p.neg.toFun W β = (fun w => - p.toFun W β w) ∧ SeesPresentationStrongly W β V p.neg (IdealQuotientPresentation.negMin p p')

def SeparatingFunctionsForCompactUnion : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ Kc₀ Kc₁ : Set (AnalyticFrameLocus W β), IsCompact Kc₀ → IsCompact Kc₁ →
    ∀ W₀ V₀ W₁ V₁ : Model k K, IsPreGoodStructureNear D X W β Kc₀ W₀ V₀ → IsPreGoodStructureNear D X W β Kc₁ W₁ V₁ →
      (Kc₀ ⊆ interiorTube W β V₀ ∧ Kc₁ ⊆ interiorTube W β V₁ ∧ IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) ∧
        IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀) ∧
        Disjoint ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀)) ∧
      (∃ ψ ∈ rationalIdealFunctions W β, (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₁, ψ w < 0) ∧ ∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, 7 < ψ w) ∧
      ∀ ψ ∈ rationalIdealFunctions W β, (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₁, ψ w < 0) → (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, 7 < ψ w) →
        IsCompact ((Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 7}) ∧
        (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 7} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁ ∧
        ∃ χ ∈ rationalIdealFunctions W β, (∀ w ∈ (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 7}, 0 < χ w) ∧
          {w | 0 ≤ χ w} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁

def SharedPresentationsStructuresExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ Kc₀ Kc₁ : Set (AnalyticFrameLocus W β), IsCompact Kc₀ → IsCompact Kc₁ →
    ∀ W₀ V₀ W₁ V₁ : Model k K, IsPreGoodStructureNear D X W β Kc₀ W₀ V₀ → IsPreGoodStructureNear D X W β Kc₁ W₁ V₁ →
    ∀ ψ χ : AnalyticFrameLocus W β → ℝ, ψ ∈ rationalIdealFunctions W β → χ ∈ rationalIdealFunctions W β →
      (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₁, ψ w < 0) → (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, 7 < ψ w) →
      (∀ w ∈ Kc₀ ∪ Kc₁, 0 ≤ ψ w → ψ w ≤ 7 → 0 < χ w) → {w | 0 ≤ χ w} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁ →
        ∃ G : GluingPairData D X W β, G.compactSet₀ = Kc₀ ∧ G.compactSet₁ = Kc₁ ∧ G.ψ = ψ ∧ G.χ = χ ∧
          LiesOver (normalizedBlowup W G.modelIdeal₀) W₀ ∧ LiesOver (normalizedBlowup W G.modelIdeal₁) W₁ ∧
          G.structureSpace₀ = preimageModel (normalizedBlowup W G.modelIdeal₀) V₀ ∧ G.structureSpace₁ = preimageModel (normalizedBlowup W G.modelIdeal₁) V₁ ∧
          tube W β G.structureSpace₀ = tube W β V₀ ∧ tube W β G.structureSpace₁ = tube W β V₁

def TubeOfChiPartEqNonnegLocus : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingPairData D X W β, tube W β G.chiNonnegPart₀ = {w | 0 ≤ G.χ w} ∧ tube W β G.chiNonnegPart₁ = {w | 0 ≤ G.χ w}

def JoinBlowupMinDeltaPreGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingPairData D X W β, G.PreimageOpenAndAgreeOverB ∧ (∃ m₀ : ℕ, G.IsDeltaCartierMultiple m₀) ∧
      ∀ m₀ : ℕ, G.IsDeltaCartierMultiple m₀ → ∃ C₀₀ : ℕ, ∀ C₀ : ℕ, C₀₀ ≤ C₀ →
        G.MergeIdealCosuppOverB m₀ C₀ ∧ (∃ W01 : Model k K, G.MergeBlowupPreGoodInModel m₀ C₀ W01) ∧ ∃ a : IdealSheaf k K, G.MergeBlowupIsNormalizedBlowupOfChiPart m₀ C₀ a

def DeltaDifferenceEffectiveQCartier : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingBlowupData D X W β, (∃ (N : ℕ) (Ih : IdealSheaf k K), G.IsDeltaDiffIdeal N Ih) ∧
      ∀ (N : ℕ) (Ih : IdealSheaf k K), G.IsDeltaDiffIdeal N Ih → ∀ w : AnalyticFrameLocus W β, 0 ≤ G.pairData.χ w → 0 ≤ G.deltaDiffVal N Ih w

def DeltaDifferenceBoundedPushforwardIdeal : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingBlowupData D X W β, ∀ (N : ℕ) (Ih : IdealSheaf k K), G.IsDeltaDiffIdeal N Ih →
      (∃ C : ℚ, G.DeltaDiffValBound N Ih C) ∧
      (∀ C : ℚ, G.DeltaDiffValBound N Ih C → ∀ R ∈ G.mergeBlowup, ∀ e bR : K, e ≠ 0 → Ih R = spanIn R {e} →
        pullback W β R = spanIn R {bR} → bR ^ (N * C.num.toNat) / e ^ C.den ∈ R) ∧
      (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → G.TwistedPowIdealCondition Ih M) ∧
      ∀ M : ℕ, G.TwistedPowIdealCondition Ih M → ∃ C₁ : ℚ, G.CentreValBound Ih M C₁

def TruncatedFunctionBracketIdealsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingBlowupData D X W β, ∀ (N : ℕ) (Ih : IdealSheaf k K) (C : ℚ) (M : ℕ) (C₁ : ℚ),
      G.IsDeltaDiffIdeal N Ih → G.DeltaDiffValBound N Ih C → G.TwistedPowIdealCondition Ih M → G.CentreValBound Ih M C₁ →
        (∃ (m : ℕ) (Iτ Ib : IdealSheaf k K), G.IsTauAndBIdeals C C₁ m Iτ Ib) ∧
        ∀ (m : ℕ) (Iτ Ib : IdealSheaf k K), G.IsTauAndBIdeals C C₁ m Iτ Ib →
          ∃ aT aTp : IdealSheaf k K, IsTwistedBracketPower D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ m G.mergeCentre Iτ aT ∧
            IsTwistedBracketPower D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ m (G.twistedPowIdeal Ih M) Iτ aTp

def BracketPushforwardIntegralClosureBound : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingDivisorData D X W β,
      (∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, G.twistedTauBracket R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (powIdeal G.tauBracket G.twistExp R)) ∧
      ∀ w : AnalyticFrameLocus W β, 0 ≤ G.blowupData.pairData.χ w →
        (G.twistExp : ℝ) * G.tauBracketVal w ≤ G.twistedTauBracketVal w ∧ (G.twistExp : ℝ) * G.tauBracketValMin w ≤ G.twistedTauBracketValMin w ∧ 0 ≤ G.defectFun w

def SecondBlowupIdealsInvertible : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingDivisorData D X W β, (∃ m' : ℕ, G.IsSecondBlowupMultiple m') ∧ ∀ m' : ℕ, G.IsSecondBlowupMultiple m' →
      (∀ w : AnalyticFrameLocus W β, 0 ≤ G.blowupData.pairData.χ w →
        negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal w.pt = G.tauMult * G.tauBracketValMin w ∧ negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal w.pt = G.tauMult * G.twistedTauBracketValMin w) ∧
      (∀ R ∈ G.centreBlowup, IsPrincipalAt (pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal)) R ∧
        IsPrincipalAt (pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal)) R) ∧
      (∀ R ∈ G.centreBlowup, ∀ e₁ e₂ : K, e₁ ≠ 0 → pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) R = spanIn R {e₁} →
        pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R = spanIn R {e₂} → e₂ / e₁ ^ G.twistExp ∈ R) ∧
      (∀ R ∈ G.centreBlowup, IsPrincipalAt (G.defectIdeal m') R ∧ IsPrincipalAt (G.tauPowIdeal m') R) ∧
      ∀ R ∈ normalizedBlowup G.centreBlowup (G.secondBlowupCentre m'), IsPrincipalAt (pullback G.centreBlowup (G.secondBlowupCentre m')) R

def SecondBlowupOpenInBModelSameTube : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingDivisorData D X W β, ∀ m' : ℕ, G.IsSecondBlowupMultiple m' →
      (IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal ∧ IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal ∧ IsCoherentIdeal G.centreBlowup (G.secondBlowupCentre m') ∧
        IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal (pullback W β) ∧ IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal (pullback W β) ∧
        IsCosupportedIn G.centreBlowup (G.secondBlowupCentre m') (pullback W β)) ∧
      (∀ R ∈ G.blowupData.pairData.chiNonnegPart₀ ∩ G.blowupData.pairData.psiLePart 1, (1 : K) ∈ G.firstCentreIdeal R ∧ (1 : K) ∈ G.secondCentreIdeal R) ∧
      (∀ R ∈ G.centreBlowup, (∃ R₀ ∈ G.blowupData.pairData.psiLePart 1, Dominates R R₀) → (1 : K) ∈ G.secondBlowupCentre m' R) ∧
      LiesOver (G.secondBlowupGlued m') G.blowupData.pairData.chiOrPsiLeOnePart ∧ ∃ J'₀ : IdealSheaf k K, G.SecondBlowupOpenInModel m' J'₀

def SecondBlowupPreGoodDeltaSubEta : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingSecondBlowupData D X W β,
      IsPreGood D X (normalizedBlowup W G.secondModelIdeal) G.secondBlowupGlued ∧
      (∀ R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre, ∀ e₃ : K, e₃ ≠ 0 → pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} →
        ∀ R₀ ∈ G.pairData.structureSpace₀, Dominates R R₀ → ∀ g₀ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ g₀ →
          IsDeltaLocalEquation D X (normalizedBlowup W G.secondModelIdeal) G.secondMult R (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃)) ∧
      ∀ R ∈ G.pairData.psiLePart 1, ∀ g₀ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R g₀ →
        IsDeltaLocalEquation D X (normalizedBlowup W G.secondModelIdeal) G.divisorData.tauMult R g₀

def SecondBlowupAgreesWithJoinInMiddle : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingSecondBlowupData D X W β,
      preimageModel G.secondBlowupGlued G.chiPsiGeThreePart = preimageModel G.mergeBlowup G.chiPsiGeThreePart ∧
      (∀ R ∈ preimageModel G.mergeBlowup G.chiPsiGeThreePart, R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre ∧ ∀ e₃ e : K, e ≠ 0 → pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} →
        G.divisorData.deltaDiffIdeal R = spanIn R {e} → IsUnitIn R (e₃ / e ^ (G.secondMult / G.divisorData.deltaDiffMult))) ∧
      ∀ w : AnalyticFrameLocus W β, 0 ≤ G.pairData.χ w → 3 ≤ G.pairData.ψ w → G.divisorData.tauMinDefect w = G.divisorData.deltaDiffVal w

def MirrorDataExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    (∀ G : GluingPairData D X W β, ∃ G' : GluingPairData D X W β, G.IsMirror G') ∧
    ∀ G G' : GluingBlowupData D X W β, G.pairData.IsMirror G'.pairData →
      G'.pairData.preimageChiNonnegPart₀ = G.pairData.preimageChiNonnegPart₁ ∧ G'.pairData.preimageChiNonnegPart₁ = G.pairData.preimageChiNonnegPart₀ ∧
      preimageModel G.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) = preimageModel G'.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) ∧
      tube W β (preimageModel G.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁)) = {w | 0 ≤ G.pairData.χ w}

def GluingIdealsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    (∀ G G' : GluingSecondBlowupData D X W β, G.pairData.IsMirror G'.pairData → ∃ C₂ N' : ℕ, MirrorGluingConstants G G' C₂ N') ∧
    ∀ E : GluingTwoSidedData D X W β,
      IsFrameSupportedIdeal W β E.numIdeal₀ ∧ IsFrameSupportedIdeal W β E.denIdeal₀ ∧ IsFrameSupportedIdeal W β E.numIdeal₁ ∧ IsFrameSupportedIdeal W β E.denIdeal₁ ∧
      (∀ R ∈ E.pairData.structureSpace₀ ∪ E.pairData.structureSpace₁, IsPrincipalAt (pullback W E.numIdeal₀) R ∧ IsPrincipalAt (pullback W E.denIdeal₀) R ∧
        IsPrincipalAt (pullback W E.numIdeal₁) R ∧ IsPrincipalAt (pullback W E.denIdeal₁) R) ∧
      (∀ w : AnalyticFrameLocus W β,
        ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) * max 0 (19/5 - E.pairData.ψ w) = negLogIdealNorm W E.numIdeal₀ w.pt - negLogIdealNorm W E.denIdeal₀ w.pt ∧
        ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) * max 0 (E.pairData.ψ w - 16/5) = negLogIdealNorm W E.numIdeal₁ w.pt - negLogIdealNorm W E.denIdeal₁ w.pt) ∧
      IsFrameSupportedIdeal W β E.gluingIdeal

def CommonCentreOnOverlap : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ E : GluingTwoSidedData D X W β, ∀ w : AnalyticFrameLocus W β, 0 ≤ E.pairData.χ w → 3 ≤ E.pairData.ψ w → E.pairData.ψ w ≤ 4 →
      ∃ R : Subalgebra k K, w.pt.HasCenter R ∧ R ∈ E.secondBlowup₀ ∧ R ∈ E.secondBlowup₁ ∧ R ∈ E.side.mergeBlowupOverOverlap ∧
        ∀ R' ∈ E.secondBlowup₀ ∪ E.secondBlowup₁ ∪ E.side.mergeBlowupOverOverlap, w.pt.HasCenter R' → R' = R

def GluedModelIsStructure : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ E : GluingTwoSidedData D X W β,
      (∀ w : AnalyticFrameLocus W β, ∀ R ∈ E.gluedModel, w.pt.HasCenter R →
        (E.pairData.ψ w ≤ 18/5 → ∃ R' ∈ normalizedBlowup W E.side.secondModelIdeal, Dominates R R') ∧
        (17/5 ≤ E.pairData.ψ w → ∃ R' ∈ normalizedBlowup W E.mirrorSide.secondModelIdeal, Dominates R R')) ∧
      (tube W β E.psiLeLowPart = tube W β E.chiOrPsiLeOnePart₀ ∩ {w | E.pairData.ψ w ≤ 16/5} ∧ LiesOver E.psiLeLowPart E.gluedModel ∧
        ∀ w ∈ tube W β E.psiLeLowPart, ∀ R ∈ E.psiLeLowPart, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') ∧
      (tube W β E.psiGeHighPart = tube W β E.chiOrPsiLeOnePart₁ ∩ {w | 19/5 ≤ E.pairData.ψ w} ∧ LiesOver E.psiGeHighPart E.gluedModel ∧
        ∀ w ∈ tube W β E.psiGeHighPart, ∀ R ∈ E.psiGeHighPart, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') ∧
      (tube W β E.middlePart = {w | 0 ≤ E.pairData.χ w ∧ 3 ≤ E.pairData.ψ w ∧ E.pairData.ψ w ≤ 4} ∧
        IsInvariantIdeal D X E.side.divisorData.blowupData.mergeModel E.middlePart (pullback W (mulIdeal E.sumIdeal₀ E.sumIdeal₁)) ∧
        (∃ W'' : Model k K, IsFrameBlowupModel W β W'' ∧ IsOpenSubspace E.middleBlowup W'' ∧ IsPreGood D X W'' E.middleBlowup) ∧
        LiesOver E.middleBlowup E.gluedModel ∧
        ∀ w ∈ tube W β E.middlePart, ∀ R ∈ E.middleBlowup, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') ∧
      (∃ Vst : Model k K, IsPreGood D X E.gluedModel Vst ∧ E.coveredSet ⊆ tube W β Vst) ∧
      E.coveredSet ∈ nhdsSet E.pairData.compactUnion ∧ ∃ Vst : Model k K, IsPreGoodStructureNear D X W β E.pairData.compactUnion E.gluedModel Vst

def StructureOfCompactUnion : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ Kc₀ Kc₁ : Set (AnalyticFrameLocus W β), IsCompact Kc₀ → IsCompact Kc₁ →
    ∀ W₀ V₀ W₁ V₁ : Model k K, IsPreGoodStructureNear D X W β Kc₀ W₀ V₀ → IsPreGoodStructureNear D X W β Kc₁ W₁ V₁ →
      ∃ W' V' : Model k K, IsPreGoodStructureNear D X W β (Kc₀ ∪ Kc₁) W' V'

abbrev CompactUnionHasStructure : Prop := StructureOfCompactUnion.{u}

theorem seven_sub_mem_psiThresholds : ∀ q ∈ psiThresholds, 7 - q ∈ psiThresholds := by
  intro q hq
  simp only [psiThresholds, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem used_values_mem_psiThresholds : (1 : ℚ) ∈ psiThresholds ∧ (2 : ℚ) ∈ psiThresholds ∧ (3 : ℚ) ∈ psiThresholds ∧ (4 : ℚ) ∈ psiThresholds ∧ (6 : ℚ) ∈ psiThresholds ∧
    (16/5 : ℚ) ∈ psiThresholds ∧ (19/5 : ℚ) ∈ psiThresholds := by
  simp only [psiThresholds, Finset.mem_insert, Finset.mem_singleton]; norm_num

end Foliation.Curves.GlobalStep
