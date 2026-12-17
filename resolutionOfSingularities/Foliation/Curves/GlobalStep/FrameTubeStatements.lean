import Foliation.Curves.GlobalStep.FramesInvariantIdealsPresentations

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

def BModelIsModelDominatesBoth : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ J : IdealSheaf k K, IsFrameSupportedIdeal W β J →
      (IsPrincipalizingBlowupModel D X (normalizedBlowup W J) ∧ ∀ R : Subalgebra k K, (R ∈ W ∧ (1 : K) ∈ β R) ↔ (R ∈ normalizedBlowup W J ∧ (1 : K) ∈ pullback W β R)) ∧
      (∀ J' : IdealSheaf k K, IsFrameSupportedIdeal W β J' →
        LiesOver (normalizedBlowup W (mulIdeal J J')) (normalizedBlowup W J) ∧ LiesOver (normalizedBlowup W (mulIdeal J J')) (normalizedBlowup W J') ∧
        ∀ W' : Model k K, IsNormalVariety W' → LiesOver W' (normalizedBlowup W J) → LiesOver W' (normalizedBlowup W J') → LiesOver W' (normalizedBlowup W (mulIdeal J J'))) ∧
      ∃ N : ℕ, ∀ R ∈ W, powIdeal β N R ⊆ J R

def IdealValueContinuousOnCompactSpace : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
      (∀ J : IdealSheaf k K, IsCoherentIdeal W J → Continuous (fun w : AnalyticFrameLocus W β => idealNorm W J w.pt)) ∧
      CompactSpace (AnalyticFrameLocus W β) ∧ T2Space (AnalyticFrameLocus W β) ∧ ∀ w : AnalyticFrameLocus W β, (1 : K) ∈ β w.pt.R

def UniqueCentreOnBModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ J : IdealSheaf k K, IsFrameSupportedIdeal W β J →
      (∀ w : AnalyticFrameLocus W β, ∃! R, R ∈ normalizedBlowup W J ∧ w.pt.HasCenter R) ∧
      (∀ w : AnalyticFrameLocus W β, ∀ R' ∈ normalizedBlowup W J, w.pt.HasCenter R' → ∀ R ∈ W, w.pt.HasCenter R → Dominates R' R) ∧
      ∀ I : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup W J) I → Continuous (fun w : AnalyticFrameLocus W β => idealNorm (normalizedBlowup W J) I w.pt)

def TubeOpenClosedAndPreimage : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
      (∀ W' : Model k K, IsFrameBlowupModel W β W' →
        (∀ I : IdealSheaf k K, IsCoherentIdeal W' I → IsOpen (tube W β {R | R ∈ W' ∧ (1 : K) ∉ I R})) ∧
        ∀ V : Model k K, IsOpenSubspace V W' → IsClosed (tube W β V)) ∧
      (∀ W' W'' : Model k K, IsFrameBlowupModel W β W' → IsFrameBlowupModel W β W'' → LiesOver W'' W' →
        ∀ S : Model k K, S ⊆ W' → tube W β (preimageModel W'' S) = tube W β S) ∧
      (∀ w : SeminormPoint k K, w.R ∈ W → (1 : K) ∈ β w.R → (∃ R ∈ W, w.HasCenter R) → 0 < idealNorm W β w → idealNorm W β w < 1 →
        (∃ w' ∈ analyticFrameSet W β, ∃ t : ℝ, 0 < t ∧ IsRpow w w' t ∧ ∀ R, w'.HasCenter R ↔ w.HasCenter R) ∧
        ∀ w₁ ∈ analyticFrameSet W β, ∀ w₂ ∈ analyticFrameSet W β, (∃ t : ℝ, 0 < t ∧ IsRpow w w₁ t) → (∃ t : ℝ, 0 < t ∧ IsRpow w w₂ t) → w₁ = w₂) ∧
      ∀ W' : Model k K, IsFrameBlowupModel W β W' → ∀ R ∈ W', (1 : K) ∉ pullback W β R →
        ∃ w : AnalyticFrameLocus W β, w.pt.HasCenter R ∧ IsDivisorialPoint w.pt

def RationalFunctionsContinuousBounded : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
      (∀ ψ ∈ rationalIdealFunctions W β, Continuous ψ) ∧ negLogIdealNormOnLocus W β W β = (fun _ => 1) ∧ (∀ q : ℚ, (fun _ => (q : ℝ)) ∈ rationalIdealFunctions W β) ∧
      ∀ J : IdealSheaf k K, IsFrameSupportedIdeal W β J → ∃ N : ℕ, ∀ w : AnalyticFrameLocus W β, 0 ≤ negLogIdealNormOnLocus W β W J w ∧ negLogIdealNormOnLocus W β W J w ≤ N

def RationalFunctionLatticeDense : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
      (∀ ψ : AnalyticFrameLocus W β → ℝ, ψ ∈ rationalIdealFunctions W β ↔ ∃ p : IdealQuotientPresentation k K, p.IsFrameSupported W β ∧ ψ = p.toFun W β) ∧
      (∀ ψ ∈ rationalIdealFunctions W β, ∀ ψ' ∈ rationalIdealFunctions W β, ψ ⊓ ψ' ∈ rationalIdealFunctions W β ∧ ψ ⊔ ψ' ∈ rationalIdealFunctions W β) ∧
      (∀ p p' : IdealQuotientPresentation k K, p.IsFrameSupported W β → p'.IsFrameSupported W β → p.N = p'.N →
        (IdealQuotientPresentation.minPair p p').IsFrameSupported W β ∧ (IdealQuotientPresentation.minPair p p').toFun W β = fun w => min (p.toFun W β w) (p'.toFun W β w)) ∧
      (∀ w w' : AnalyticFrameLocus W β, w ≠ w' → ∃ ψ ∈ rationalIdealFunctions W β, ψ w ≠ ψ w') ∧
      ∀ f : AnalyticFrameLocus W β → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ rationalIdealFunctions W β, ∀ w, |f w - ψ w| < ε

def IdealExtensionFromOpenToBModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ J : IdealSheaf k K, IsFrameSupportedIdeal W β J → ∀ V : Model k K, IsOpenSubspace V (normalizedBlowup W J) →
    ∀ c : IdealSheaf k K, IsCoherentIdeal V c → IsCosupportedIn V c (pullback W β) →
      ∃ dd₀ : ℕ, ∀ dd : ℕ, dd₀ ≤ dd →
        IsFrameSupportedIdeal W β (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) ∧
        (∀ R ∈ normalizedBlowup W J, pullback W (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) R =
          mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c) R) ∧
        normalizedBlowup (normalizedBlowup W J) (extendByClosure V c) = normalizedBlowup W (mulIdeal J (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c)))) ∧
        IsOpenSubspace (normalizedBlowup V c) (normalizedBlowup W (mulIdeal J (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))))) ∧
        (∀ w : AnalyticFrameLocus W β, idealNorm W (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) w.pt =
          idealNorm W J w.pt ^ dd * idealNorm (normalizedBlowup W J) (extendByClosure V c) w.pt) ∧
        ∀ w ∈ tube W β V, idealNorm V c w.pt * idealNorm W J w.pt ^ dd =
          idealNorm W (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) w.pt

def LocalEquationValueOfPresentation : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p : IdealQuotientPresentation k K, SeesPresentation W β V p →
    ∀ w ∈ tube W β V, ∀ R ∈ V, w.pt.HasCenter R → ∀ e₁ e₂ : K, e₁ ≠ 0 → e₂ ≠ 0 →
      pullback W p.J₁ R = spanIn R {e₁} → pullback W p.J₂ R = spanIn R {e₂} →
        e₁ / e₂ ∈ w.pt.R ∧ IsUnitIn w.pt.R (e₁ / e₂) ∧ w.pt.v (e₁ / e₂) = w.pt.v e₁ / w.pt.v e₂ ∧
        (p.N : ℝ) * p.toFun W β w = - Real.log (w.pt.v e₁) + Real.log (w.pt.v e₂)

def SeesPassesToDominatingNormal : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p : IdealQuotientPresentation k K, SeesPresentation W β V p →
    ∀ V' : Model k K, (∀ R' ∈ V', IsPoint R') → LiesOver V' V →
      SeesPresentation W β V' p ∧ preimageModel V' (effectiveLocus W p V) ⊆ effectiveLocus W p V' ∧
      ∀ p' : IdealQuotientPresentation k K, SeesPresentationStrongly W β V p p' → SeesPresentationStrongly W β V' p p' ∧
        ∀ R' ∈ V', (∃ q : K, IsPresentationLocalEquation W p R' q ∧ q ∈ R') ∨ (∃ q : K, IsPresentationLocalEquation W p R' q ∧ q⁻¹ ∈ R')

def StrongSeeingSplitsBySign : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p p' : IdealQuotientPresentation k K, SeesPresentationStrongly W β V p p' →
      (∀ R ∈ V, (∃ q : K, IsPresentationLocalEquation W p R q ∧ q ∈ R) ∨ (∃ q : K, IsPresentationLocalEquation W p R q ∧ q⁻¹ ∈ R)) ∧
      V = effectiveLocus W p V ∪ effectiveLocus W p.neg V ∧
      tube W β (effectiveLocus W p V) = tube W β V ∩ {w | 0 ≤ p.toFun W β w}

def MinPresentationBlowupPreGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsPreGood D X W' V →
    ∀ p p' : IdealQuotientPresentation k K, SeesPresentation W β V p → SeesPresentation W β V p' → p.N = p'.N →
      IsCosupportedInNonGoodLocus D X V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁))) ∧
      IsCosupportedIn V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁))) (pullback W β) ∧
      IsInvariantIdeal D X W' V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁))) ∧
      ∃ W'' : Model k K, IsFrameBlowupModel W β W'' ∧
        IsOpenSubspace (normalizedBlowup V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)))) W'' ∧
        IsPreGood D X W'' (normalizedBlowup V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)))) ∧
        tube W β (normalizedBlowup V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)))) =
          tube W β V ∧
        SeesPresentation W β (normalizedBlowup V (addIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (mulIdeal (pullback W p.J₂) (pullback W p'.J₁))))
          (IdealQuotientPresentation.minPair p p') ∧
        (IdealQuotientPresentation.minPair p p').toFun W β = fun w => min (p.toFun W β w) (p'.toFun W β w)

def StructureRefinementSeesFamily : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ Kc : Set (AnalyticFrameLocus W β), IsCompact Kc → ∀ W' V : Model k K, IsPreGoodStructureNear D X W β Kc W' V →
    ∀ (n : ℕ) (Ψ : Fin n → IdealQuotientPresentation k K), (∀ i, (Ψ i).IsFrameSupported W β) →
      ∃ W'' V'' : Model k K, IsPreGoodStructureNear D X W β Kc W'' V'' ∧ LiesOver W'' W' ∧ V'' = preimageModel W'' V ∧
        tube W β V'' = tube W β V ∧ SeesPresentation W β V'' (frameIdealPresentation β) ∧ ∀ i, SeesPresentationStrongly W β V'' (Ψ i) (Ψ i).minZero

def JoinOfPreGoodOpensPreGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ J₀ J₁ : IdealSheaf k K, IsFrameSupportedIdeal W β J₀ → IsFrameSupportedIdeal W β J₁ →
    ∀ V₀ V₁ : Model k K, IsPreGood D X (normalizedBlowup W J₀) V₀ → IsPreGood D X (normalizedBlowup W J₁) V₁ →
      SeesPresentation W β V₀ (frameIdealPresentation β) → SeesPresentation W β V₁ (frameIdealPresentation β) →
    ∀ m : ℕ, 0 < m → (∀ R ∈ V₀, ∃ G : K, IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R G) →
      (∀ R ∈ V₁, ∃ G : K, IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R G) →
      (∀ R ∈ joinOpen W J₀ J₁ V₀ V₁, (1 : K) ∈ pullback W β R → ∀ R₀ ∈ V₀, Dominates R R₀ → ∀ R₁ ∈ V₁, Dominates R R₁ →
        ∀ G₀ G₁ : K, IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R₀ G₀ → IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R₁ G₁ → IsUnitIn R (G₁ / G₀)) ∧
      ∃ C₀₀ : ℕ, ∀ C₀ : ℕ, C₀₀ ≤ C₀ →
        IsCoherentIdeal (joinOpen W J₀ J₁ V₀ V₁) (deltaComparisonIdeal D X W β J₀ J₁ V₀ V₁ m C₀) ∧
        IsCosupportedIn (joinOpen W J₀ J₁ V₀ V₁) (deltaComparisonIdeal D X W β J₀ J₁ V₀ V₁ m C₀) (pullback W β) ∧
        ∃ W'' : Model k K, IsFrameBlowupModel W β W'' ∧
          IsOpenSubspace (normalizedBlowup (joinOpen W J₀ J₁ V₀ V₁) (deltaComparisonIdeal D X W β J₀ J₁ V₀ V₁ m C₀)) W'' ∧
          IsPreGood D X W'' (normalizedBlowup (joinOpen W J₀ J₁ V₀ V₁) (deltaComparisonIdeal D X W β J₀ J₁ V₀ V₁ m C₀)) ∧
          ∀ R'' ∈ normalizedBlowup (joinOpen W J₀ J₁ V₀ V₁) (deltaComparisonIdeal D X W β J₀ J₁ V₀ V₁ m C₀),
          ∀ R₀ ∈ V₀, Dominates R'' R₀ → ∀ R₁ ∈ V₁, Dominates R'' R₁ →
          ∀ G₀ G₁ : K, IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R₀ G₀ → IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R₁ G₁ →
            (G₁ / G₀ ∈ R'' ∨ G₀ / G₁ ∈ R'') ∧
            (G₁ / G₀ ∈ R'' → IsDeltaLocalEquation D X W'' m R'' G₀) ∧ (G₀ / G₁ ∈ R'' → IsDeltaLocalEquation D X W'' m R'' G₁)

end Foliation.Curves.GlobalStep
