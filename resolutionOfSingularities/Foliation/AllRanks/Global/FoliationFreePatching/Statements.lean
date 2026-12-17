import Foliation.Curves.GlobalStep.CompactUnionStructureStatements

namespace Foliation.AllRanks.Global.FoliationFreePatching
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsStructureNear (W : Model k K) (β : IdealSheaf k K) (Kc : Set (AnalyticFrameLocus W β)) (W' V : Model k K) : Prop :=
  IsFrameBlowupModel W β W' ∧ IsOpenSubspace V W' ∧ tube W β V ∈ nhdsSet Kc

def presPosPart (p p' : IdealQuotientPresentation k K) : IdealQuotientPresentation k K := ⟨mulIdeal p.J₁ p'.J₂, mulIdeal p.J₂ p'.J₁, p.N⟩

def cutOffIdeal (W : Model k K) (p : IdealQuotientPresentation k K) (C : ℕ) : IdealSheaf k K :=
  fun R => spanIn R {x | ∃ q : K, IsPresentationLocalEquation W p R q ∧ x = q ^ (C / p.N)}

def cutOffIdealPos (W : Model k K) (p p' : IdealQuotientPresentation k K) (C : ℕ) : IdealSheaf k K := cutOffIdeal W (presPosPart p p') C

def cutOffIdealNeg (W : Model k K) (p' : IdealQuotientPresentation k K) (C : ℕ) : IdealSheaf k K := cutOffIdeal W p'.neg C

end

def ExtendsIdealToModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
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

def PresentationValueAtLocalEquation : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p : IdealQuotientPresentation k K, SeesPresentation W β V p →
    ∀ w ∈ tube W β V, ∀ R ∈ V, w.pt.HasCenter R → ∀ e₁ e₂ : K, e₁ ≠ 0 → e₂ ≠ 0 →
      pullback W p.J₁ R = spanIn R {e₁} → pullback W p.J₂ R = spanIn R {e₂} →
        e₁ / e₂ ∈ w.pt.R ∧ IsUnitIn w.pt.R (e₁ / e₂) ∧ w.pt.v (e₁ / e₂) = w.pt.v e₁ / w.pt.v e₂ ∧
        (p.N : ℝ) * p.toFun W β w = - Real.log (w.pt.v e₁) + Real.log (w.pt.v e₂)

def SeeingPassesToNormalDominating : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p : IdealQuotientPresentation k K, SeesPresentation W β V p →
    ∀ V' : Model k K, (∀ R' ∈ V', IsPoint R') → LiesOver V' V →
      SeesPresentation W β V' p ∧ preimageModel V' (effectiveLocus W p V) ⊆ effectiveLocus W p V' ∧
      ∀ p' : IdealQuotientPresentation k K, SeesPresentationStrongly W β V p p' → SeesPresentationStrongly W β V' p p' ∧
        ∀ R' ∈ V', (∃ q : K, IsPresentationLocalEquation W p R' q ∧ q ∈ R') ∨ (∃ q : K, IsPresentationLocalEquation W p R' q ∧ q⁻¹ ∈ R')

def NonnegLocusPreimageEq : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p p' : IdealQuotientPresentation k K, SeesPresentationStrongly W β V p p' →
    ∀ V' : Model k K, (∀ R' ∈ V', IsPoint R') → LiesOver V' V →
      effectiveLocus W p V' = preimageModel V' (effectiveLocus W p V)

def StrongSeeingSplits : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p p' : IdealQuotientPresentation k K, SeesPresentationStrongly W β V p p' →
      (∀ R ∈ V, (∃ q : K, IsPresentationLocalEquation W p R q ∧ q ∈ R) ∨ (∃ q : K, IsPresentationLocalEquation W p R q ∧ q⁻¹ ∈ R)) ∧
      V = effectiveLocus W p V ∪ effectiveLocus W p.neg V ∧
      tube W β (effectiveLocus W p V) = tube W β V ∩ {w | 0 ≤ p.toFun W β w}

def StrongSeeingNeg : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → ∀ p p' : IdealQuotientPresentation k K, p'.N = p.N →
      SeesPresentationStrongly W β V p p' →
        p.neg.toFun W β = (fun w => - p.toFun W β w) ∧ SeesPresentationStrongly W β V p.neg (IdealQuotientPresentation.negMin p p')

def ExistsStructureStronglySeeing : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ Kc : Set (AnalyticFrameLocus W β), IsCompact Kc → ∀ W' V : Model k K, IsStructureNear W β Kc W' V →
    ∀ (n : ℕ) (Ψ : Fin n → IdealQuotientPresentation k K), (∀ i, (Ψ i).IsFrameSupported W β) →
      ∃ W'' V'' : Model k K, IsStructureNear W β Kc W'' V'' ∧ LiesOver W'' W' ∧ V'' = preimageModel W'' V ∧
        tube W β V'' = tube W β V ∧ SeesPresentation W β V'' (frameIdealPresentation β) ∧ ∀ i, SeesPresentationStrongly W β V'' (Ψ i) (Ψ i).minZero

def SeparatingFunctionsWithConstant (c : ℚ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ Kc₀ Kc₁ : Set (AnalyticFrameLocus W β), IsCompact Kc₀ → IsCompact Kc₁ →
    ∀ W₀ V₀ W₁ V₁ : Model k K, IsStructureNear W β Kc₀ W₀ V₀ → IsStructureNear W β Kc₁ W₁ V₁ →
      (Kc₀ ⊆ interiorTube W β V₀ ∧ Kc₁ ⊆ interiorTube W β V₁ ∧ IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) ∧
        IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀) ∧
        Disjoint ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀)) ∧
      (∃ ψ ∈ rationalIdealFunctions W β, (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₁, ψ w < 0) ∧ ∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, (c : ℝ) < ψ w) ∧
      ∀ ψ ∈ rationalIdealFunctions W β, (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₁, ψ w < 0) → (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, (c : ℝ) < ψ w) →
        IsCompact ((Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ (c : ℝ)}) ∧
        (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ (c : ℝ)} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁ ∧
        ∃ χ ∈ rationalIdealFunctions W β, (∀ w ∈ (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ (c : ℝ)}, 0 < χ w) ∧
          {w | 0 ≤ χ w} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁

def SeparatingFunctionsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ Kc₀ Kc₁ : Set (AnalyticFrameLocus W β), IsCompact Kc₀ → IsCompact Kc₁ →
    ∀ W₀ V₀ W₁ V₁ : Model k K, IsStructureNear W β Kc₀ W₀ V₀ → IsStructureNear W β Kc₁ W₁ V₁ →
      ∃ ψ ∈ rationalIdealFunctions W β, ∃ χ ∈ rationalIdealFunctions W β,
        (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₁, ψ w < 0) ∧ (∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, 11 < ψ w) ∧
        IsCompact ((Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 11}) ∧
        (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 11} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁ ∧
        (∀ w ∈ (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 11}, 0 < χ w) ∧
        {w | 0 ≤ χ w} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁

def CutOffPowersInvertible : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    (∀ p p' : IdealQuotientPresentation k K, p.IsFrameSupported W β → p'.IsFrameSupported W β → p'.N = p.N →
      p'.toFun W β = (fun w => min (p.toFun W β w) 0) → ∀ e : ℕ,
        (IsFrameSupportedIdeal W β (powIdeal p'.J₂ e) ∧ IsFrameSupportedIdeal W β (powIdeal p'.J₁ e) ∧
          ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W (powIdeal p'.J₂ e) w.pt - negLogIdealNorm W (powIdeal p'.J₁ e) w.pt =
            ((e * p.N : ℕ) : ℝ) * max 0 (- p.toFun W β w)) ∧
        (IsFrameSupportedIdeal W β (powIdeal (mulIdeal p.J₁ p'.J₂) e) ∧ IsFrameSupportedIdeal W β (powIdeal (mulIdeal p.J₂ p'.J₁) e) ∧
          ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W (powIdeal (mulIdeal p.J₁ p'.J₂) e) w.pt - negLogIdealNorm W (powIdeal (mulIdeal p.J₂ p'.J₁) e) w.pt =
            ((e * p.N : ℕ) : ℝ) * max 0 (p.toFun W β w)) ∧
        ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' → SeesPresentation W β V p → SeesPresentation W β V p' →
          ∀ R ∈ V, IsPrincipalAt (pullback W (powIdeal p'.J₂ e)) R ∧ IsPrincipalAt (pullback W (powIdeal p'.J₁ e)) R ∧
            IsPrincipalAt (pullback W (powIdeal (mulIdeal p.J₁ p'.J₂) e)) R ∧ IsPrincipalAt (pullback W (powIdeal (mulIdeal p.J₂ p'.J₁) e)) R) ∧
    ∀ (n : ℕ) (I : Fin n → IdealSheaf k K), (∀ j, IsFrameSupportedIdeal W β (I j)) →
      ∃ C₂ : ℕ, 0 < C₂ ∧ ∀ w : AnalyticFrameLocus W β, ∀ j, negLogIdealNorm W (I j) w.pt < (C₂ : ℝ) / 5

def CutOffIdealsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' V : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace V W' →
    ∀ (ψ : AnalyticFrameLocus W β → ℝ) (q : ℚ) (p p' : IdealQuotientPresentation k K), p'.N = p.N → SeesPresentationStrongly W β V p p' →
      p.toFun W β = (fun w => ψ w - q) →
      (∀ w : AnalyticFrameLocus W β,
        (p.N : ℝ) * max 0 (ψ w - q) = negLogIdealNorm W (mulIdeal p.J₁ p'.J₂) w.pt - negLogIdealNorm W (mulIdeal p.J₂ p'.J₁) w.pt ∧
        (p.N : ℝ) * max 0 ((q : ℝ) - ψ w) = negLogIdealNorm W p'.J₂ w.pt - negLogIdealNorm W p'.J₁ w.pt) ∧
      ∀ C : ℕ, 0 < C → p.N ∣ C →
        (IsCoherentIdeal V (cutOffIdealPos W p p' C) ∧ IsCosupportedIn V (cutOffIdealPos W p p' C) (pullback W β) ∧
          ∀ R ∈ V, IsPrincipalAt (cutOffIdealPos W p p' C) R ∧ cutOffIdealPos W p p' C R ⊆ (R : Set K)) ∧
        (IsCoherentIdeal V (cutOffIdealNeg W p' C) ∧ IsCosupportedIn V (cutOffIdealNeg W p' C) (pullback W β) ∧
          ∀ R ∈ V, IsPrincipalAt (cutOffIdealNeg W p' C) R ∧ cutOffIdealNeg W p' C R ⊆ (R : Set K)) ∧
        (∀ w ∈ tube W β V, negLogIdealNorm V (cutOffIdealPos W p p' C) w.pt = (C : ℝ) * max 0 (ψ w - q) ∧
          negLogIdealNorm V (cutOffIdealNeg W p' C) w.pt = (C : ℝ) * max 0 ((q : ℝ) - ψ w)) ∧
        (∀ R ∈ effectiveLocus W p.neg V, cutOffIdealPos W p p' C R = (R : Set K)) ∧
        ∀ R ∈ effectiveLocus W p V, cutOffIdealNeg W p' C R = (R : Set K)

def NormalizedBlowupStaysOpenInModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β →
    ∀ W' Sg : Model k K, IsFrameBlowupModel W β W' → IsOpenSubspace Sg W' →
    ∀ c : IdealSheaf k K, IsCoherentIdeal Sg c → IsCosupportedIn Sg c (pullback W β) →
      ((∃ W'' : Model k K, IsFrameBlowupModel W β W'' ∧ IsOpenSubspace (normalizedBlowup Sg c) W'') ∧
        (∀ R : Subalgebra k K, (R ∈ normalizedBlowup Sg c ∧ (1 : K) ∈ pullback W β R) ↔ (R ∈ Sg ∧ (1 : K) ∈ pullback W β R)) ∧
        tube W β (normalizedBlowup Sg c) = tube W β Sg ∧
        (∃ ψ ∈ rationalIdealFunctions W β, ∀ w ∈ tube W β Sg, ψ w = negLogIdealNorm Sg c w.pt) ∧
        ∃ M : ℝ, ∀ w ∈ tube W β Sg, negLogIdealNorm Sg c w.pt ≤ M) ∧
      ∀ c' : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup Sg c) c' → IsCosupportedIn (normalizedBlowup Sg c) c' (pullback W β) →
        ∃ c'' : IdealSheaf k K, IsCoherentIdeal Sg c'' ∧ IsCosupportedIn Sg c'' (pullback W β) ∧ normalizedBlowup (normalizedBlowup Sg c) c' = normalizedBlowup Sg c''

theorem separatingFunctionsExist_of_separatingFunctionsWithConstant (h : SeparatingFunctionsWithConstant.{u} 11) : SeparatingFunctionsExist.{u} := by
  intro k K _ _ _ _ W β hW hβ Kc₀ Kc₁ hK₀ hK₁ W₀ V₀ W₁ V₁ hs₀ hs₁
  obtain ⟨-, ⟨ψ, hψ, hneg, hbig⟩, hall⟩ := h k K W β hW hβ Kc₀ Kc₁ hK₀ hK₁ W₀ V₀ W₁ V₁ hs₀ hs₁
  have hbig' : ∀ w ∈ (Kc₀ ∪ Kc₁) \ interiorTube W β V₀, ((11 : ℚ) : ℝ) < ψ w := hbig
  obtain ⟨hc, hsub, χ, hχ, hpos, hχsub⟩ := hall ψ hψ hneg hbig'
  refine ⟨ψ, hψ, χ, hχ, hneg, fun w hw => by exact_mod_cast hbig w hw, ?_, ?_, ?_, hχsub⟩
  · simpa using hc
  · simpa using hsub
  · simpa using hpos

theorem presPosPart_N {k K : Type u} [Field k] [Field K] [Algebra k K] (p p' : IdealQuotientPresentation k K) :
    (presPosPart p p').N = p.N := rfl

end Foliation.AllRanks.Global.FoliationFreePatching
