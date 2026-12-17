import Foliation.AllRanks.Global.FoliationFreePatching.Statements

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def idealListProd (l : List (IdealSheaf k K)) : IdealSheaf k K := l.foldr mulIdeal oneIdeal

structure EffectiveDivisorList (k K : Type u) [Field k] [Field K] [Algebra k K] where
  length : ℕ
  ideal : Fin length → IdealSheaf k K
  order : Fin length → ℕ

def EffectiveDivisorList.IsEffectiveOn (W : Model k K) (β : IdealSheaf k K) (V : Model k K) (La : EffectiveDivisorList k K) : Prop :=
  ∀ i, IsCoherentIdeal V (La.ideal i) ∧ IsCosupportedIn V (La.ideal i) (pullback W β) ∧
    (∀ R ∈ V, IsPrincipalAt (La.ideal i) R ∧ La.ideal i R ⊆ (R : Set K)) ∧ 0 < La.order i

def cartierQuotient (W : Model k K) (I d : IdealSheaf k K) : IdealSheaf k K :=
  fun R => spanIn R {x | ∃ f g : K, f ≠ 0 ∧ g ≠ 0 ∧ pullback W I R = spanIn R {f} ∧ pullback W d R = spanIn R {g} ∧ x = f / g}

def closurePowMulIdeal (W : Model k K) (J : IdealSheaf k K) (Sg : Model k K) (dd : ℕ) (c : IdealSheaf k K) : IdealSheaf k K :=
  extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure Sg c))

structure ListedPiecesGluingData (W : Model k K) (β : IdealSheaf k K) where
  χ : AnalyticFrameLocus W β → ℝ
  ψ : AnalyticFrameLocus W β → ℝ
  windowStart : ℚ
  blowupIdealA : IdealSheaf k K
  blowupIdealB : IdealSheaf k K
  pieceA : Model k K
  pieceB : Model k K
  listA : EffectiveDivisorList k K
  listB : EffectiveDivisorList k K
  pχ : IdealQuotientPresentation k K
  pχm : IdealQuotientPresentation k K
  presStart : IdealQuotientPresentation k K
  presStartMin : IdealQuotientPresentation k K
  presEnd : IdealQuotientPresentation k K
  presEndMin : IdealQuotientPresentation k K
  presOneFifth : IdealQuotientPresentation k K
  presOneFifthMin : IdealQuotientPresentation k K
  presFourFifths : IdealQuotientPresentation k K
  presFourFifthsMin : IdealQuotientPresentation k K

structure GluingExponents where
  closureExponent : ℕ
  valuationBound : ℕ
  gluingExponent : ℕ

namespace ListedPiecesGluingData
variable {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β)

def window : Set (AnalyticFrameLocus W β) := {w | 0 ≤ G.χ w ∧ (G.windowStart : ℝ) ≤ G.ψ w ∧ G.ψ w ≤ (G.windowStart : ℝ) + 1}

def presentationPairs : List (IdealQuotientPresentation k K × IdealQuotientPresentation k K) :=
  [(G.pχ, G.pχm), (G.presStart, G.presStartMin), (G.presEnd, G.presEndMin), (G.presOneFifth, G.presOneFifthMin), (G.presFourFifths, G.presFourFifthsMin)]

def IsValid : Prop :=
  IsFrameSupportedIdeal W β G.blowupIdealA ∧ IsFrameSupportedIdeal W β G.blowupIdealB ∧ IsOpenSubspace G.pieceA (normalizedBlowup W G.blowupIdealA) ∧ IsOpenSubspace G.pieceB (normalizedBlowup W G.blowupIdealB) ∧
  G.listA.IsEffectiveOn W β G.pieceA ∧ G.listB.IsEffectiveOn W β G.pieceB ∧
  (∀ pp ∈ G.presentationPairs, pp.2.N = pp.1.N ∧ SeesPresentationStrongly W β G.pieceA pp.1 pp.2 ∧ SeesPresentationStrongly W β G.pieceB pp.1 pp.2) ∧
  G.pχ.toFun W β = G.χ ∧
  G.presStart.toFun W β = (fun w => G.ψ w - (G.windowStart : ℝ)) ∧
  G.presEnd.toFun W β = (fun w => G.ψ w - ((G.windowStart : ℝ) + 1)) ∧
  G.presOneFifth.toFun W β = (fun w => G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) ∧
  G.presFourFifths.toFun W β = (fun w => G.ψ w - ((G.windowStart : ℝ) + 4 / 5)) ∧
  G.window ⊆ tube W β G.pieceA ∩ tube W β G.pieceB ∧
  ∀ w ∈ G.window, ∀ R ∈ G.pieceA, ∀ R' ∈ G.pieceB, w.pt.HasCenter R → w.pt.HasCenter R' → R = R'

def closureIdealA (ch : GluingExponents) (i : Fin G.listA.length) : IdealSheaf k K := closurePowMulIdeal W G.blowupIdealA G.pieceA ch.closureExponent (G.listA.ideal i)
def closureIdealB (ch : GluingExponents) (i : Fin G.listB.length) : IdealSheaf k K := closurePowMulIdeal W G.blowupIdealB G.pieceB ch.closureExponent (G.listB.ideal i)

def IsAdmissible (ch : GluingExponents) : Prop :=
  1 ≤ ch.closureExponent ∧
  (∀ i, IsFrameSupportedIdeal W β (G.closureIdealA ch i) ∧
    ∀ R ∈ normalizedBlowup W G.blowupIdealA, pullback W (G.closureIdealA ch i) R = mulIdeal (powIdeal (pullback W G.blowupIdealA) ch.closureExponent) (extendByClosure G.pieceA (G.listA.ideal i)) R) ∧
  (∀ i, IsFrameSupportedIdeal W β (G.closureIdealB ch i) ∧
    ∀ R ∈ normalizedBlowup W G.blowupIdealB, pullback W (G.closureIdealB ch i) R = mulIdeal (powIdeal (pullback W G.blowupIdealB) ch.closureExponent) (extendByClosure G.pieceB (G.listB.ideal i)) R) ∧
  0 < ch.valuationBound ∧
  (∀ w : AnalyticFrameLocus W β, negLogIdealNorm W G.blowupIdealA w.pt < (ch.valuationBound : ℝ) / 5 ∧ negLogIdealNorm W G.blowupIdealB w.pt < (ch.valuationBound : ℝ) / 5 ∧
    (∀ i, negLogIdealNorm W (G.closureIdealA ch i) w.pt < (ch.valuationBound : ℝ) / 5) ∧ ∀ i, negLogIdealNorm W (G.closureIdealB ch i) w.pt < (ch.valuationBound : ℝ) / 5) ∧
  0 < ch.gluingExponent ∧ G.presFourFifths.N ∣ ch.gluingExponent * ch.valuationBound ∧ G.presOneFifth.N ∣ ch.gluingExponent * ch.valuationBound

def lowerExponent (ch : GluingExponents) : ℕ := ch.gluingExponent * ch.valuationBound / G.presFourFifths.N
def upperExponent (ch : GluingExponents) : ℕ := ch.gluingExponent * ch.valuationBound / G.presOneFifth.N

def numeratorA (ch : GluingExponents) : IdealSheaf k K := powIdeal G.presFourFifthsMin.J₂ (G.lowerExponent ch)
def denominatorA (ch : GluingExponents) : IdealSheaf k K := powIdeal G.presFourFifthsMin.J₁ (G.lowerExponent ch)
def numeratorB (ch : GluingExponents) : IdealSheaf k K := powIdeal (mulIdeal G.presOneFifth.J₁ G.presOneFifthMin.J₂) (G.upperExponent ch)
def denominatorB (ch : GluingExponents) : IdealSheaf k K := powIdeal (mulIdeal G.presOneFifth.J₂ G.presOneFifthMin.J₁) (G.upperExponent ch)

def mixedIdealA (ch : GluingExponents) : IdealSheaf k K := addIdeal (mulIdeal (powIdeal G.blowupIdealA ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch)
def mixedIdealB (ch : GluingExponents) : IdealSheaf k K := addIdeal (mulIdeal (powIdeal G.blowupIdealB ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch)
def mixedMemberIdealA (ch : GluingExponents) (i : Fin G.listA.length) : IdealSheaf k K := addIdeal (mulIdeal (powIdeal (G.closureIdealA ch i) ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch)
def mixedMemberIdealB (ch : GluingExponents) (i : Fin G.listB.length) : IdealSheaf k K := addIdeal (mulIdeal (powIdeal (G.closureIdealB ch i) ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch)

def gluingIdeal (ch : GluingExponents) : IdealSheaf k K :=
  idealListProd ([G.mixedIdealA ch, G.mixedIdealB ch, G.numeratorA ch, G.denominatorA ch, G.numeratorB ch, G.denominatorB ch] ++ List.ofFn (G.mixedMemberIdealA ch) ++ List.ofFn (G.mixedMemberIdealB ch))
def gluedModel (ch : GluingExponents) : Model k K := normalizedBlowup W (G.gluingIdeal ch)

def ordersLcm : ℕ := (List.ofFn G.listA.order ++ List.ofFn G.listB.order).foldr Nat.lcm 1

def gluedList (ch : GluingExponents) : EffectiveDivisorList k K where
  length := G.listA.length + G.listB.length + 2
  ideal := Fin.append (Fin.append (fun i => cartierQuotient W (G.mixedMemberIdealA ch i) (G.denominatorA ch)) (fun i => cartierQuotient W (G.mixedMemberIdealB ch i) (G.denominatorB ch)))
        ![cartierQuotient W (G.mixedIdealA ch) (G.denominatorA ch), cartierQuotient W (G.mixedIdealB ch) (G.denominatorB ch)]
  order := Fin.append (Fin.append (fun i => ch.gluingExponent * G.listA.order i) (fun i => ch.gluingExponent * G.listB.order i))
        ![ch.gluingExponent * G.ordersLcm, ch.gluingExponent * G.ordersLcm]

def IsGluedOpen (ch : GluingExponents) (Vst : Model k K) : Prop :=
  IsOpenSubspace Vst (G.gluedModel ch) ∧
  (∀ w ∈ tube W β G.pieceA, G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5 →
    ∃ R ∈ Vst, w.pt.HasCenter R ∧ ∀ R' ∈ G.pieceA, w.pt.HasCenter R' → R' = R) ∧
  (∀ w ∈ tube W β G.pieceB, (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w →
    ∃ R ∈ Vst, w.pt.HasCenter R ∧ ∀ R' ∈ G.pieceB, w.pt.HasCenter R' → R' = R) ∧
  G.window ⊆ tube W β Vst ∧
  (∀ R ∈ Vst, ∃ U : Model k K, IsOpenSubspace U Vst ∧ R ∈ U ∧
    (IsOpenSubspace U G.pieceA ∨ IsOpenSubspace U G.pieceB ∨
      ∃ (O : Model k K) (c : IdealSheaf k K), IsOpenSubspace O G.pieceA ∧ IsCoherentIdeal O c ∧ IsCosupportedIn O c (pullback W β) ∧
        IsOpenSubspace U (normalizedBlowup O c))) ∧
  (∀ J : IdealSheaf k K, IsCoherentIdeal W J → (∀ R ∈ G.pieceA, IsPrincipalAt (pullback W J) R) → (∀ R ∈ G.pieceB, IsPrincipalAt (pullback W J) R) →
    ∀ R ∈ Vst, IsPrincipalAt (pullback W J) R) ∧
  (∀ p p' : IdealQuotientPresentation k K, SeesPresentationStrongly W β G.pieceA p p' → SeesPresentationStrongly W β G.pieceB p p' → SeesPresentationStrongly W β Vst p p') ∧
  (G.gluedList ch).IsEffectiveOn W β (G.gluedModel ch)

end ListedPiecesGluingData

def ListedPiecesGlueRel [CharZero k] (W : Model k K) (β : IdealSheaf k K) (IsLP : Model k K → EffectiveDivisorList k K → Prop) : Prop :=
  IsNormalVariety W → IsCoherentIdeal W β →
  ∀ G : ListedPiecesGluingData W β, G.IsValid → IsLP G.pieceA G.listA → IsLP G.pieceB G.listB →
  ∀ ch : GluingExponents, G.IsAdmissible ch →
    ∃ Vst : Model k K, G.IsGluedOpen ch Vst ∧ IsLP Vst (G.gluedList ch)

end

def EffectivePiecesGlue : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    ListedPiecesGlueRel W β (fun _ _ => True)

def AdmissibleGluingExponentsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
    IsNormalVariety W → IsCoherentIdeal W β → ∀ G : ListedPiecesGluingData W β, G.IsValid →
      (∃ ch : GluingExponents, G.IsAdmissible ch) ∧
      ∀ ch : GluingExponents, G.IsAdmissible ch →
        IsFrameSupportedIdeal W β (G.numeratorA ch) ∧ IsFrameSupportedIdeal W β (G.denominatorA ch) ∧ IsFrameSupportedIdeal W β (G.numeratorB ch) ∧ IsFrameSupportedIdeal W β (G.denominatorB ch) ∧
        IsFrameSupportedIdeal W β (G.gluingIdeal ch) ∧
        (∀ R ∈ G.pieceA ∪ G.pieceB, IsPrincipalAt (pullback W (G.numeratorA ch)) R ∧ IsPrincipalAt (pullback W (G.denominatorA ch)) R ∧
          IsPrincipalAt (pullback W (G.numeratorB ch)) R ∧ IsPrincipalAt (pullback W (G.denominatorB ch)) R) ∧
        ∀ w : AnalyticFrameLocus W β,
          negLogIdealNorm W (G.numeratorA ch) w.pt - negLogIdealNorm W (G.denominatorA ch) w.pt =
            ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) * max 0 ((G.windowStart : ℝ) + 4 / 5 - G.ψ w) ∧
          negLogIdealNorm W (G.numeratorB ch) w.pt - negLogIdealNorm W (G.denominatorB ch) w.pt =
            ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) * max 0 (G.ψ w - ((G.windowStart : ℝ) + 1 / 5))

theorem effectivePiecesGlue_iff_listedPiecesGlueRel_true : EffectivePiecesGlue.{u} ↔
    ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K),
      ListedPiecesGlueRel W β (fun _ _ => True) := Iff.rfl

theorem gluedList_length {k K : Type u} [Field k] [Field K] [Algebra k K] {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β)
    (ch : GluingExponents) : (G.gluedList ch).length = G.listA.length + G.listB.length + 2 := rfl

theorem gluedList_order_of_listA {k K : Type u} [Field k] [Field K] [Algebra k K] {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β)
    (ch : GluingExponents) (i : Fin G.listA.length) :
    (G.gluedList ch).order (Fin.castAdd 2 (Fin.castAdd G.listB.length i)) = ch.gluingExponent * G.listA.order i := by
  simp [ListedPiecesGluingData.gluedList, Fin.append_left]

theorem dvd_foldr_lcm : ∀ (l : List ℕ), ∀ x ∈ l, x ∣ l.foldr Nat.lcm 1
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; exact Nat.dvd_lcm_left _ _
    · exact (dvd_foldr_lcm l x h).trans (Nat.dvd_lcm_right _ _)

theorem order_listA_dvd_ordersLcm {k K : Type u} [Field k] [Field K] [Algebra k K] {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β)
    (i : Fin G.listA.length) : G.listA.order i ∣ G.ordersLcm :=
  dvd_foldr_lcm _ _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))

end Foliation.AllRanks.Global.JoinOfModels
