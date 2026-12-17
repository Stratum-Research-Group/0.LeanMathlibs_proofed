import Mathlib
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.MarkedOrderReduction.OrderReduction
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackCases
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackCompare
import ResolutionCharZero.Principalization.Monomial.MonomialLocalCompare
import ResolutionCharZero.Principalization.OrderReduction.CompareSeq
import ResolutionCharZero.Principalization.OrderReduction.MaxContactBody
import ResolutionCharZero.Principalization.OrderReduction.MaxContactBoundarySeparation
import ResolutionCharZero.Principalization.OrderReduction.MaxContactFunctor
import ResolutionCharZero.Principalization.OrderReduction.MaxContactStep
import ResolutionCharZero.Principalization.OrderReduction.StarStepFacts
import ResolutionCharZero.Principalization.OrderReduction.StepTwoBaseChange
import ResolutionCharZero.Principalization.OrderReduction.StepTwoDeadCall
import ResolutionCharZero.Principalization.OrderReduction.StepTwoDeletion
import ResolutionCharZero.Principalization.OrderReduction.StepTwoTrimmed
import ResolutionCharZero.Principalization.Seq.BlowupData
import ResolutionCharZero.Principalization.Seq.Concat
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StepTwoTrim

theorem nonempty_loopPullback
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (Bl : Principalization.{u})
    (hspec : ∀ i : ℕ, IsDivisorRedSpec P i (A i) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (hPT : P T.dim)
    (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hdim' : (StepTwoTrim.trimTriple S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (PullbackComparison q
      (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.survCount S q j)).toMarkedSeq.toBlowupSeq
      (StepTwoBC.stepTwoLoopSeq hinv T A S j).toMarkedSeq.toBlowupSeq) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have keyS0 : StepTwoBC.stepTwoLoopSeq hinv T A S 0
        = Hironaka.emptyMarkedData S.structMap S.ideal S.mult S.boundary :=
      MaxContactStep.stepTwoLoop_zero hinv T (fun S₀ _ i => A i S₀) S
    have keyT0 : StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.survCount S q 0)
        = Hironaka.emptyMarkedData (StepTwoTrim.trimTriple S q).structMap
            (StepTwoTrim.trimTriple S q).ideal (StepTwoTrim.trimTriple S q).mult
            (StepTwoTrim.trimTriple S q).boundary := by
      rw [StepTwoTrim.survCount_zero]
      exact MaxContactStep.stepTwoLoop_zero hinv T (fun S₀ _ i => A i S₀)
        (StepTwoTrim.trimTriple S q)
    rw [keyS0, keyT0]
    simp only [Hironaka.MarkedBlowupData.toMarkedSeq_toBlowupSeq]
    refine ⟨PullbackComparison.ofDead q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have hjS : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have hftS : AlgebraicGeometry.LocallyOfFiniteType
        ((StepTwoBC.stepTwoLoopSeq hinv T A S j).proj
            (StepTwoBC.stepTwoLoopSeq hinv T A S j).length ≫ S.structMap) :=
      MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar S hV _ _ le_rfl
    have hftT : AlgebraicGeometry.LocallyOfFiniteType
        ((StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
              (StepTwoTrim.survCount S q j)).proj
            (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
              (StepTwoTrim.survCount S q j)).length
          ≫ (StepTwoTrim.trimTriple S q).structMap) :=
      MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar (StepTwoTrim.trimTriple S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have hdimU : (MaxContactStep.callTriple S
          (StepTwoBC.stepTwoLoopSeq hinv T A S j) hftS [] 0).dim ≤ T.dim :=
      hstar.callTriple_dim_le (T := T) hV (StepTwoBC.stepTwoLoopSeq hinv T A S j) hftS [] 0 hdimS
    have hPU :
        P (MaxContactStep.callTriple S (StepTwoBC.stepTwoLoopSeq hinv T A S j) hftS [] 0).dim :=
      hmono _ _ hdimU hPT
    have hVU := StepTwoBC.valid_callTriple_nil hstar S hV
      (StepTwoBC.stepTwoLoopSeq hinv T A S j) hftS
    have hdimU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q)
          (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
            (StepTwoTrim.survCount S q j)) hftT [] 0).dim ≤ T.dim :=
      hstar.callTriple_dim_le (T := T) hV'
        (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.survCount S q j))
        hftT [] 0 hdim'
    have hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q)
          (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
            (StepTwoTrim.survCount S q j)) hftT [] 0).dim :=
      hmono _ _ hdimU' hPT
    have hVU' := StepTwoBC.valid_callTriple_nil hstar (StepTwoTrim.trimTriple S q) hV'
      (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.survCount S q j))
      hftT
    have hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
        orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => StepTwoBC.orderAt_pbTriple_le S q hV hO x
    have keyS : StepTwoBC.stepTwoLoopSeq hinv T A S (j + 1)
        = MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) S
            (StepTwoBC.stepTwoLoopSeq hinv T A S j) [] 0 j :=
      MaxContactStep.stepTwoLoop_succ hinv T (fun S₀ _ i => A i S₀) S j
    by_cases hlive : (S.boundary[j]'hjS).comap q = ⊤
    · have keyT : StepTwoTrim.survCount S q (j + 1) = StepTwoTrim.survCount S q j :=
        StepTwoTrim.survCount_succ_of_eq_top S q j hjS hlive
      rw [keyS, keyT]
      have hjlen : j < ((StepTwoBC.stepTwoLoopSeq hinv T A S j).boundary
          (StepTwoBC.stepTwoLoopSeq hinv T A S j).length).length :=
        lt_of_lt_of_le hjS
          (StepTwoTrim.le_length_topBoundary S (StepTwoBC.stepTwoLoopSeq hinv T A S j))
      have hdeadTop : (((StepTwoBC.stepTwoLoopSeq hinv T A S j).boundary
              (StepTwoBC.stepTwoLoopSeq hinv T A S j).length).get ⟨j, hjlen⟩).comap D.topMap
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact StepTwoTrim.topBoundary_comap_eq_top S q
          (StepTwoBC.stepTwoLoopSeq hinv T A S j)
          (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
            (StepTwoTrim.survCount S q j)) D hstar hV hV' j hjS hlive
      exact StepTwoDeadCall.nonempty_deadCallPullback P A Bl j S q
        (StepTwoBC.stepTwoLoopSeq hinv T A S j)
        (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.survCount S q j))
        D hftS hstar (hspec j) hV hm hO hPU hVU hjlen hdeadTop hinv T hdimU
    · have keyT : StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
            (StepTwoTrim.survCount S q (j + 1))
          = MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) (StepTwoTrim.trimTriple S q)
              (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
                (StepTwoTrim.survCount S q j)) [] 0 (StepTwoTrim.survCount S q j) := by
        rw [StepTwoTrim.survCount_succ_of_ne_top S q j hjS hlive]
        exact MaxContactStep.stepTwoLoop_succ hinv T (fun S₀ _ i => A i S₀)
          (StepTwoTrim.trimTriple S q) (StepTwoTrim.survCount S q j)
      rw [keyS, keyT]
      exact ⟨StepTwoDeletion.callStepComparison (P := P) (A := A) (Bl := Bl) (j := j) (S := S)
        (q := q) (s := StepTwoBC.stepTwoLoopSeq hinv T A S j)
        (s' := StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.survCount S q j))
        (Dt := D) (hftS := hftS) (hftT := hftT) (hinv := hinv) (T := T)
        (hstar := hstar) (hspec := hspec j) (hspec' := hspec (StepTwoTrim.survCount S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hO' := hO')
        (hj := hjS) (hlive := hlive) (hPU := hPU) (hVU := hVU) (hPU' := hPU') (hVU' := hVU')
        (hdimU := hdimU) (hdimU' := hdimU')⟩

def loopPullback
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (Bl : Principalization.{u})
    (hspec : ∀ i : ℕ, IsDivisorRedSpec P i (A i) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (hPT : P T.dim)
    (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hdim' : (StepTwoTrim.trimTriple S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    PullbackComparison q
      (StepTwoBC.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.survCount S q j)).toMarkedSeq.toBlowupSeq
      (StepTwoBC.stepTwoLoopSeq hinv T A S j).toMarkedSeq.toBlowupSeq :=
  (nonempty_loopPullback P hmono A Bl hspec hshift hstar hinv T hPT S q hV hO hdimS hV' hdim'
    j hj).some

end StepTwoTrim

end Hironaka

end
