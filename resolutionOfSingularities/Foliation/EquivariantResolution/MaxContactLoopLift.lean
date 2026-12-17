import Mathlib
import Foliation.EquivariantResolution.MaxContactCallLift
import ResolutionCharZero.Principalization.OrderReduction.StepTwoBaseChange
import ResolutionCharZero.Principalization.OrderReduction.BlowupBookkeeping

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem liftsPreserveMarkedIdealAndBoundary_blowupData (hM : LiftsPreserveMarkedIdealAndBoundary.{u}) {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (θ : SchemeDerivation k X p)
    (θs : ∀ i, SchemeDerivation k (s.obj i) (BlowupData.proj s.toBlowupData i ≫ p))
    (h0 : (θs 0).IsLift s.isoZero.hom θ)
    (hs : ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.map i) (θs i))
    (hI : θ.Preserves I) (hE : ∀ D ∈ E, θ.Preserves D) :
    ∀ i, i ≤ s.length → (θs i).Preserves (s.ideal i) ∧ ∀ D ∈ s.boundary i, (θs i).Preserves D := by
  have key := hM k X p I m E s.toMarkedSeq θ
    (fun i => withStructMap' (congrArg (· ≫ p) (BlowupData.toSeq_structMap s.toBlowupData i).symm) (θs i))
    hI hE h0 (fun i hi => by
      refine ⟨(hs i hi).1, ?_⟩
      show (θs (i + 1)).IsLift (s.toBlowupData.toSeq.blowupMap i) (θs i)
      rw [BlowupData.toSeq_blowupMap]
      exact (hs i hi).2)
  exact key

theorem liftsAlongBlowupData_of_length_eq_zero {k : Type u} [Field k] {X : Scheme.{u}} (d : BlowupData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p) (hd : d.length = 0) :
    LiftsAlongBlowupData d p θ :=
  ((liftsAlongBlowupDataIffSeq k X p θ).1 d).1 (liftsAlongBlowupSeq_of_length_eq_zero _ _ _ hd)

theorem liftsAlongBlowupData_loopCall (hM : LiftsPreserveMarkedIdealAndBoundary.{u}) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ)
    (hD : ∀ j : ℕ, DivisorReductionLiftsDerivations (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j))
    (T S : MarkedTriple.{u}) (hTn : T.dim ≤ n) (hVS : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (θS : SchemeDerivation S.base S.scheme S.structMap) (hSI : θS.Preserves S.ideal)
    (hSB : ∀ D ∈ S.boundary, θS.Preserves D)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (θs : ∀ i, SchemeDerivation S.base (s.obj i) (BlowupData.proj s.toBlowupData i ≫ S.structMap))
    (h0 : (θs 0).IsLift s.isoZero.hom θS)
    (hs : ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.map i) (θs i))
    (j : ℕ) (hj : j < S.boundary.length)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hdim : (MaxContactStep.callTriple S s hft [] 0).dim ≤ T.dim) :
    LiftsAlongBlowupSeq ((kollarRules hres).stageDivisor n j (MaxContactStep.callTriple S s hft [] 0)).toBlowupSeq
      (BlowupData.proj s.toBlowupData s.length ≫ S.structMap) (θs s.length) := by
  have hVc := StepTwoBC.valid_callTriple_nil OrderRedBody.starFacts S hVS s hft
  have hOc := CallStep.orderBounded_callTriple OrderRedBody.starFacts S hVS hVS.one_le_mult hO s hft [] 0 hVc
  have hDc := CallStep.dBalanced_callTriple OrderRedBody.starFacts S hVS hVS.one_le_mult hO s hft [] 0 hVc
  have hjc : j < (MaxContactStep.callTriple S s hft [] 0).boundary.length := by
    have hl : (s.boundary s.length).length = S.boundary.length + s.length :=
      MarkedBlowupData.boundary_length s s.length le_rfl
    show j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
    rw [List.nil_append, List.drop_zero, hl]
    omega
  have hpres := liftsPreserveMarkedIdealAndBoundary_blowupData hM s θS θs h0 hs hSI hSB s.length le_rfl
  have e : BlowupData.proj s.toBlowupData s.length ≫ S.structMap = s.proj s.length ≫ S.structMap := by
    rw [MarkedBlowupData.proj_eq]
  let θ' : SchemeDerivation S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) := withStructMap' e (θs s.length)
  have hθI : θ'.Preserves (s.ideal s.length) := hpres.1
  have key := hD j (MaxContactStep.callTriple S s hft [] 0) hVc (le_trans hdim hTn) hOc hDc hjc θ' ?_ ?_
  · exact liftsAlongBlowupSeq_congr_der _ e θ' (θs s.length) rfl key
  · show θ'.Preserves (@tuned S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.structMap) hft
      (s.ideal s.length) S.mult)
    exact (preservesDerivIdealIterAndTuned S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) θ' _ hθI).2 _ _
  · intro D hD'
    have hD2 : D ∈ ([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0 := hD'
    rw [List.nil_append, List.drop_zero] at hD2
    exact hpres.2 D hD2

theorem liftsAlongBlowupData_stepTwoLoop (hM : LiftsPreserveMarkedIdealAndBoundary.{u}) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ)
    (hD : ∀ j : ℕ, DivisorReductionLiftsDerivations (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j))
    (T S : MarkedTriple.{u}) (hTn : T.dim ≤ n) (hVS : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (θS : SchemeDerivation S.base S.scheme S.structMap) (hSI : θS.Preserves S.ideal)
    (hSB : ∀ D ∈ S.boundary, θS.Preserves D) :
    ∀ j, j ≤ S.boundary.length →
      LiftsAlongBlowupData (MaxContactBody.stepTwoLoop isoInvariance T
        (fun S' _ i => (kollarRules hres).stageDivisor n i S') S j).toBlowupData S.structMap θS := by
  intro j
  induction j with
  | zero => intro _; exact liftsAlongBlowupData_of_length_eq_zero _ _ _ rfl
  | succ j ih =>
    intro hj
    obtain ⟨θs, h0, hs⟩ := ih (by omega)
    exact liftsAlongBlowupData_callStep T S _ _ [] 0 j θS θs h0 hs (fun hft hdim _ =>
      liftsAlongBlowupData_loopCall hM hres n hD T S hTn hVS hO θS hSI hSB _ θs h0 hs j (by omega) hft hdim)

end Foliation.EquivariantResolution
