import Mathlib
import Foliation.EquivariantResolution.MonomialPrincipalizationLift
import Foliation.EquivariantResolution.MonomialIdealPreservation
import Foliation.EquivariantResolution.BlowupLift
import Foliation.EquivariantResolution.StrictTransformPreserves
import ResolutionCharZero.Principalization.MarkedOrderReduction.PhaseOneLoop
import ResolutionCharZero.Principalization.MarkedOrderReduction.PhaseTwoLoop
import ResolutionCharZero.Principalization.MarkedOrderReduction.MarkedOrderEndResults
import ResolutionCharZero.Principalization.KollarAlgorithm

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem preserves_topNonMonomial {T : MarkedTriple.{u}} (hV : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (θ : SchemeDerivation T.base (s.obj s.length) (s.proj s.length ≫ T.structMap))
    (hI : θ.Preserves (s.ideal s.length)) (hE : ∀ D ∈ s.boundary s.length, θ.Preserves D) :
    θ.Preserves (topNonMonomial T s) := by
  have hsplit := isMonomialSplitting_topNonMonomial geomInputs_complete hV s
  have hv := topTriple_valid geomInputs_complete hV s
  have hN : AlgebraicGeometry.IsNoetherian (s.obj s.length) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s.toMarkedSeq s.length
      (le_of_eq (MarkedBlowupData.toMarkedSeq_length s).symm)
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.structMap) := hv.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ T.structMap) := hv.locallyOfFiniteType
  have hM := isEffectiveCartier_of_isMonomialSplitting (s.proj s.length ≫ T.structMap) (s.boundary s.length)
    hv.snc hv.nonzeroOnComponents hsplit
  have hMp := monomialIdealPreserved T.base (s.obj s.length) _ θ (s.boundary s.length) _ hsplit.monomial hE
  refine preservedOfEffectiveCartierPowMulPreserved T.base (s.obj s.length) _ θ _ _ 1 hM hMp ?_
  rw [pow_one, ← hsplit.eq_mul]
  exact hI

section Loops

variable (hT : LiftPreservesBlowupTransforms.{u}) (hinv : IsoInvariance.{u}) (A : Principalization.{u}) (n₀ : ℕ)
  (hA : OrderReductionLiftsDerivations (fun d => d ≤ n₀) A) (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n₀)

include hT hA hV hdim

theorem markedDataLiftsDerivations_phaseOneLoop (n : ℕ) :
    MarkedDataLiftsDerivations (phaseOneLoop hinv T (fun S _ => A S) n) := by
  induction n with
  | zero => exact markedDataLiftsDerivations_emptyMarkedData
  | succ n ih =>
    rw [phaseOneLoop]
    split_ifs with hc
    · unfold callStep
      split_ifs with hd
      · apply markedDataLiftsDerivations_appendCall hT hinv _ ih
        intro θ hI hE
        have hcont : PhaseOneCont T (phaseOneLoop hinv T (fun S _ => A S) n) := hc
        have hval := phaseOneTriple_valid geomInputs_complete hV _ hcont
        have hob := (MarkedTriple.orderBounded_iff (phaseOneTriple T _)).2 fun x =>
          orderAt_topNonMonomial_le_phaseOneInv geomInputs_complete hV (phaseOneLoop hinv T (fun S _ => A S) n) x
        have hd' := le_trans (topTriple_dim_le geomInputs_complete hV
          (phaseOneLoop hinv T (fun S _ => A S) n) (topNonMonomial T (phaseOneLoop hinv T (fun S _ => A S) n))
          (phaseOneInv T (phaseOneLoop hinv T (fun S _ => A S) n))) hdim
        exact hA _ hval hd' hob θ (preserves_topNonMonomial hV _ θ hI hE) hE
      · exact ih
    · exact ih

theorem markedDataLiftsDerivations_phaseTwoLoop (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (h₀ : MarkedDataLiftsDerivations s₀) (n : ℕ) :
    MarkedDataLiftsDerivations (phaseTwoLoop hinv T (fun S _ => A S) s₀ n) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [phaseTwoLoop]
    split_ifs with hc
    · unfold callStep
      split_ifs with hd
      · apply markedDataLiftsDerivations_appendCall hT hinv _ ih
        intro θ hI hE
        have hcont : PhaseTwoCont T (phaseTwoLoop hinv T (fun S _ => A S) s₀ n) := hc
        have hval := phaseTwoTriple_valid geomInputs_complete hV _ hcont
        have hob := (MarkedTriple.orderBounded_iff (phaseTwoTriple T _)).2
          (orderAt_phaseTwoIdeal_le geomInputs_complete hV _ hcont)
        have hd' := le_trans (topTriple_dim_le geomInputs_complete hV
          (phaseTwoLoop hinv T (fun S _ => A S) s₀ n) (phaseTwoIdeal T (phaseTwoLoop hinv T (fun S _ => A S) s₀ n))
          (T.mult * phaseTwoInv T (phaseTwoLoop hinv T (fun S _ => A S) s₀ n))) hdim
        have hN := preserves_topNonMonomial hV _ θ hI hE
        have hL := preservedIdealSheafLattice _ _ _ θ
        have hJ : θ.Preserves (phaseTwoIdeal T (phaseTwoLoop hinv T (fun S _ => A S) s₀ n)) :=
          (hL.2.2 _ _ ((hL.2.2 _ _ hN hN).2.2.2 T.mult) ((hL.2.2 _ _ hI hI).2.2.2 _)).1
        exact hA _ hval hd' hob θ hJ hE
      · exact ih
    · exact ih

theorem markedDataLiftsDerivations_orderRedData : MarkedDataLiftsDerivations (orderRedData hinv T (fun S _ => A S)) := by
  have h1 := markedDataLiftsDerivations_phaseOneLoop hT hinv A n₀ hA T hV hdim
    (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1)
  have h2 := markedDataLiftsDerivations_phaseTwoLoop hT hinv A n₀ hA T hV hdim _ h1
    (maxOrderOnNat
      (nonMonomialPart ((phaseOne hinv T (fun S _ => A S)).boundary (phaseOne hinv T (fun S _ => A S)).length)
        ((phaseOne hinv T (fun S _ => A S)).ideal (phaseOne hinv T (fun S _ => A S)).length))
      (coSupport ((phaseOne hinv T (fun S _ => A S)).ideal (phaseOne hinv T (fun S _ => A S)).length) T.mult) + 1)
  unfold orderRedData
  refine markedDataLiftsDerivations_concat hT hinv _ _ h2 ?_
  intro θ hI hE
  exact (liftsAlongBlowupSeq_iff_isLiftFamilyAlongBlowupData_ofSeq _ _ _).1
    (monomialPrincipalizationLiftsDerivations_of_liftPreservesBlowupTransforms hT hinv _ (topTriple_valid geomInputs_complete hV (phaseTwo hinv T (fun S _ => A S))) θ hI hE)

end Loops

theorem maxOrderReductionLiftsOfOrderReduction_of_liftPreservesBlowupTransforms (hT : LiftPreservesBlowupTransforms.{u}) : MaxOrderReductionLiftsOfOrderReduction.{u} := by
  intro hres n hA T hV hdim θ hI hE
  have e : ((kollarRules hres).stageOut n).maxOrderRed T =
      orderRedAlg isoInvariance T (fun S _ => ((kollarRules hres).stageOut n).orderRed S) := rfl
  rw [e]
  unfold orderRedAlg
  split_ifs with hc
  · exact liftsAlongBlowupSeq_emptyBlowupSeq θ
  · exact (liftsAlongBlowupSeq_toSeq_iff _ _ _).2
      (markedDataLiftsDerivations_orderRedData hT isoInvariance _ n hA T hV hdim θ hI hE)

theorem maxOrderReductionLiftsOfOrderReduction : MaxOrderReductionLiftsOfOrderReduction.{u} := maxOrderReductionLiftsOfOrderReduction_of_liftPreservesBlowupTransforms liftPreservesBlowupTransforms

theorem monomialPrincipalizationLiftsDerivations : MonomialPrincipalizationLiftsDerivations.{u} := monomialPrincipalizationLiftsDerivations_of_liftPreservesBlowupTransforms liftPreservesBlowupTransforms

end Foliation.EquivariantResolution
