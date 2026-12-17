import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.GoodReduction.GoodReduction
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem torsionFreeDifferentials_of_isAlgClosed (hDT : CohomologicalFlatness.DescentTorsionFree.{u}) (hDH : CohomologicalFlatness.DescentFirstCohomology.{u}) (hFF : SemistableModelCondition (k := k) w)
    (L : IntermediateField k Ω) (hg : HasGoodReduction w (le_closure L))
    (h1 : FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w (algClosure L)) (fun _ => rfl)) (h2 : AlgClosedReduction.CountableCondition w (algClosure L)) :
    FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w L) (fun _ => rfl) ∧ AlgClosedReduction.CountableCondition w L := by
  letI := closureAlgebra w L; letI := closureAlgebra w (algClosure L); letI := valuationRingAlgebra w (le_closure L)
  have := isTower_closure w (le_closure L)
  have : Module.FaithfullyFlat (IsAdmissibleExtension w L) (IsAdmissibleExtension w (algClosure L)) := hFF L _ _ hg
  exact ⟨hDT (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w L) (IsAdmissibleExtension w (algClosure L)) hg h1,
    hDH (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w L) (IsAdmissibleExtension w (algClosure L)) hg h2⟩

theorem algebraCondition_of_countableCondition (hU : HasGoodReductionOnUnion (k := k) w) (hA2 : ∀ L : IntermediateField k Ω, towerUnion w L) : AlgClosedReduction.AlgebraCondition (k := k) w :=
  fun L => by
    letI := closureAlgebra w L; letI := closureAlgebra w (algClosure L); letI := valuationRingAlgebra w (le_closure L)
    have := isTower_closure w (le_closure L)
    exact CohomologicalFlatness.IsCohomologicallyFlat.h1 (A := valuationRingOfClosure (k := k) w) (hU L (hA2 L))

end

theorem semistableReductionMixedCharForAll_of_criterion
    (hDT : CohomologicalFlatness.DescentTorsionFree.{u}) (hDH : CohomologicalFlatness.DescentFirstCohomology.{u})
    (hU : SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ _ _ _ w => HasGoodReductionOnUnion (k := k) w) (hFF : SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ _ _ _ w => SemistableModelCondition (k := k) w)
    (hAc : SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ _ => SemistableReductionCriterion (k := k) (Ω := Ω) p)
    (hA1 : KummerExtension.allRoots.{u}) (hA2 : FieldTowers.SemistableReductionAlongAllTowers.{u})
    (hP1 : AlgClosedReduction.ReductionToAlgClosed.{u}) (hP2 : AlgClosedReduction.ReductionToCountable.{u}) (hReductionHypotheses : AlgClosedReduction.ReductionHypotheses.{u}) (hP3 : AlgClosedReduction.ReductionToSemistable.{u})
    (hRestrictMap : DerivationReduction.restrictMap.{u}) : SemistableReductionMixedCharForAll.{u} := by
  intro p _ k _ _ Ω _ _ _ w hc hG hp
  have a1 := hA1 p k Ω w hG hp
  have a2 := hA2 p k Ω w hG hp a1.2.2.2.2
  have hu := hU p k Ω w hc hG hp
  have hac := hP2 p k Ω w hc hG hp (hReductionHypotheses p k Ω w hc hG hp) (algebraCondition_of_countableCondition hu a2)
  have a3 : ∀ L : IntermediateField k Ω,
      FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w L) (fun _ => rfl) ∧ AlgClosedReduction.CountableCondition w L := fun L =>
    torsionFreeDifferentials_of_isAlgClosed hDT hDH (hFF p k Ω w hc hG hp) L (hu L (a2 L))
      (hP1 p k Ω w hc hG hp _ (hAc p k Ω w hc hG hp L).2) (hac _ (hAc p k Ω w hc hG hp L).1)
  have a5 := hRestrictMap p k Ω w hG hp a1 (fun K => (a3 K).1)
  exact fun K => ⟨(a3 K).1, hP3 p k Ω w hc hG hp K (a3 K).2, a5 K⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
