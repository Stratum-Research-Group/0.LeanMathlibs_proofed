import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BadPairs
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

theorem exists_component_pair_blowup_measure_lt (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
    (hJ0i : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J0) (hJ1i : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J1)
    (hJ0 : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J0 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J0 R) (hJ1 : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J1 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J1 R)
    (hB : (badPairs X π J0 J1).Nonempty) :
    ∃ ξ η, ξ ∈ boundaryComponents X π ∧ η ∈ boundaryComponents X π ∧ ξ ≠ η ∧
      badPairMeasure (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) (_root_.Desingularization.LogRegularModels.pullback X J0) (_root_.Desingularization.LogRegularModels.pullback X J1) < badPairMeasure X π J0 J1 := by
  classical
  have hfin := badPairs_finite F hX J0 J1
  obtain ⟨⟨ξ, η⟩, hp0, hmax⟩ := Set.exists_max_image _ (pairExponentProduct π J0 J1) hfin hB
  have hp0' := hp0
  obtain ⟨hξ, hη, -, hdξ, hdη⟩ := hp0'
  dsimp only at hξ hη hdξ hdη
  have hne : ξ ≠ η := by
    rintro rfl
    omega
  refine ⟨ξ, η, hξ, hη, hne, ?_⟩
  have hX' := normalizedBlowup_snc F hP hX hξ hη hne
  have hfin' := badPairs_finite F hX' (_root_.Desingularization.LogRegularModels.pullback X J0)
    (_root_.Desingularization.LogRegularModels.pullback X J1)
  
  
  have hcomp : ∀ ζ ∈ boundaryComponents (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η))
      (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))),
      (ζ ∈ X ∧ ζ ∈ boundaryComponents X π ∧
        exponentDifference (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η)))
          (_root_.Desingularization.LogRegularModels.pullback X J0) (_root_.Desingularization.LogRegularModels.pullback X J1) ζ
          = exponentDifference π J0 J1 ζ) ∨
      (ζ ∉ X ∧
        exponentDifference (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η)))
          (_root_.Desingularization.LogRegularModels.pullback X J0) (_root_.Desingularization.LogRegularModels.pullback X J1) ζ
          = exponentDifference π J0 J1 ξ + exponentDifference π J0 J1 η) := by
    intro ζ hζ
    by_cases hζX : ζ ∈ X
    · obtain ⟨hb, hexp⟩ := blowup_component_mem_base F hP hX hξ hη hne hζ hζX
      refine Or.inl ⟨hζX, hb, ?_⟩
      simp only [exponentDifference, hexp J0 hJ0i, hexp J1 hJ1i]
    · refine Or.inr ⟨hζX, ?_⟩
      simp only [exponentDifference,
        exponent_exceptional_component_eq_add F hP hCC hX hξ hη hne hζ hζX hJ0i hJ0,
        exponent_exceptional_component_eq_add F hP hCC hX hξ hη hne hζ hζX hJ1i hJ1]
      ring
  unfold badPairMeasure
  refine lexMeasure_lt hfin hfin' hp0 hmax ?_
  rintro ⟨a, b⟩ ⟨ha, hb, ⟨R', hR', hR'a, hR'b⟩, hda, hdb⟩
  dsimp only at ha hb hR'a hR'b hda hdb
  obtain ⟨R, hRX, hdom⟩ := exists_dominated_of_mem_normalizedBlowup hR'
  have hRR' : R ≤ R' := hdom.1
  have hmaxZ : ∀ p ∈ badPairs X π J0 J1,
      exponentDifference π J0 J1 p.1 * -exponentDifference π J0 J1 p.2 ≤
        exponentDifference π J0 J1 ξ * -exponentDifference π J0 J1 η := by
    intro p hp
    have h1 := hmax p hp
    have hp1 := hp
    obtain ⟨-, -, -, hp1a, hp1b⟩ := hp1
    simp only [pairExponentProduct] at h1
    have hpos : 0 < exponentDifference π J0 J1 p.1 * -exponentDifference π J0 J1 p.2 := by nlinarith
    have hpos0 : 0 < exponentDifference π J0 J1 ξ * -exponentDifference π J0 J1 η := by nlinarith
    omega
  have hpos0 : 0 < exponentDifference π J0 J1 ξ * -exponentDifference π J0 J1 η := by nlinarith
  rcases hcomp a ha with ⟨haX, haB, hea⟩ | ⟨haX, hea⟩ <;>
    rcases hcomp b hb with ⟨hbX, hbB, heb⟩ | ⟨hbX, heb⟩
  · 
    left
    refine ⟨?_, ?_, ?_⟩
    · simp only [badPairs, Set.mem_ofPred_eq]
      exact ⟨haB, hbB, ⟨R, hRX, hRR'.trans hR'a, hRR'.trans hR'b⟩, hea ▸ hda, heb ▸ hdb⟩
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact not_le_both_of_mem_normalizedBlowup F hP hCC hX hξ hη hne hR' hR'a hR'b
    · simp only [pairExponentProduct, hea, heb]
  · 
    right
    obtain ⟨-, hRη⟩ := le_both_of_dominates_exceptional F hP hX hξ hη hne hR' hb.1 hbX hR'b hRX hdom
    have hbad : (a, η) ∈ badPairs X π J0 J1 := by
      simp only [badPairs, Set.mem_ofPred_eq]
      exact ⟨haB, hη, ⟨R, hRX, hRR'.trans hR'a, hRη⟩, hea ▸ hda, hdη⟩
    have h1 := hmaxZ _ hbad
    dsimp only at h1
    rw [hea] at hda
    have hlt : exponentDifference π J0 J1 a * -(exponentDifference π J0 J1 ξ + exponentDifference π J0 J1 η) <
        exponentDifference π J0 J1 ξ * -exponentDifference π J0 J1 η := by nlinarith
    simp only [pairExponentProduct, hea, heb]
    omega
  · 
    right
    obtain ⟨hRξ, -⟩ := le_both_of_dominates_exceptional F hP hX hξ hη hne hR' ha.1 haX hR'a hRX hdom
    have hbad : (ξ, b) ∈ badPairs X π J0 J1 := by
      simp only [badPairs, Set.mem_ofPred_eq]
      exact ⟨hξ, hbB, ⟨R, hRX, hRξ, hRR'.trans hR'b⟩, hdξ, heb ▸ hdb⟩
    have h1 := hmaxZ _ hbad
    dsimp only at h1
    rw [heb] at hdb
    have hlt : (exponentDifference π J0 J1 ξ + exponentDifference π J0 J1 η) * -exponentDifference π J0 J1 b <
        exponentDifference π J0 J1 ξ * -exponentDifference π J0 J1 η := by nlinarith
    simp only [pairExponentProduct, hea, heb]
    omega
  · 
    exfalso
    rw [hea] at hda
    rw [heb] at hdb
    omega

end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
