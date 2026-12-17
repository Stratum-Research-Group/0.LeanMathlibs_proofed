import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.EvaluationSeminorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.NonZeroDivisorsModCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluationsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOverBaseSupplement
section
open NNReal Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase.exists_tiltPoint_isLinearOverBase_liesOver (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    [Algebra kb O] [CharP kb p] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb)
    (A' : Subalgebra kb Kb) (hA : A'.FG) (q : Ideal A') (hR : w.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q) :
    ∃ τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb, τP.IsLinearOverBase ∧ τP.LiesOver w := by
  have : CharP Kb p := charP_of_injective_algebraMap' kb p
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isDomain V
  obtain ⟨N, b, hb, hb1, hrep⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.exists_bounded_generators_isQuotientOfEvals (p := p) hkb w A' hA q hR
  obtain ⟨τ, hτ0⟩ := hF1 N (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalSeminorm w b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isMulUltrametricSeminorm_evalSeminorm w b hb)
    (fun f => NNReal.coe_le_coe.1 (show w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) ≤ 1 from _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_le_one w b hb hb1 f))
  have hτ : ∀ f, (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZModInRing τ f) : ℝ) = w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) := fun f => by
    have h := congrArg NNReal.toReal (hτ0 f)
    exact h.symm
  refine ⟨⟨w.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom V w b τ hτ hrep hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom_eq_zero_iff V w b τ hτ hrep hb⟩, ?_, rfl, fun f => ?_⟩
  · intro a h
    obtain ⟨n, rfl⟩ := hkb a
    have hn : (⟨algebraMap kb Kb (n : kb), h⟩ : w.R) = (n : w.R) := Subtype.ext (by simp)
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom V w b τ hτ hrep hb _ = _
    rw [hn, map_natCast, map_natCast, map_natCast]
  · by_cases h : f ∈ w.R
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm]
      rw [dif_pos h]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.fractionFieldNorm_evalFractionHom V w b τ hτ hrep hb ⟨f, h⟩).symm
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm]
      rw [dif_neg h]
      exact w.junk f h

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOverBaseSupplement
