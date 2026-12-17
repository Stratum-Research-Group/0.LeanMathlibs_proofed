import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluationsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluationSupplement
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_eq_div_of_eq_div (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) {x : Kb} (hxR : x ∈ w.R)
    {f g : MvPolynomial (Fin N) (ZMod p)} (hg : w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b g) ≠ 0)
    (hx : x = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f / _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b g) : w.v x = w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) / w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b g) := by
  rw [eq_div_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_ne_zero_of_toFun_ne_zero w hg)] at hx
  rw [eq_div_iff hg, ← w.mul _ hxR _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb g), hx]

section
variable [IsDomain O] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (τ : Fin N → O)
  (hτ : ∀ f, (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZModInRing τ f) : ℝ) = w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f)) (hrep : ∀ x ∈ w.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b x)

end

section
variable [IsDomain O] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (τ : Fin N → O)
  (hτ : ∀ f, (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZModInRing τ f) : ℝ) = w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f)) (hrep : ∀ x ∈ w.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b x)
  (hb : ∀ i, b i ∈ w.R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom_eq_zero_iff (x : w.R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom V w b τ hτ hrep hb x = 0 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R (x : Kb) := by
  obtain ⟨f, g, hg, hx⟩ := hrep x x.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFraction_eq V w b τ hτ hrep x hg hx, ← w.supp x x.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_eq_div_of_eq_div w hb x.2 hg hx,
    div_eq_zero_iff, div_eq_zero_iff, or_iff_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.algebraMap_fractionRing_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZModInRing_ne_zero V w hτ hg)), or_iff_left hg,
    map_eq_zero_iff _ (IsFractionRing.injective O (FractionRing O)), ← hτ]
  constructor
  · intro h; rw [h, V.v.map_zero, NNReal.coe_zero]
  · intro h; exact V.eq_zero _ (by exact_mod_cast h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.fractionFieldNorm_evalFractionHom (x : w.R) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom V w b τ hτ hrep hb x) : ℝ) = w.v x := by
  obtain ⟨f, g, hg, hx⟩ := hrep x x.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFraction_eq V w b τ hτ hrep x hg hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.fractionFieldNorm_div V _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZModInRing_ne_zero V w hτ hg), NNReal.coe_div,
    hτ, hτ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_eq_div_of_eq_div w hb x.2 hg hx]
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluationSupplement
