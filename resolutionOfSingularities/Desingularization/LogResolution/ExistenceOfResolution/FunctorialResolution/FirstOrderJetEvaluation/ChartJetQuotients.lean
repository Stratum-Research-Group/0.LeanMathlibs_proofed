import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.EtaleLiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetIdeals
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.ChartJetQuotients
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
  (J : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.chartJetQuotient : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetQuotient (J (χ.C.equation p)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp J) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h0 : (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetIdeal (J (χ.C.equation p)))) (J (χ.C.equation p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [RingHom.comp_apply, map_mul, map_mul, h0, mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.chartJetQuotient_mk (s : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.chartJetQuotient χ J (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (J s) := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.pointQuotient : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
  Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.pointQuotient_mk (s : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.pointQuotient χ j (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := rfl

variable {χ j J}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetConstantCoeff (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetQuotient (J (χ.C.equation p)) →+* WittVector p O ⧸ Ideal.span {j (χ.C.equation p)} :=
  (Ideal.quotEquivOfEq (by rw [hJ.1])).toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.constantCoeffQuotient (J (χ.C.equation p)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetConstantCoeff_mk (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j J) (F : MvPowerSeries (Fin χ.n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetConstantCoeff hJ (Ideal.Quotient.mk _ F) = Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff F) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.ChartJetQuotients
