import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.LowerBoundsAndNormalCrossings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.LocalBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.LocalCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ChartTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.EtaleCommonChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormComparisonOnEtaleChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.PrimesUnderOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.LocalRealization
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.local_realization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.TiltIdealBoundsUntiltNormLocally.{u} p := by
  intro s X J D hJ hA χ L γ hχ O _ _ _ Vp hac hF1 j τb hj hc
  set P := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) with hPdef
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hxP : (∏ i, χ.C.coord i ^ χ.C.α i) ∈ P := by
    show Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb _) < 1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_monomial]
    exact hc.1.2
  have hFP : χ.C.equation p ∈ P := by
    show Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb _) < 1
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
    rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_natCast_p, zero_sub, Valuation.map_neg, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_monomial, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (Vp.le_one _)) hc.1.2
  let w : χ.Domain := ⟨P.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem _ P hFP⟩
  have hz : χ.c.base w ∈ (X.π.support : Set X.V) := by
    have hsI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) =
        Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} := by
      apply SetLike.coe_injective
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
      exact hχ.2.2.2.2.1
    have hsup : w ∈ (X.π.comap χ.c).support := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le, hsI, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hxP
    rw [Scheme.IdealSheafData.support_comap] at hsup
    exact hsup
  obtain ⟨χ₄, Ψ, ψq, hΨ, hψq, hψc, hoi, ⟨w₄, hw₄⟩, χ₁, L₁, γ₁, tb₁, Jb₁, Φ, φq, h₁, hT, hφq, hφc⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_etale_common_chart X J D hA χ L γ hχ w hz
  haveI := w₄.isPrime
  let Q : Ideal χ₄.S := w₄.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {χ₄.C.equation p}))
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ : Q.comap Ψ.Φ = P := by
    ext x
    have h1 : Ideal.Quotient.mk (Ideal.span {χ₄.C.equation p}) (Ψ.Φ x) = ψq (Ideal.Quotient.mk _ x) := by
      rw [← RingHom.comp_apply ψq, hψq, RingHom.comp_apply]
    have h2 : ∀ y, ψq y ∈ w₄.asIdeal ↔ y ∈ ((Spec.map (CommRingCat.ofHom ψq)).base w₄).asIdeal :=
      fun y => Iff.rfl
    show Ideal.Quotient.mk _ (Ψ.Φ x) ∈ w₄.asIdeal ↔ x ∈ P
    rw [h1, h2, hw₄]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem _ P hFP x
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.norm_comparison_on_etale_chart X J D hJ χ L γ hχ χ₄ Ψ hΨ ψq hψq hψc hoi χ₁ L₁ γ₁ h₁ tb₁ Jb₁ hT Φ φq hφq hφc O Vp hac hF1 j τb hj hc
    Q hQ

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.tilted_ideal_lower_bound {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltIdealBoundsUntiltNorm.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.tilt_ideal_bounds_untilt_norm_of_local _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.local_realization

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.tilted_ideal_exists {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_ideal_of_lower_bound_and_snc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.tilted_ideal_lower_bound (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_strict_normal_crossings p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.LocalRealization
