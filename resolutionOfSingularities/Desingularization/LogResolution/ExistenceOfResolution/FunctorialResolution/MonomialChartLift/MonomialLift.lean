import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ChartExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ExponentMonoidFiniteness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.GrothendieckClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialLift
open scoped BigOperators

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_lift_of_chart_monoid (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.MonomialLift.{u} p := by
  intro R _ _ f K _ _ _ A r Q e α f' hT _ hf'A hrad R' hR' hαN ε hεf s k0 hk hs hSat hFS
  obtain hCM := hM K A Q e α f' hT hf'A hrad R' hR'
  have hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q := fun q hq => by rw [hεf]; exact hCM.1 q hq
  have hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.DivisorsOfPowersAreMonomials R' ε e f Q := fun m hm h => by rw [hεf] at h; exact hCM.2.1 m hm h
  have hC3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.AssociatedMonomialsDifferByUnits R' e Q := fun q hq q' hq' h => (hCM.2.2 q hq q' hq').1 h
  have hgen := hT.toric.2.2
  have : IsDomain R := MulEquiv.isDomain R' ε.toMulEquiv
  have hf : f ≠ 0 := by
    rintro rfl
    have h0 : f' = 0 := by rw [← hεf, map_zero]; rfl
    have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) := by rw [hrad R' hR']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.self_mem_radical_singleton hαN.1
    obtain ⟨-, n, hn⟩ := hmem
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.span_span_singleton_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff] at hn
    obtain ⟨c, -, hc⟩ := hn
    rw [h0, mul_zero] at hc
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e α (pow_eq_zero_iff'.1 hc).1
  have hex : ∀ a ∈ s, ∃ q, q ∈ Q ∧ ∃ w0, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w0 ∧ ((ε a : R') : K) = w0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := by
    intro a ha
    obtain ⟨n, hn⟩ := hs a ha
    rw [← Associates.mk_pow, Associates.mk_dvd_mk] at hn
    obtain ⟨c, hc⟩ := hn
    obtain ⟨q, hq, w0, hw0, hq'⟩ := hC2 (ε a) (ε a).2
      ⟨n, ε c, (ε c).2, by rw [← SubmonoidClass.coe_pow, ← map_pow, hc, map_mul, MulMemClass.coe_mul]⟩
    exact ⟨q, hq, w0, hw0, hq'⟩
  choose! κ hκQ w hwU hwE using hex
  have hκ : ∀ a ∈ s, κ a ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (w a) ∧ ((ε a : R') : K) = w a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (κ a) :=
    fun a ha => ⟨hκQ a ha, hwU a ha, hwE a ha⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents_fg hT.toric.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents_saturated (hk := hk) (hs := hs) hC1 hC2 hC3 hgen hf hκ hSat, ?_⟩,
    fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isInterior_chartExponents hT.αint hκQ hk,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.free_chartExponents (hk := hk) (hs := hs) hC1 hC2 hC3 hgen hf hκ hFS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.adjoin_monomials_chartExponents_eq hC1 hk hκ⟩
  rw [eq_top_iff, ← hgen]
  exact AddSubgroup.closure_mono (fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialLift
