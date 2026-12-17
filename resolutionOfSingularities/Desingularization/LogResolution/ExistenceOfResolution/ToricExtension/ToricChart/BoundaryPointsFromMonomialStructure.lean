import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.MaximalIdeal
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.UnitFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOfMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDimSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponentsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryPointsFromMonomialStructure
open scoped BigOperators

section

universe u

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMonoidAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.boundaryPointsGood_of_monomialStructure (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k]
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.KrullDimLocalizationQuotientFormula k) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsRegularOfEtale k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryPointsOfToroidalChartGood k := by
  intro K _ _ _ π A p r Q e α hp hpu hun T hrad R' hR' hb
  obtain ⟨P, hP, rfl⟩ := hR'
  have hp0 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hE := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.etaleToricBoundaryHypotheses_of_mem_nonUnitsIn T P hp0 hun hb
  obtain ⟨-, c', y', hmax, hdq⟩ := hR Q T.c (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hE
  have hdim := hD Q T.c (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hE
  have hF := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents_isFace T P
  obtain ⟨r', φ, s, hs, hker, hr'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_splitSurjective_ker_eq_face_sub T.toric hF
  have hQ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isToric_map_of_ker_eq_face_sub T.toric hF φ s hs hker
  have hMo := hM K A p Q e α hp hpu hun T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ⟨P, hP, rfl⟩
  have hrad' := hrad (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ⟨P, hP, rfl⟩
  have step : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) w → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q₁ = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q₂ →
      ∃ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e, q₁ + b - q₂ ∈ Q := by
    intro q₁ hq₁ q₂ hq₂ w hw h
    have hEi : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
      refine ⟨fun x hx => hx.1, fun x hx y hy => ⟨Q.add_mem hx.1 hy, ?_⟩⟩
      have := Q.add_mem hx.2 hy
      rwa [show x + y - q₂ = x - q₂ + y by abel]
    have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
      rw [h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.mul_mem_spanIn _ hw.1 ⟨q₂, ⟨hq₂, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩
    obtain ⟨b, hbQ, hbU, hbE⟩ := (hMo.2.2.2.1 _ hEi q₁ hq₁).1 hmem
    exact ⟨b, ⟨hbQ, hbU⟩, hbE.2⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates.mk r' c' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (Q.map φ) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (Ideal.Quotient.mk _ (y' i)))
    hQ'.1 hQ'.2.1 hQ'.2.2 ?_ (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.maximalIdeal_eq T P hE y' hmax φ s hs hker)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.krullDim_quotient_nonUnitMonomialIdeal_eq T P φ s hs hker hE hdq) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.krullDim_localizationAt_eq_rank_add T P hr' hdim hdq) ?_ ?_ ?_, ?_⟩
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨u, hu, hce⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq T P φ s hs hker (q := q)
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (φ q) ∈ _
    rw [hce]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P).mul_mem hu.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_mem_localizationAt T P hq)
  · intro m hm hm0 hπ
    have hα : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)) := by
      rw [hrad']
      exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_mem_localizationAt T P T.αint.1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_pow_div_mem_of_mem_radicalIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) hm hm0 hπ hα
    obtain ⟨q, hq, u, hu, rfl⟩ := hMo.2.2.1 m hm hm0 ⟨N, by rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_nsmul]⟩
    obtain ⟨w, hw, hce⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq T P φ s hs hker (q := q)
    refine ⟨φ q, AddSubmonoid.mem_map_of_mem φ hq, u * w⁻¹, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ hu (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_inv _ hw), ?_⟩
    show u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q = u * w⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (φ q)
    rw [hce, mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ hw.2.1, one_mul]
  · intro a ha b hb u hu h
    obtain ⟨qa, hqa, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨qb, hqb, rfl⟩ := AddSubmonoid.mem_map.1 hb
    obtain ⟨ua, hua, ha'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq T P φ s hs hker (q := qa)
    obtain ⟨ub, hub, hb'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq T P φ s hs hker (q := qb)
    have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (φ qa) = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (φ qb) := h
    have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qa = (ua⁻¹ * u * ub) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qb := by
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qa = ua⁻¹ * (ua * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qa) := by rw [← mul_assoc, inv_mul_cancel₀ hua.2.1, one_mul]
        _ = ua⁻¹ * (u * (ub * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qb)) := by rw [← ha', h', hb']
        _ = (ua⁻¹ * u * ub) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qb := by ring
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qb = (ub⁻¹ * u⁻¹ * ua) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qa := by
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qb = ub⁻¹ * (u⁻¹ * (u * (ub * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qb))) := by
            rw [← mul_assoc u⁻¹, inv_mul_cancel₀ hu.2.1, one_mul, ← mul_assoc, inv_mul_cancel₀ hub.2.1, one_mul]
        _ = ub⁻¹ * (u⁻¹ * (ua * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qa)) := by rw [← hb', ← h', ha']
        _ = (ub⁻¹ * u⁻¹ * ua) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e qa := by ring
    obtain ⟨b₁, hb₁, hx⟩ := step qa hqa qb hqb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_inv _ hua) hu) hub) e1
    obtain ⟨b₂, hb₂, hy⟩ := step qb hqb qa hqa _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_inv _ hub) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_inv _ hu)) hua) e2
    have hsum : (qa + b₁ - qb) + (qb + b₂ - qa) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e := by
      rw [show (qa + b₁ - qb) + (qb + b₂ - qa) = b₁ + b₂ by abel]; exact hF.add _ hb₁ _ hb₂
    have hxF := hF.face _ hx _ hy hsum
    have h0 : φ (qa - qb) = 0 := (hker _).2 ⟨_, hxF, b₁, hb₁, by abel⟩
    rwa [map_sub, sub_eq_zero] at h0
  · refine ⟨φ α, AddSubmonoid.mem_map_of_mem φ T.αint.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
      obtain ⟨n, hn⟩ := T.αint.2 q hq
      refine ⟨n, ?_⟩
      have := AddSubmonoid.mem_map_of_mem φ hn
      rwa [map_sub, map_nsmul] at this
    · obtain ⟨u, hu, hce⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq T P φ s hs hker (q := α)
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (φ α)}
      rw [hrad', hce, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.radicalIn_unit_mul _ hu]
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨u, hu, hce⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq T P φ s hs hker (q := q)
    exact ⟨q, hq, u, hu, hce⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryPointsFromMonomialStructure
