import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnramifiedChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff weightZeroPart_le hasWeight_algebraMap isUnitIn_zpow)
universe u

theorem mk_zero_add_unitExponent {k : Type u} [CommRing k] {K' K'' : Type u} [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']
    [Algebra K' K''] [IsScalarTower k K' K''] {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f) (a : Fin H.s → ℤ) (n m : ℤ) : ((a, 0, n) : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) + unitExponent H m = (a, 0, n + m) := by
  simp [unitExponent]

theorem existsHomogeneousDataAway_of_existsUnramifiedChart {k : Type u} [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hUc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsHomogeneousDataAwayOfPrimeMemSpan k := by
  intro p _ κ _ _ red ee m sb tb ph hFrobeniusLiftBase hpU K' K'' _ _ _ _ _ _ _ _ T E r c f hTS hNn H0 hp
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  obtain ⟨s1', hs1, hs1m, hgen⟩ := exists_isGeneratedByMonomials_away H0 hB hTS
  obtain ⟨t, ht0, htm, y2, hU⟩ := hUc p κ red ee m sb tb ph hFrobeniusLiftBase hpU hB K' K'' T E r c f hTS hNn H0 hp _ hs1 hs1m hgen
  obtain ⟨t', -, ht'⟩ := id ht0
  have ht'' : algebraMap K' K'' t' = t := by simpa using ht'
  have hs10 : algebraMap K' K'' s1' ≠ 0 := fun h =>
    hs1m (h ▸ (Submodule.span E (Set.range H0.x ∪ Set.range H0.y)).zero_mem)
  have ht0' : t ≠ 0 := fun h => htm (h ▸ (Submodule.span E (Set.range H0.x ∪ Set.range H0.y)).zero_mem)
  have he : algebraMap K' K'' (s1' * t') = algebraMap K' K'' s1' * t := by rw [map_mul, ht'']
  refine ⟨s1' * t', ?_, ?_, ?_⟩
  · rw [he]; exact E.mul_mem (weightZeroPart_le (K' := K') E hs1) (weightZeroPart_le (K' := K') E ht0)
  · rw [he]; exact mul_not_mem_coordinateIdealSet H0 hs1 ht0 hs1m htm
  rw [he]
  have hxE : algebraMap K' K'' s1' * t ∈ E := E.mul_mem (weightZeroPart_le (K' := K') E hs1) (weightZeroPart_le (K' := K') E ht0)
  have hx0 : algebraMap K' K'' s1' * t ≠ 0 := mul_ne_zero hs10 ht0'
  have hgen' := isGeneratedByMonomials_away_mul H0 hB hT hs1 ht0 hs10 ht0' hgen
  have hle : E ≤ away E (algebraMap K' K'' s1' * t) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E _
  have hf0 : IsUnitIn E (algebraMap K' K'' f / character H0 (H0.a₀, 0, H0.b₀)) := by rw [character_mk_zero]; exact H0.f_eq
  obtain ⟨hfw, hfu⟩ := exponentWeight_add_unitExponent_div_and_isUnitIn H0 hT (l0 := 0) (hasWeight_algebraMap f) hf0
  rw [mk_zero_add_unitExponent] at hfw hfu
  have hT0 : IsUnitIn E (T / character H0 (H0.b₁, 0, H0.c₁)) := by rw [character_mk_zero]; exact H0.T_eq
  obtain ⟨hTw, hTu⟩ := exponentWeight_add_unitExponent_div_and_isUnitIn H0 hT (l0 := 1) (g := T) ⟨1, by simp⟩ hT0
  rw [mk_zero_add_unitExponent] at hTw hTu
  have hfa : IsUnitIn E (algebraMap K' K'' f / character H0 (H0.a₀, 0, 0)) := by
    rw [character_mk_zero]
    have e : algebraMap K' K'' f / ((∏ i, H0.x i ^ H0.a₀ i) * H0.ν ^ (0 : ℤ)) =
        (algebraMap K' K'' f / ((∏ i, H0.x i ^ H0.a₀ i) * H0.ν ^ H0.b₀)) * H0.ν ^ H0.b₀ := by
      have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration.homogeneousUnit_ne_zero H0
      field_simp
    rw [e]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_mul H0.f_eq (isUnitIn_zpow H0.ν_unit _)
  refine ⟨{
    s := H0.s
    cc := H0.cc
    wt := exponentWeight H0
    q := (r : ℤ) / H0.w
    hq := by rw [show ((0, 0, 1) : Desingularization.LogResolution.Torification.ExponentLattice H0.s H0.cc) = unitExponent H0 1 from rfl, exponentWeight_unitExponent, one_mul,
      Int.ediv_mul_cancel H0.w_dvd]
    χ := character H0
    χ_zero := character_zero H0
    χ_add := character_add H0
    χ_ne := character_ne_zero H0
    χ_wt := hasWeight_character H0 hT
    χ_mem := fun a ha => character_mem H0 hle ha
    gen := hgen'
    a₀ := H0.a₀
    a₀_pos := H0.a₀_pos
    f_eq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hle hfa
    b₀ := H0.b₀ + (0 - exponentWeight H0 (H0.a₀, 0, H0.b₀)) / H0.w
    α_wt := hfw
    f_eq0 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hle hfu
    m₁ := (H0.b₁, 0, H0.c₁ + (1 - exponentWeight H0 (H0.b₁, 0, H0.c₁)) / H0.w)
    m₁_mem := ⟨⟨H0.b₁_nn, fun j => le_refl 0⟩, rfl, hTw⟩
    T_eq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hle hTu
    ny2 := ee
    y'' := y2
    differentialsSpanned := hU
    rank := fun R hR hf => by
      rw [(hB.away_chart hTS.chart hxE hx0).2] at hR
      exact H0.rank R hR.1 hf }⟩

theorem existsHomogeneousChartData_of_weightZeroIsUnit {k : Type u} [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroIsUnitOffCoordinateSpan k)
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsHomogeneousDataAwayOfPrimeMemSpan k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsHomogeneousChartData k := by
  intro p _ κ _ _ red ee m sb tb ph hFrobeniusLiftBase hpU K' K'' _ _ _ _ _ _ _ _ T E r c f hT hNn R hR hf
  obtain ⟨s₁, hs₁E, hs₁R, H0, hH0⟩ := hC p κ red ee m sb tb ph hFrobeniusLiftBase hpU K' K'' T E r c f hT hNn R hR hf
  have hs₁0 : algebraMap K' K'' s₁ ≠ 0 := hs₁R.2.1
  have hT₁ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.invariantChartSetting_away hB hT hs₁E hs₁0
  have hNn₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.parametersInBoundaryIdeal_away hB hT hNn hs₁E hs₁0
  have hpm : (p : K'') ∈ spanIn (away E (algebraMap K' K'' s₁)) (Set.range H0.x ∪ Set.range H0.y) := by
    by_contra hpn
    have hp0 : (p : K'') ∈ weightZeroPart (K' := K') (away E (algebraMap K' K'' s₁)) :=
      (mem_weightZeroPart_iff (T := T)).2 ⟨Subalgebra.natCast_mem _ p, ⟨(p : K'), by simp⟩⟩
    have hpU := hH0 _ hp0 hpn
    obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 (hT.p_mem R hR)
    have hρ' : (p : K'') = (ρ : K'') * algebraMap K' K'' f := by rw [← hρ, Subalgebra.smul_def, smul_eq_mul]
    apply hf.2
    have hf0 : algebraMap K' K'' f ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact hT.f_ne
    refine ⟨hf.1, hf0, ?_⟩
    have hρ0 : (ρ : K'') ≠ 0 := fun h => hpU.2.1 (by rw [hρ', h, zero_mul])
    have e : (algebraMap K' K'' f)⁻¹ = (ρ : K'') * (p : K'')⁻¹ := by
      rw [hρ']; field_simp
    rw [e]; exact R.mul_mem ρ.2 hpU.2.2
  obtain ⟨s₂, hs₂E, hs₂m, ⟨H⟩⟩ := hG p κ red ee m sb tb ph hFrobeniusLiftBase hpU K' K'' T _ r c f hT₁ hNn₁ H0 hpm
  have hs₂R : IsUnitIn R (algebraMap K' K'' s₂) := hH0 _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.algebraMap_mem_weightZeroPart hs₂E) hs₂m
  have hs₂0 : algebraMap K' K'' s₂ ≠ 0 := hs₂R.2.1
  obtain ⟨n, hn⟩ := (hB.mem_away hs₁E hs₁0).1 hs₂E
  set a : K'' := algebraMap K' K'' s₁
  set b : K'' := algebraMap K' K'' s₂
  have ha1 : a⁻¹ ∈ away (away E a) b := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away _ _)
  have hb1 : b⁻¹ ∈ away (away E a) b := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away _ _
  have hE : E ≤ away (away E a) b := (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _).trans (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _)
  have hsE : a ^ (n + 1) * b ∈ E := by
    have e : a ^ (n + 1) * b = a * (a ^ n * b) := by ring
    rw [e]; exact E.mul_mem hs₁E hn
  have heq : away E (a ^ (n + 1) * b) = away (away E a) b := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset hE ?_)
      rintro _ rfl
      rw [mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ha1 _) hb1
    · have h1 : away E a ≤ away E (a ^ (n + 1) * b) := by
        refine Algebra.adjoin_le (Set.union_subset (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _) ?_)
        rintro _ rfl
        have : a⁻¹ = (a ^ n * b) * (a ^ (n + 1) * b)⁻¹ := by field_simp; ring
        rw [this]
        exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _ hn) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away _ _)
      refine Algebra.adjoin_le (Set.union_subset h1 ?_)
      rintro _ rfl
      have : b⁻¹ = a ^ (n + 1) * (a ^ (n + 1) * b)⁻¹ := by field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _ (E.pow_mem hs₁E _))
        (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away _ _)
  refine ⟨s₁ ^ (n + 1) * s₂, ?_, ?_, ?_⟩
  · simpa [a, b] using hsE
  · simpa [a, b] using Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_pow hs₁R (n + 1)) hs₂R
  · have : algebraMap K' K'' (s₁ ^ (n + 1) * s₂) = a ^ (n + 1) * b := by simp [a, b]
    rw [this, heq]; exact ⟨H⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
