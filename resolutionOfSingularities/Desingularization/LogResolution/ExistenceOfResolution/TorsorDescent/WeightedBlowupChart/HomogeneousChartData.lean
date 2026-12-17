import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.UnramifiedWeightZeroPart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPointsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBaseSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivarianceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinatesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOneSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitWeightDivisibilitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroLocalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdealSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpanSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHomSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRingSupplement
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousDataCondition
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
universe u

theorem mk_zero_add_singleNu {k : Type u} [CommRing k] {K' K'' : Type u} [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']
    [Algebra K' K''] [IsScalarTower k K' K''] {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'}
    (H : HomogeneousCoordinates p T E r f) (a : Fin H.s → ℤ) (n m : ℤ) : ((a, 0, n) : Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) + singleNu H m = (a, 0, n + m) := by
  simp [singleNu]

theorem existsHomogeneousDataAwayOfPrimeMemSpan {k : Type u} [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) : ExistsHomogeneousDataAwayOfPrimeMemSpan k := by
  intro K' K'' _ _ _ _ _ _ _ _ p T E r c f hK hTS H0 hp
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  obtain ⟨s1', hs1, hs1m, hgen⟩ := exists_isGeneratedByMonomials_away H0 hB hTS
  obtain ⟨t, ht0, htm, hAC, hU⟩ := exists_formallyUnramified_weightZeroPart_away H0 hB hK hTS hp hs1 hs1m hgen
  obtain ⟨t', -, ht'⟩ := id ht0
  have ht'' : algebraMap K' K'' t' = t := by simpa using ht'
  have hs10 : algebraMap K' K'' s1' ≠ 0 := fun h =>
    hs1m (h ▸ (Submodule.span E (Set.range H0.x ∪ Set.range H0.y)).zero_mem)
  have ht0' : t ≠ 0 := fun h => htm (h ▸ (Submodule.span E (Set.range H0.x ∪ Set.range H0.y)).zero_mem)
  have he : algebraMap K' K'' (s1' * t') = algebraMap K' K'' s1' * t := by rw [map_mul, ht'']
  refine ⟨s1' * t', ?_, ?_, ?_⟩
  · rw [he]; exact E.mul_mem (weightZeroPart_le (K' := K') E hs1) (weightZeroPart_le (K' := K') E ht0)
  · rw [he]; exact mul_not_mem H0 hs1 ht0 hs1m htm
  rw [he]
  have hgen' := away_mul_of_away H0 hB hT hs1 ht0 hs10 ht0' hgen
  have hle : E ≤ away E (algebraMap K' K'' s1' * t) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E _
  have hf0 : IsUnitIn E (algebraMap K' K'' f / monomial H0 (H0.a₀, 0, H0.b₀)) := by rw [monomial_mk_zero]; exact H0.f_eq
  obtain ⟨hfw, hfu⟩ := weight_add_singleNu_eq_and_isUnitIn_div H0 hT (l0 := 0) (hasWeight_algebraMap f) hf0
  rw [mk_zero_add_singleNu] at hfw hfu
  have hT0 : IsUnitIn E (T / monomial H0 (H0.b₁, 0, H0.c₁)) := by rw [monomial_mk_zero]; exact H0.T_eq
  obtain ⟨hTw, hTu⟩ := weight_add_singleNu_eq_and_isUnitIn_div H0 hT (l0 := 1) (g := T) ⟨1, by simp⟩ hT0
  rw [mk_zero_add_singleNu] at hTw hTu
  refine ⟨{
    s := H0.s
    cc := H0.cc
    wt := weight H0
    q := (r : ℤ) / H0.w
    hq := by rw [show ((0, 0, 1) : Desingularization.SemistableReduction.BallFamilies.ExponentLattice H0.s H0.cc) = singleNu H0 1 from rfl, weight_singleNu, one_mul,
      Int.ediv_mul_cancel H0.w_dvd]
    χ := monomial H0
    χ_zero := monomial_zero H0
    χ_add := monomial_add H0
    χ_ne := monomial_ne_zero H0
    χ_wt := hasWeight_monomial H0 hT
    χ_mem := fun a ha => monomial_mem_of_mem_extendedMonoid H0 hle ha
    gen := hgen'
    a₀ := H0.a₀
    a₀_pos := H0.a₀_pos
    f_eq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hle (by
      have hν := homogeneousUnit_ne_zero H0
      have e : algebraMap K' K'' f / monomial H0 (H0.a₀, 0, 0) =
          algebraMap K' K'' f / monomial H0 (H0.a₀, 0, H0.b₀) * H0.ν ^ H0.b₀ := by
        rw [monomial_mk_zero, monomial_mk_zero, zpow_zero, mul_one, div_mul_eq_mul_div,
          mul_div_mul_right _ _ (zpow_ne_zero _ hν)]
      rw [e]
      exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_mul hf0 (isUnitIn_zpow H0.ν_unit _))
    b₀ := H0.b₀ + (0 - weight H0 (H0.a₀, 0, H0.b₀)) / H0.w
    α_wt := hfw
    f_eq0 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hle hfu
    m₁ := (H0.b₁, 0, H0.c₁ + (1 - weight H0 (H0.b₁, 0, H0.c₁)) / H0.w)
    m₁_mem := ⟨⟨H0.b₁_nn, fun j => le_refl 0⟩, rfl, hTw⟩
    T_eq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hle hTu
    formallyUnramified_weightZero := ⟨hAC, hU⟩
    rank := H0.rank }⟩

theorem existsHomogeneousChartData_of_coordinatesAway_of_dataAway {k : Type u} [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hC : ExistsHomogeneousCoordinatesAway k) (hG : ExistsHomogeneousDataAwayOfPrimeMemSpan k) :
    ExistsHomogeneousChartData k := by
  intro K' K'' _ _ _ _ _ _ _ _ p T E r c f hK hT R hR hf
  obtain ⟨s₁, hs₁E, hs₁R, H0, hH0⟩ := hC K' K'' p T E r c f hK hT R hR hf
  have hs₁0 : algebraMap K' K'' s₁ ≠ 0 := hs₁R.2.1
  have hT₁ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.invariantChartSetting_away hB hT hs₁E hs₁0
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
  obtain ⟨s₂, hs₂E, hs₂m, ⟨H⟩⟩ := hG K' K'' p T _ r c f hK hT₁ H0 hpm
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

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
