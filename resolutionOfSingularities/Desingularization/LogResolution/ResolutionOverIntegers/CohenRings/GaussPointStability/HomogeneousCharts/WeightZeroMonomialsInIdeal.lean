import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousUnitWeight
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitWeightDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff weightZeroPart_le hasWeight_congr hasWeight_inv hasWeight_mul hasWeight_pow exists_homogeneous_coeffs_of_mem_spanIn mem_span_of_le mul_mem_span weightZeroPart_mono exists_pow_mul_mem_span_of_mem_span_away away_le_away_mul)
universe u


section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

def weightZeroMonomialsInIdeal : Set K'' := {g | ∃ a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc, exponentWeight H a = 0 ∧ g = character H a ∧ character H a ∈ coordinateIdealSet H}

theorem coordinateMonomial_single_one (i : Fin H.s ⊕ Fin H.cc) : coordinateMonomial H (Pi.single i 1) = coordinates H i ∧ coordinateMonomialWeight H (Pi.single i 1) = coordinateWeight H i := by
  obtain ⟨h1, h2⟩ := coordinateMonomial_and_weight_add_single_nat H 0 i 1
  simp only [zero_add] at h1 h2
  refine ⟨by rw [h1]; simp [coordinateMonomial], by rw [h2]; simp [coordinateMonomialWeight]⟩

theorem coordinates_mul_mem_span_weightZeroMonomialsInIdeal {R : Subalgebra k K''} (i : Fin H.s ⊕ Fin H.cc) {x : K''}
    (hx : x ∈ Submodule.span R (monomialGeneratorsOfWeight H (-coordinateWeight H i))) : coordinates H i * x ∈ Submodule.span R (weightZeroMonomialsInIdeal H) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, hw, rfl⟩ := h
    obtain ⟨hm1, hm2⟩ := coordinateMonomial_single_one H i
    have hq := exponentOfMonomial_mem_extendedMonoid H (Pi.single i 1) 0
    refine Submodule.subset_span ⟨a + exponentOfMonomial H (Pi.single i 1) 0,
      ⟨fun j => add_nonneg (ha.1 j) (hq.1 j), fun j => add_nonneg (ha.2 j) (hq.2 j)⟩, ?_, ?_, ?_⟩
    · rw [map_add, hw, exponentWeight_exponentOfMonomial, hm2]; ring
    · rw [character_add, character_exponentOfMonomial, hm1]; simp [mul_comm]
    · rw [character_add, character_exponentOfMonomial, hm1]; simp only [zpow_zero, mul_one]
      exact mul_mem_coordinateIdealSet H (character_mem H le_rfl ha) (coordinates_mem_coordinateIdealSet H i)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, ← smul_eq_mul, ← Subalgebra.smul_def]
    exact Submodule.smul_mem _ _ hx

theorem exists_pow_mul_mem_span_weightZeroMonomialsInIdeal [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (ht : Transcendental K' T) (hinv : IsWeightInvariant (K' := K') T E)
    {s1 : K''} (hs1 : s1 ∈ weightZeroPart (K' := K') E) (hs10 : s1 ≠ 0) (hgen : IsGeneratedByMonomials H (away E s1)) {b : K''}
    (hb0 : b ∈ weightZeroPart (K' := K') E) (hbm : b ∈ coordinateIdealSet H) :
    ∃ n : ℕ, s1 ^ n * b ∈ Submodule.span (weightZeroPart (K' := K') E) (weightZeroMonomialsInIdeal H) := by
  obtain ⟨hbE, hbw⟩ := (mem_weightZeroPart_iff (T := T)).1 hb0
  obtain ⟨ee, hee, hsum⟩ := exists_homogeneous_coeffs_of_mem_spanIn ht hinv (coordinates H) (coordinateWeight H) (coordinates_mem H) (hasWeight_coordinates H) hbE hbw
    (by unfold spanIn; rw [range_coordinates]; exact hbm)
  have h1 : b ∈ Submodule.span (weightZeroPart (K' := K') (away E s1)) (weightZeroMonomialsInIdeal H) := by
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => coordinates_mul_mem_span_weightZeroMonomialsInIdeal H i ?_
    have := hgen (0 - coordinateWeight H i) (ee i) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s1 (hee i).1) (hee i).2
    rw [zero_sub] at this; exact this
  exact exists_pow_mul_mem_span_of_mem_span_away hB (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental ht) hs1 hs10 h1

theorem isGeneratedByMonomials_away_mul [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hT : T ≠ 0) {s t : K''} (hs : s ∈ weightZeroPart (K' := K') E)
    (ht : t ∈ weightZeroPart (K' := K') E) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hgen : IsGeneratedByMonomials H (away E s)) :
    IsGeneratedByMonomials H (away E (s * t)) := by
  intro l g hg hgw
  have hsE := weightZeroPart_le (K' := K') E hs
  have htE := weightZeroPart_le (K' := K') E ht
  have hst := E.mul_mem hsE htE
  have hst0 : s * t ≠ 0 := mul_ne_zero hs0 ht0
  obtain ⟨n, hn⟩ := (hB.mem_away hst hst0).1 hg
  have hle := away_le_away_mul (E := E) hsE htE hs0 ht0
  have hstw : HasWeight (K' := K') T 0 (s * t) :=
    ((mem_weightZeroPart_iff (T := T)).1 ((weightZeroPart (K' := K') E).mul_mem hs ht)).2
  have hw : HasWeight (K' := K') T l ((s * t) ^ n * g) :=
    hasWeight_congr (by ring) (hasWeight_mul hT (hasWeight_pow hstw n) hgw)
  have h1 := hgen l _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s hn) hw
  have h2 := mem_span_of_le (weightZeroPart_mono (K' := K') (T := T) hle) h1
  have hinv : ((s * t) ^ n)⁻¹ ∈ weightZeroPart (K' := K') (away E (s * t)) := by
    refine (mem_weightZeroPart_iff (T := T)).2 ⟨?_, ?_⟩
    · rw [← inv_pow]; exact Subalgebra.pow_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E _) n
    · exact hasWeight_congr (by ring) (hasWeight_inv (hasWeight_pow hstw n))
  have h3 := mul_mem_span hinv h2
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hst0), one_mul] at h3

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
