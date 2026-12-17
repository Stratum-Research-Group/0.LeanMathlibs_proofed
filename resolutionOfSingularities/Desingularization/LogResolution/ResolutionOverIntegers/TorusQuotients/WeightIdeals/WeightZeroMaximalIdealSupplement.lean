import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.CoordinateMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.GenerationByMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.WeightZeroMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOneSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomialsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdealSupplement
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.isMaximal_weightZeroMaximal : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.one_not_mem H (by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroMaximal] using h), fun J x hJ hx hxJ => ?_⟩
  obtain ⟨b, hb, hab⟩ := H.max0 x x.2 hx
  have h1 : x * ⟨b, hb⟩ - 1 ∈ J :=
    hJ (show ((x * ⟨b, hb⟩ - 1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) : K'') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H by push_cast; exact hab)
  have h2 : x * ⟨b, hb⟩ ∈ J := J.mul_mem_right _ hxJ
  have h3 := J.sub_mem h2 h1
  simpa using h3

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMonomialsInMaximal : Set K'' := {g | ∃ a ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weight H a = 0 ∧ g = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial H a ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial H a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exponentMonomial_single_one (i : Fin H.s ⊕ Fin H.cc) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateMonomial H (Pi.single i 1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinates H i ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateMonomialWeight H (Pi.single i 1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateWeight H i := by
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateMonomial_and_weight_add_single_nat H 0 i 1
  simp only [zero_add] at h1 h2
  refine ⟨by rw [h1]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateMonomial], by rw [h2]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateMonomialWeight]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_mem_span_weightZeroMonomials_of_mem_span {R : Subalgebra k K''} (i : Fin H.s ⊕ Fin H.cc) {x : K''}
    (hx : x ∈ Submodule.span R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomialGeneratorsOfWeight H (-_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateWeight H i))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinates H i * x ∈ Submodule.span R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMonomialsInMaximal H) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, hw, rfl⟩ := h
    obtain ⟨hm1, hm2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exponentMonomial_single_one H i
    have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exponentOfMonomial_mem_extendedMonoid H (Pi.single i 1) 0
    refine Submodule.subset_span ⟨a + _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exponentOfMonomial H (Pi.single i 1) 0,
      ⟨fun j => add_nonneg (ha.1 j) (hq.1 j), fun j => add_nonneg (ha.2 j) (hq.2 j)⟩, ?_, ?_, ?_⟩
    · rw [map_add, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weight_exponentOfMonomial, hm2]; ring
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_exponentOfMonomial, hm1]; simp [mul_comm]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_exponentOfMonomial, hm1]; simp only [zpow_zero, mul_one]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_mem_coordinateSpan H (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_mem_of_mem_extendedMonoid H le_rfl ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinates_mem_coordinateSpan H i)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, ← smul_eq_mul, ← Subalgebra.smul_def]
    exact Submodule.smul_mem _ _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_pow_mul_mem_span_monomials_of_mem_maximal [FaithfulSMul k K''] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (ht : Transcendental K' T) (hinv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T E)
    {s1 : K''} (hs1 : s1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (hs10 : s1 ≠ 0) (hgen : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.IsGeneratedByMonomials H (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E s1)) {b : K''}
    (hb0 : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (hbm : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H) :
    ∃ n : ℕ, s1 ^ n * b ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMonomialsInMaximal H) := by
  obtain ⟨hbE, hbw⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).1 hb0
  obtain ⟨ee, hee, hsum⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_homogeneous_coeffs_of_mem_spanIn ht hinv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinates H) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateWeight H) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinates_mem H) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_coordinates H) hbE hbw
    (by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.range_coordinates]; exact hbm)
  have h1 : b ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E s1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMonomialsInMaximal H) := by
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_mem_span_weightZeroMonomials_of_mem_span H i ?_
    have h2 := hgen (0 - _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateWeight H i) (ee i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s1 (hee i).1) (hee i).2
    rw [zero_sub] at h2
    exact h2
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_pow_mul_mem_span_of_mem_span_away hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental ht) hs1 hs10 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.away_mul_of_away [FaithfulSMul k K''] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hT : T ≠ 0) {s t : K''}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E)
    (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hgen : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.IsGeneratedByMonomials H (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E s)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.IsGeneratedByMonomials H (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s * t)) := by
  intro l g hg hgw
  have hsE := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_le (K' := K') E hs
  have htE := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_le (K' := K') E ht
  have hst := E.mul_mem hsE htE
  have hst0 : s * t ≠ 0 := mul_ne_zero hs0 ht0
  obtain ⟨n, hn⟩ := (hB.mem_away hst hst0).1 hg
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.away_le_away_mul (E := E) hsE htE hs0 ht0
  have hstw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 (s * t) :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E).mul_mem hs ht)).2
  have hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l ((s * t) ^ n * g) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_congr (by ring) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_mul hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_pow hstw n) hgw)
  have h1 := hgen l _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s hn) hw
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_span_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_mono (K' := K') (T := T) hle) h1
  have hinv : ((s * t) ^ n)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s * t)) := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).2 ⟨?_, ?_⟩
    · rw [← inv_pow]; exact Subalgebra.pow_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E _) n
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_congr (by ring) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_pow hstw n))
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_mem_span hinv h2
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hst0), one_mul] at h3

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdealSupplement
