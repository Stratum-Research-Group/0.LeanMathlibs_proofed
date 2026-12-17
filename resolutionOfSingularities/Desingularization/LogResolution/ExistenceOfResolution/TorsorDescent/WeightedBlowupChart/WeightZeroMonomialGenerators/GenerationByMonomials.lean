import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.CoordinateMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOneSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpanSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomialsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.GenerationByMonomials
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates p T E r f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.IsGeneratedByMonomials (E' : Subalgebra k K'') : Prop :=
  ∀ (l : ℤ) (g : K''), g ∈ E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l g → g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomialGeneratorsOfWeight H l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_isGeneratedByMonomials_away [FaithfulSMul k K'] [FaithfulSMul k K''] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {c : K'}
    (hTS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f) :
    ∃ s : K', algebraMap K' K'' s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E ∧ algebraMap K' K'' s ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.IsGeneratedByMonomials H (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (algebraMap K' K'' s)) := by
  classical
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  choose tt htt1 htt using _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_sub_one_mem_mul_mem_span H hB hTS
  set t : ℕ → K'' := fun j => (tt (j : ℤ) : K'')
  have ht0 : ∀ j, t j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E := fun j => (tt (j : ℤ)).2
  have htm : ∀ j, t j ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H := fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.not_mem_of_sub_one_mem H (htt1 (j : ℤ))
  obtain ⟨hs0, hsm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.prod_mem_weightZeroPart_and_not_mem H t ht0 htm (Finset.range H.w)
  obtain ⟨s, -, hseq⟩ := id hs0
  have hseq' : algebraMap K' K'' s = ∏ j ∈ Finset.range H.w, t j := by simpa using hseq
  refine ⟨s, hseq' ▸ hs0, hseq' ▸ hsm, ?_⟩
  rw [hseq']
  set sE := ∏ j ∈ Finset.range H.w, t j
  have hsE : sE ∈ E := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_le E hs0
  have hsw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 sE := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).1 hs0).2
  have hsne : sE ≠ 0 := by
    intro h; apply hsm; rw [h]; exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem
  intro l g hg hgw
  obtain ⟨n, hn⟩ := (hB.mem_away hsE hsne).1 hg
  have hw0 : (0 : ℤ) < H.w := by exact_mod_cast H.w_pos
  set q := l / (H.w : ℤ)
  set l0 := l % (H.w : ℤ)
  have hl0 : 0 ≤ l0 := Int.emod_nonneg _ hw0.ne'
  have hl0w : l0 < H.w := Int.emod_lt_of_pos _ hw0
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hl0
  have hjr : j ∈ Finset.range H.w := by rw [Finset.mem_range]; omega
  set h := sE ^ n * g * H.ν ^ (-q)
  have hhE : h ∈ E := E.mul_mem hn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.zpow_mem_of_isUnitIn H.ν_unit _)
  have hhw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T (j : ℤ) h := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_congr ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_mul hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_mul hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_pow hsw n) hgw) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_zpow H.ν_wt (-q)))
    rw [← hj]; simp only [l0, q, Int.emod_def]; ring
  have h1 := htt (j : ℤ) h hhE hhw
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.homogeneousUnit_zpow_mul_mem_span H q h1
  have hl : (j : ℤ) + q * H.w = l := by
    rw [← hj]; simp only [l0, q]; rw [Int.emod_def]; ring
  rw [hl] at h2
  have hle : E ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E sE := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E sE
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_span_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_mono (K' := K') (T := T) hle) h2
  set tj : K'' := (tt (j : ℤ) : K'')
  have htj0 : tj ≠ 0 := by
    intro h0; apply htm j; show tj ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H; rw [h0]
    exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem
  have hrest : sE = tj * ∏ i ∈ (Finset.range H.w).erase j, t i := (Finset.mul_prod_erase _ t hjr).symm
  have hrestE : ∏ i ∈ (Finset.range H.w).erase j, t i ∈ E :=
    E.prod_mem fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_le E (ht0 i)
  have hinvs : sE⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E sE := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E sE
  have htjinv : tj⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E sE := by
    have e : tj⁻¹ = (∏ i ∈ (Finset.range H.w).erase j, t i) * sE⁻¹ := by
      rw [hrest]; field_simp [htj0]
      have : ∏ i ∈ (Finset.range H.w).erase j, t i ≠ 0 := by
        intro h0; apply hsne; rw [hrest, h0, mul_zero]
      field_simp
    rw [e]; exact Subalgebra.mul_mem _ (hle hrestE) hinvs
  set cc : K'' := (sE⁻¹) ^ n * tj⁻¹
  have hccA : cc ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E sE := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hinvs _) htjinv
  have hccw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 cc := by
    have htjw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 tj := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).1 (ht0 j)).2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_congr (by ring) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_mul hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_inv hsw) n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_inv htjw))
  have hcc0 : cc ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E sE) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).2 ⟨hccA, hccw⟩
  have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_mem_span hcc0 h3
  have hgeq : cc * (H.ν ^ q * (tj * h)) = g := by
    simp only [cc, h, zpow_neg]
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.homogeneousUnit_ne_zero H
    field_simp
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hsne), one_mul]
  rw [hgeq] at h4
  exact h4

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.GenerationByMonomials
