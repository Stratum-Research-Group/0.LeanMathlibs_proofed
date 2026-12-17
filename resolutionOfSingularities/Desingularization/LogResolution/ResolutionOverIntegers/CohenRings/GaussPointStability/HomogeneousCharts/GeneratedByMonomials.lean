import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousUnitPowers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff weightZeroPart_le hasWeight_congr hasWeight_inv hasWeight_mul hasWeight_pow hasWeight_zpow zpow_mem_of_isUnitIn mem_span_of_le mul_mem_span weightZeroPart_mono)
universe u


section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

def IsGeneratedByMonomials (E' : Subalgebra k K'') : Prop :=
  ∀ (l : ℤ) (g : K''), g ∈ E' → HasWeight (K' := K') T l g → g ∈ spanIn (weightZeroPart (K' := K') E') (monomialGeneratorsOfWeight H l)

theorem exists_isGeneratedByMonomials_away [FaithfulSMul k K'] [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {c : K'}
    (hTS : InvariantChartSetting p T E r c f) :
    ∃ s : K', algebraMap K' K'' s ∈ weightZeroPart (K' := K') E ∧ algebraMap K' K'' s ∉ coordinateIdealSet H ∧
      IsGeneratedByMonomials H (away E (algebraMap K' K'' s)) := by
  classical
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  choose tt htt1 htt using exists_sub_one_mem_mul_mem_span_monomialGenerators H hB hTS
  set t : ℕ → K'' := fun j => (tt (j : ℤ) : K'')
  have ht0 : ∀ j, t j ∈ weightZeroPart (K' := K') E := fun j => (tt (j : ℤ)).2
  have htm : ∀ j, t j ∉ coordinateIdealSet H := fun j => not_mem_coordinateIdealSet_of_sub_one_mem H (htt1 (j : ℤ))
  obtain ⟨hs0, hsm⟩ := prod_mem_weightZeroPart_not_mem_coordinateIdealSet H t ht0 htm (Finset.range H.w)
  obtain ⟨s, -, hseq⟩ := id hs0
  have hseq' : algebraMap K' K'' s = ∏ j ∈ Finset.range H.w, t j := by simpa using hseq
  refine ⟨s, hseq' ▸ hs0, hseq' ▸ hsm, ?_⟩
  rw [hseq']
  set sE := ∏ j ∈ Finset.range H.w, t j
  have hsE : sE ∈ E := weightZeroPart_le E hs0
  have hsw : HasWeight (K' := K') T 0 sE := ((mem_weightZeroPart_iff (T := T)).1 hs0).2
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
  have hhE : h ∈ E := E.mul_mem hn (zpow_mem_of_isUnitIn H.ν_unit _)
  have hhw : HasWeight (K' := K') T (j : ℤ) h := by
    refine hasWeight_congr ?_ (hasWeight_mul hT (hasWeight_mul hT (hasWeight_pow hsw n) hgw) (hasWeight_zpow H.ν_wt (-q)))
    rw [← hj]; simp only [l0, q, Int.emod_def]; ring
  have h1 := htt (j : ℤ) h hhE hhw
  have h2 := homogeneousUnit_zpow_mul_mem_span H q h1
  have hl : (j : ℤ) + q * H.w = l := by
    rw [← hj]; simp only [l0, q]; rw [Int.emod_def]; ring
  rw [hl] at h2
  have hle : E ≤ away E sE := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E sE
  have h3 := mem_span_of_le (weightZeroPart_mono (K' := K') (T := T) hle) h2
  set tj : K'' := (tt (j : ℤ) : K'')
  have htj0 : tj ≠ 0 := by
    intro h0; apply htm j; show tj ∈ coordinateIdealSet H; rw [h0]
    exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem
  have hrest : sE = tj * ∏ i ∈ (Finset.range H.w).erase j, t i := (Finset.mul_prod_erase _ t hjr).symm
  have hrestE : ∏ i ∈ (Finset.range H.w).erase j, t i ∈ E :=
    E.prod_mem fun i _ => weightZeroPart_le E (ht0 i)
  have hinvs : sE⁻¹ ∈ away E sE := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E sE
  have htjinv : tj⁻¹ ∈ away E sE := by
    have e : tj⁻¹ = (∏ i ∈ (Finset.range H.w).erase j, t i) * sE⁻¹ := by
      rw [hrest]; field_simp [htj0]
      have : ∏ i ∈ (Finset.range H.w).erase j, t i ≠ 0 := by
        intro h0; apply hsne; rw [hrest, h0, mul_zero]
      field_simp
    rw [e]; exact Subalgebra.mul_mem _ (hle hrestE) hinvs
  set cc : K'' := (sE⁻¹) ^ n * tj⁻¹
  have hccA : cc ∈ away E sE := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hinvs _) htjinv
  have hccw : HasWeight (K' := K') T 0 cc := by
    have htjw : HasWeight (K' := K') T 0 tj := ((mem_weightZeroPart_iff (T := T)).1 (ht0 j)).2
    exact hasWeight_congr (by ring) (hasWeight_mul hT (hasWeight_pow (hasWeight_inv hsw) n) (hasWeight_inv htjw))
  have hcc0 : cc ∈ weightZeroPart (K' := K') (away E sE) := (mem_weightZeroPart_iff (T := T)).2 ⟨hccA, hccw⟩
  have h4 := mul_mem_span hcc0 h3
  have hgeq : cc * (H.ν ^ q * (tj * h)) = g := by
    simp only [cc, h, zpow_neg]
    have := homogeneousUnit_ne_zero H
    field_simp
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hsne), one_mul]
  rw [hgeq] at h4
  exact h4

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
