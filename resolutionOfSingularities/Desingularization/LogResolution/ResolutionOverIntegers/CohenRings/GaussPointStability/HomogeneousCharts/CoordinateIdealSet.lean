import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightZeroCoordinateIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOne
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (weightZeroPart_le smul_eq_coe_mul mem_and_hasWeight_of_mem_span)
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem exists_sub_one_mem_mul_mem_span_monomialGenerators [FaithfulSMul k K'] [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {c : K'}
    (hTS : InvariantChartSetting p T E r c f) (l : ℤ) :
    ∃ t : weightZeroPart (K' := K') E, t - 1 ∈ weightZeroCoordinateIdeal H ∧
      ∀ g ∈ E, HasWeight (K' := K') T l g → (t : K'') * g ∈ Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H l) := by
  obtain ⟨-, hfin, -, -⟩ := gradedChartDecomposition_of_chartAxioms k hB K' K'' T E r c hTS.tr hTS.pos hTS.chart hTS.inv hTS.unit
  obtain ⟨S, hSf, hSE, hSw, hsub⟩ := hfin l
  set P := Submodule.span (weightZeroPart (K' := K') E) S
  have hPmem : ∀ x ∈ P, x ∈ E ∧ HasWeight (K' := K') T l x :=
    fun x hx => mem_and_hasWeight_of_mem_span hTS.tr (fun g hg => ⟨hSE hg, hSw g hg⟩) hx
  have hP : ∀ g ∈ E, HasWeight (K' := K') T l g → g ∈ P := fun g hg hw => hsub ⟨hg, hw⟩
  have hle : P ≤ Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H l) ⊔ weightZeroCoordinateIdeal H • P := by
    intro x hx
    have h1 := mem_span_monomialGenerators_sup_remainderTerms H hTS.tr hTS.inv ((H.s + H.cc) * (r - 1) + 1) l (hPmem x hx).1 (hPmem x hx).2
    exact (sup_le_sup_left (span_remainderTerms_le_smul H hTS.tr hTS.unit hTS.pos _ (by omega) l P hP) _) h1
  obtain ⟨t, ht1, htP⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (Submodule.fg_span hSf) le_rfl hle
  refine ⟨t, ht1, fun g hg hw => ?_⟩
  have := htP (Submodule.smul_mem_pointwise_smul g t P (hP g hg hw))
  first
    | (rwa [smul_eq_coe_mul] at this)
    | exact this

theorem one_not_mem_coordinateIdealSet : (1 : K'') ∉ coordinateIdealSet H := H.mm_ne

theorem not_mem_coordinateIdealSet_of_sub_one_mem {t : weightZeroPart (K' := K') E} (ht : t - 1 ∈ weightZeroCoordinateIdeal H) : (t : K'') ∉ coordinateIdealSet H := by
  intro h
  apply one_not_mem_coordinateIdealSet H
  have := (Submodule.span E (Set.range H.x ∪ Set.range H.y)).sub_mem h ht
  have e : (t : K'') - ((t - 1 : weightZeroPart (K' := K') E) : K'') = 1 := by simp
  rw [e] at this; exact this

theorem mul_not_mem_coordinateIdealSet {a b : K''} (ha0 : a ∈ weightZeroPart (K' := K') E) (hb0 : b ∈ weightZeroPart (K' := K') E) (ha : a ∉ coordinateIdealSet H)
    (hb : b ∉ coordinateIdealSet H) : a * b ∉ coordinateIdealSet H := by
  intro hab
  obtain ⟨a', ha', hac⟩ := H.max0 a ha0 ha
  obtain ⟨b', hb', hbc⟩ := H.max0 b hb0 hb
  have hE := weightZeroPart_le (K' := K') E
  apply one_not_mem_coordinateIdealSet H
  have e1 : (1 : K'') = (a * b) * (a' * b') - ((a * a' - 1) * (b * b') + (b * b' - 1)) := by ring
  rw [e1]
  refine (Submodule.span E (Set.range H.x ∪ Set.range H.y)).sub_mem ?_ ?_
  · rw [mul_comm]; exact mul_mem_coordinateIdealSet H (E.mul_mem (hE ha') (hE hb')) hab
  · refine (Submodule.span E (Set.range H.x ∪ Set.range H.y)).add_mem ?_ hbc
    rw [mul_comm]; exact mul_mem_coordinateIdealSet H (E.mul_mem (hE hb0) (hE hb')) hac

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
