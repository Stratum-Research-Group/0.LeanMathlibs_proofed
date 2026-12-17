import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradingAndSnc

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_spanIn_singleton_of_eq_mul {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {g f : K}
    (t : K) (ht : t ∈ R) (h : f = t * g) : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g} := by
  subst h
  exact Submodule.smul_mem (Submodule.span R {g}) (⟨t, ht⟩ : R) (Submodule.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {E R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec E) : E ≤ R := by
  obtain ⟨P, _, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.chartRingEmbedding_of_grading_snc_ideal_parts (p : ℕ) [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.ExistsGradedDictionary.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.SncOfRegularSncAtPrimes.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdealIsSpanProd.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.GradedChartToroidal.{u} p := by
  intro A _ _ 𝒜 r0 T' w hA
  obtain ⟨K', K'', i1, i2, i3, i4, i5, i6, i7, i8, ι, c, f, hD⟩ := h1 A 𝒜 r0 T' w hA
  have hD' := hD
  have hA' := hA
  obtain ⟨hinj, hf, htr, htop, hch, hinv, hu, hf0, hwt⟩ := hD
  obtain ⟨_, _, _, _, _, _, hr0, hT1, _, _, _, hp, hreg⟩ := hA
  refine ⟨K', K'', i1, i2, i3, i4, i5, i6, i7, i8, ι, c, f, hinj, hf, ?_, hwt,
    h3 A 𝒜 r0 T' w K' K'' ι c f hA' hD'⟩
  refine ⟨htr, htop, hr0, hch, hinv, hu, ?_, hf0, ⟨T', rfl⟩, ?_, ?_, ?_⟩
  · rw [hf]
    exact ⟨_, rfl⟩
  · intro R hR
    refine ⟨1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_spanIn_singleton_of_eq_mul (ι (T' ^ (r0 - 1) * w)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.le_of_mem_spec hR ⟨_, rfl⟩) ?_⟩
    rw [pow_one, hf, ← map_mul]
    congr 1
    conv_lhs => rw [show r0 = (r0 - 1) + 1 by omega]
    ring
  · intro R hR
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hp
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_spanIn_singleton_of_eq_mul (ι a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.le_of_mem_spec hR ⟨_, rfl⟩) ?_
    rw [hf, ← map_mul, ha, map_natCast]
  · intro R hR
    rw [hf]
    exact h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'' A ι (T' ^ r0 * w) hinj hreg R hR

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradingAndSnc
