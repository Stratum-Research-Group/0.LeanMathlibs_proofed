import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ComponentHoms
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SecondGeneratorComponents
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdGeneratorComponents
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_thirdGeneratorSet {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hC : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C) (hJX : ∀ i l l', C.jetGenerator i l l' ∈ C.secondChartAlgebra i l)
    (hovJ : ∀ i l i' l', Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i' l')) (Set.range (C.jetGenerator i l)) =
      Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i' l')) (Set.range (C.jetGenerator i' l')))
    (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S)
    (hB : ∀ a : A, (AddMonoidAlgebra.single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S)
    (i₀ : Fin C.chartCount) (l₀ : Fin (C.centerCount i₀)) (hX : ∀ x ∈ C.secondChartAlgebra i₀ l₀, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C S, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C S := by
  classical
  intro x hx n
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra S hB with hRdef
  have hXR : ∀ z ∈ C.secondChartAlgebra i₀ l₀, z ∈ R := fun z hz => hX z hz
  have hw : ∀ m, ∃ d c, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single d c) = C.jetGenerator i₀ l₀ m ∧ (single d c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S := fun m => by
    have h0 := hC.2.2 i₀ l₀ m
    refine h0.elim fun d hd => hd.elim fun c hc => ⟨d, c, hc.2.symm, ?_⟩
    have h1 := hX _ (hJX i₀ l₀ m)
    refine h1.elim fun y hy => ?_
    have e : y = single d c := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective (hy.2.trans hc.2)
    rw [← e]; exact hy.1
  choose d c hdc hdS using hw
  set w : Fin (C.jetCount i₀ l₀) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r := fun m => single (d m) (c m) with hwdef
  have hrange : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' Set.range w = Set.range (C.jetGenerator i₀ l₀) := by
    rw [← Set.range_comp]; exact congrArg Set.range (funext hdc)
  have hU0 : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ (C.secondChartAlgebra i₀ l₀ : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ≤ R :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => hz) hXR)
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ Submodule.span R (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' Set.range w) := by
    rw [hrange]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hU0 (hx.2 i₀ l₀)
  have h2 : x ∈ Submodule.span S (Set.range w) := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_laurentToMonomialFractionField_mem S hB _ h1
  have hH : ∀ z ∈ Set.range w, ∀ n', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n' z ∈ Submodule.span S (Set.range w) := by
    intro z hz n'
    refine hz.elim fun m hm => ?_
    rw [← hm]
    by_cases e : n' = d m
    · rw [hwdef, e, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_single_self]; exact Submodule.subset_span ⟨m, rfl⟩
    · rw [hwdef, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_single_of_ne e]; exact Submodule.zero_mem _
  have h3 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ Submodule.span S (Set.range w) := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_span hS hH x h2 n
  have h4 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image S R (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (fun z hz => ⟨z, hz, rfl⟩) (Set.range w) _ h3
  rw [hrange] at h4
  refine ⟨hS _ hx.1 n, fun i l => ?_⟩
  set U := Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) with hUdef
  have hRU : R ≤ U := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hVU : Algebra.adjoin A ((C.secondChartAlgebra i₀ l₀ : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i l) ≤ U :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl (hX z hz)))
      (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
  have hgen : Set.range (C.jetGenerator i₀ l₀) ⊆ Submodule.span U (Set.range (C.jetGenerator i l)) := by
    rintro _ ⟨m, rfl⟩
    have hm : C.jetGenerator i₀ l₀ m ∈ Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i₀ l₀ : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i l))
        (Set.range (C.jetGenerator i l)) := by
      rw [← hovJ i₀ l₀ i l]; exact Submodule.subset_span ⟨m, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hVU hm
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le_of_subset_span hRU hgen h4

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdGeneratorComponents
