import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.DegreeZeroCharts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.HomogeneousUnits
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.HomogeneousGenerators
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.PairwiseProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.UniformizerUnits
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.DegreeZeroSquares
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.prop_of_eq {α : Sort*} {X Y : α} (h : X = Y) {P : α → Prop} (hx : P X) : P Y := by
  subst h; exact hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.exists_list_one_mem_span_of_primes {A K : Type u} [CommRing A] [Field K] [Algebra A K] (C : Subalgebra A K) (P : K → Prop)
    (h : ∀ (q : Ideal C) [q.IsPrime], ∃ x : C, x ∉ q ∧ P x) :
    ∃ L : List K, (∀ x ∈ L, x ∈ C ∧ P x) ∧ (1 : K) ∈ Submodule.span C {x | x ∈ L} := by
  have hT : Ideal.span {x : C | P x} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx, hPx⟩ := h M
    exact hx (hle (Ideal.subset_span hPx))
  have h1 : (1 : C) ∈ Ideal.span {x : C | P x} := by rw [hT]; trivial
  obtain ⟨T, hTs, hT1⟩ := Submodule.mem_span_finite_of_mem_span h1
  refine ⟨T.toList.map Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y.2, hTs (Finset.mem_toList.1 hy)⟩
  · have hmap : ∀ z ∈ Submodule.span C (T : Set C),
        (z : K) ∈ Submodule.span C {x | x ∈ T.toList.map Subtype.val} := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩)
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      | smul a y _ hy =>
        have e : ((a • y : C) : K) = a • (y : K) := rfl
        rw [e]
        exact Submodule.smul_mem _ _ hy
    exact hmap 1 hT1

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k₀ : Type u} [Field k₀] [Algebra k₀ (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.localizationAt_one_eq_self (S : Subalgebra k₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S 1 = S := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset le_rfl ?_))
    (fun x hx => Algebra.subset_adjoin (Or.inl hx))
  rintro _ rfl
  rw [inv_one, ← AddMonoidAlgebra.one_def]
  exact S.one_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.adjoin_union_inv_one_eq {K : Type u} [Field K] [Algebra A K] (C3 : Subalgebra A K) :
    Algebra.adjoin A ((C3 : Set K) ∪ {(1 : K)⁻¹}) = C3 := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset le_rfl ?_))
    (fun x hx => Algebra.subset_adjoin (Or.inl hx))
  rintro _ rfl
  rw [inv_one]
  exact C3.one_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.span_eq_degreeZeroSquares_of_one (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S : Subalgebra k₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (C3 : Subalgebra A (FractionRing A)) (L : List (FractionRing A)) (X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hjy : _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C S = (Submodule.span S X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (hL : (Submodule.span C3 {g | g ∈ L} : Set (FractionRing A)) =
      {z | single 0 z ∈ Submodule.span S (Set.image2 (· * ·) X X)}) :
    (Submodule.span (Algebra.adjoin A ((C3 : Set (FractionRing A)) ∪ {(1 : FractionRing A)⁻¹})) {g | g ∈ L} :
      Set (FractionRing A)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S 1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S 1)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.adjoin_union_inv_one_eq C3, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.localizationAt_one_eq_self S, hL]
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan
  rw [hjy, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_image2_mul_span]

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.DegreeZeroSquares
