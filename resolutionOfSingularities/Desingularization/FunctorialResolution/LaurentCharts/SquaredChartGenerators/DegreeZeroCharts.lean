import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.Integrality
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.DegreeZeroCharts
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.degree_zero_part_chart (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S)
    (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ C3)
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S) (L : List (FractionRing A)) (hL1 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a) (w a) ∈ L)
    (hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c)) (a0 : Fin m) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a0) (w a0)) :
        Set (FractionRing A)) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.degree_zero_part_chart_of_squares S hS C3 hC3 τ hτ hτS w c hk hc hxS L hL1 hL2 a0

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_squares_eq_top (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S)
    (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A) (_hc : ∀ a, c a ≠ 0)
    (_hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S) (L : List (FractionRing A)) (hL1 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a) (w a) ∈ L)
    (hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c)) (g : FractionRing A) (hgL : g ∈ L) (hg : g ≠ 0) :
    (1 : FractionRing A) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g)
      (Set.range fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a) (w a) * g⁻¹) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.span_squares_eq_top_of_mem S hS C3 hC3 τ hτ hτS w c L hL1 hL2 g hgL hg

omit [Algebra k (FractionRing A)] in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.localization_swap (C3 : Subalgebra A (FractionRing A)) (L : List (FractionRing A)) (g g' : FractionRing A)
    (hg : g ∈ L) (hg' : g' ∈ L) (hg0 : g ≠ 0) (hg0' : g' ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g) (g' * g⁻¹) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g') (g * g'⁻¹) :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.localization_le C3 L g g' hg hg0 hg0') (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.localization_le C3 L g' g hg' hg0' hg0)

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.DegreeZeroCharts
