import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapClauses
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
namespace Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
universe u

section

open AddMonoidAlgebra

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IteratedChartOverlap : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (O O' : Subalgebra k K) (l l' : Fin r → K),
    (∀ D, l D ≠ 0) → (∀ D, l' D ≠ 0) → ∀ (c ci c' ci' : K), c ∈ O → c * ci = 1 → c' ∈ O' → c' * ci' = 1 →
    Algebra.adjoin k ((O : Set K) ∪ O') = Algebra.adjoin k ((O : Set K) ∪ {ci}) →
    Algebra.adjoin k ((O' : Set K) ∪ O) = Algebra.adjoin k ((O' : Set K) ∪ {ci'}) →
    (∀ D, l D / l' D ∈ Algebra.adjoin k ((O : Set K) ∪ O') ∧ l' D / l D ∈ Algebra.adjoin k ((O : Set K) ∪ O')) →
    ∀ (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn cn' : K) (nn nn' : Fin r → ℤ), cn ≠ 0 → cn' ≠ 0 →
    (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Gn → (single nn' cn' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Gn' →
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) Gn =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) Gn' →
    ∀ (GJ GJ' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ cJ' : K) (nJ nJ' : Fin r → ℤ), cJ ≠ 0 → cJ' ≠ 0 →
    (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ GJ → (single nJ' cJ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ GJ' →
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')) GJ =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')) GJ' →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ')

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.CompatibleOverlapOfDegreeZeroOverlap : Prop :=
  ∀ (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K] (r : ℕ),
    (∀ x : k, ∃ a : A, algebraMap A K a = algebraMap k K x) →
    ∀ (R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R' → _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R' R → ∀ (C C' : Subalgebra A K),
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set K) →
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C' : Set K) →
    ∀ (cπ cπ' : K) (nπ nπ' : Fin r → ℤ), cπ ≠ 0 → cπ' ≠ 0 →
    (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R → (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R' → ∀ (v v' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r),
    v ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R') → v' ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R') →
    (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = v * single nπ' cπ' → (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = v' * single nπ cπ →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsCompatibleChartOverlap A R R' C C' cπ cπ' nπ nπ'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.iteratedNormalizedBlowupChart_overlap : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IteratedChartOverlap.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ hl hl' _ _ _ _ hcO hcci hcO' hcci' hOO hOO' hll _ _ _ _ _ _ hcn hcn' hgn hgn' hspn
    _ _ _ _ _ _ hcJ hcJ' hgJ hgJ' hspJ =>
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_iteratedNormalizedBlowupChart hl hl' hcO hcci hcO' hcci' hOO hOO' hll hcn hcn' hgn hgn' hspn hcJ hcJ' hgJ hgJ' hspJ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.compatibleOverlap_of_degreeZeroOverlap : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.CompatibleOverlapOfDegreeZeroOverlap.{u} :=
  fun _ _ _ _ _ _ _ _ _ hkA _ _ h h' _ _ hC hC' _ _ _ _ hcπ hcπ' hπ hπ' _ _ hv hv' hπv hπv' =>
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isCompatibleChartOverlap_of_overlap hkA h h' hC hC' hcπ hcπ' hπ hπ' hv hv' hπv hπv'

end

end Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
