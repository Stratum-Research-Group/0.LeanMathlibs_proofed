import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.Definitions
universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial (D : Fin r) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (-(2 • Pi.single D 1)) c

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart (O : Subalgebra k K) (l : Fin r → K) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((fun x : K => AddMonoidAlgebra.single 0 x) '' (O : Set K) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := K) D) ∪
    Set.range (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D)))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O : Subalgebra k K) (l : Fin r → K) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  (integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  let R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)
  (integralClosure R' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ)
    (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) GJ cJ nJ

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentChartProperties : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (O : Subalgebra k K) (l : Fin r → K), (∀ D, l D ≠ 0) →
    (∀ D, l D ∈ O) →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧ (∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := K) D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧
    (IsIntegrallyClosedIn O K →
      ∀ x : K, AddMonoidAlgebra.single 0 x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ↔ x ∈ O)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedBlowupTransport : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (ι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), Function.Injective ι →
    (∀ a : A, ι (AddMonoidAlgebra.single 0 (algebraMap A _ a)) =
        algebraMap (MvPolynomial (Fin r) A) _ (MvPolynomial.C a)) →
    (∀ D, ι (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := FractionRing A) D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D = 1) →
    ∀ (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (c : FractionRing A)
      (n : Fin r → ℤ), c ≠ 0 →
      ι '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
        {y | IsIntegral (Algebra.adjoin ℤ (ι '' ((R : Set _) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))) y}

end

end Desingularization.FunctorialResolution.LaurentCharts.Definitions
