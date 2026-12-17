import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.BaseChangeOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.BaseChangePairs
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CommonDenominators
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CoverImages
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.SpanTransport
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizedChartBaseChange
universe u

section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.baseChange_normalizedLaurentChart (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)] [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)]
    (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ : ∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) (a : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0)
    {r : ℕ} (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin r → FractionRing Γ(W.variety.X, ⊤))
    (hA : ∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ a O) (fun D => φ (l D)) := by
  refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedLaurentChart φ _ (fun c => Or.inl ⟨_, (hφ _).symm⟩) O l ?_
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b φ hφ a ha r (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)
    (fun x => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hA x, rfl⟩))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.algebraMap_mem_normalizedLaurentChart {K : Type u} [Field K] [Algebra k K] {A : Type u} [CommRing A] [Algebra A K] {r : ℕ}
    (O : Subalgebra k K) (l : Fin r → K) (hA : ∀ x : A, algebraMap A K x ∈ O) (x : A) :
    (AddMonoidAlgebra.single 0 (algebraMap A K x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hA x, rfl⟩))))

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizedChartBaseChange
