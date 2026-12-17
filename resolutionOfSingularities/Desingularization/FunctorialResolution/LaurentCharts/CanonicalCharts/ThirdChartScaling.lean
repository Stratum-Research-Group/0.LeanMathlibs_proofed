import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartDescent
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPieces
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorTransfer
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartComparison
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartSpans
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartScaling
universe u

section

open AddMonoidAlgebra

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_common_scaling (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C)
    (hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C) (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (sN : B) (hsN0 : sN ≠ 0)
    (hsN : ∀ i i', (∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.centerGenerator i), sN • y ∈ Submodule.span
        (Algebra.adjoin B ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₁ hb₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₂ hb₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₂ hb₂ '' Set.range (C.centerGenerator i'))) ∧
      (∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.centerGenerator i'), sN • y ∈ Submodule.span
        (Algebra.adjoin B ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₁ hb₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₂ hb₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₁ hb₁ '' Set.range (C.centerGenerator i))))
    (sJ : B) (hsJ0 : sJ ≠ 0)
    (hsJ : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.jetGenerator i l),
      sJ • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.jetGenerator i' l')))
    (O O' : Subalgebra k (FractionRing A)) (l l' : Fin r → FractionRing A)
    (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cn cn' : FractionRing A) (nn nn' : Fin r → ℤ)
    (hAO : ∀ a : A, algebraMap A (FractionRing A) a ∈ O) (hAO' : ∀ a : A, algebraMap A (FractionRing A) a ∈ O')
    (hφl : ∀ D, φ₁ (l D) ≠ 0) (hφl' : ∀ D, φ₂ (l' D) ≠ 0)
    (hGnh : ∀ g ∈ Gn, ∃ (n : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ g = single n c)
    (hGnh' : ∀ g ∈ Gn', ∃ (n : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ g = single n c)
    (hcn0 : cn ≠ 0) (hcn0' : cn' ≠ 0) (hπ : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn)
    (hπ' : (single nn' cn' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn')
    (hGn2 : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))))
    (hGn2' : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))))
    (τ τ' : Fin r → FractionRing A) (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) τ)
    (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') τ')
    (G₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a₁ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG₁0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁ ≠ 0)
    (ha₁ : ∀ i, a₁ i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hy₁ : ∀ i, ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁)⁻¹)
    (hs₁ : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₁ i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁)⁻¹) = 1)
    (G₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a₂ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG₂0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂ ≠ 0)
    (ha₂ : ∀ i, a₂ i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (hy₂ : ∀ i, ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l', _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹)
    (hs₂ : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₂ i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹) = 1)
    (Bs : Set (FractionRing B)) (hBs : ∀ b : B, algebraMap B (FractionRing B) b ∈ Bs)
    (O2s O1s : Subalgebra k (FractionRing B))
    (hO2s : O2s ≤ Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ Bs))
    (hO1s : O1s ≤ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ Bs))
    (e₂ e₁ : FractionRing B) (he₂0 : e₂ ≠ 0) (he₁0 : e₁ ≠ 0) (he₂I : IsIntegral O2s e₂) (he₁I : IsIntegral O1s e₁)
    (hφO₂ : ∀ x ∈ O, IsIntegral (Algebra.adjoin k ((O2s : Set (FractionRing B)) ∪ {e₂⁻¹})) (φ₁ x))
    (hφO₁ : ∀ x ∈ O', IsIntegral (Algebra.adjoin k ((O1s : Set (FractionRing B)) ∪ {e₁⁻¹})) (φ₂ x))
    (hr₂ : ∀ D, IsIntegral (Algebra.adjoin k ((O2s : Set (FractionRing B)) ∪ {e₂⁻¹})) (φ₁ (l D) / φ₂ (l' D)) ∧
      IsIntegral (Algebra.adjoin k ((O2s : Set (FractionRing B)) ∪ {e₂⁻¹})) (φ₂ (l' D) / φ₁ (l D)))
    (hr₁ : ∀ D, IsIntegral (Algebra.adjoin k ((O1s : Set (FractionRing B)) ∪ {e₁⁻¹})) (φ₂ (l' D) / φ₁ (l D)) ∧
      IsIntegral (Algebra.adjoin k ((O1s : Set (FractionRing B)) ∪ {e₁⁻¹})) (φ₁ (l D) / φ₂ (l' D)))
    (hbc₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ Bs))
      (fun D => φ₂ (l' D)))
    (hbc₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ Bs))
      (fun D => φ₁ (l D)))
    (hR2c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')))
    (hR1c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)))
    (h h' : FractionRing A) (hh0 : h ≠ 0) (hh0' : h' ≠ 0)
    (hhN : (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (hhN' : (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')
    (g : FractionRing A)
    (hgs : (single 0 g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h)
      (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h)))) :
    ∃ M₁ M₂ M₃ : ℕ,
      (single 0 (e₂ * algebraMap B _ sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') ∧
      (single 0 (e₁ * algebraMap B _ sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) ∧
      (single 0 ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')) (e₂ * algebraMap B _ sN) 0 ∧
      (single 0 ((φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)) (e₁ * algebraMap B _ sN) 0 ∧
      (e₂ * algebraMap B _ sN) ^ M₁ * (((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) ^ M₂ *
        ((φ₁ h * φ₂ h' * algebraMap B _ sJ) ^ M₃ * φ₁ g)) ∈
      Submodule.span (Algebra.adjoin k Bs) (φ₂ '' {z | (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')
          (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h'))
            (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h')))}) := by
  classical
  have hOK2 := hOK
  obtain ⟨-, hunit, hnn, -, -, -, -, hov, -⟩ := hOK2
  have hB₁ : ∀ a : A, (single 0 (algebraMap A (FractionRing A) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO a, rfl⟩))))
  have hB₂ : ∀ a : A, (single 0 (algebraMap A (FractionRing A) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O' l' (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO' a, rfl⟩))))
  obtain ⟨heY2₂, hŶc₂, hO2Ŷ₂, h₁₂, h₂₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_localized_chart φ₁ φ₂ O O' l l' O2s
    (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ Bs)) hO2s
    (fun o ho => Algebra.subset_adjoin (Or.inl ⟨o, ho, rfl⟩)) e₂ he₂0 he₂I hφO₂
    (fun D => (hr₂ D).1) (fun D => (hr₂ D).2) hφl hφl'
  obtain ⟨heY2₁, hŶc₁, hO1Ŷ₁, h₂₁, h₁₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_localized_chart φ₂ φ₁ O' O l' l O1s
    (Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ Bs)) hO1s
    (fun o ho => Algebra.subset_adjoin (Or.inl ⟨o, ho, rfl⟩)) e₁ he₁0 he₁I hφO₁
    (fun D => (hr₁ D).1) (fun D => (hr₁ D).2) hφl' hφl
  have hBŶ₂ : ∀ b : B, (single 0 (algebraMap B (FractionRing B) b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ Bs)) (fun D => φ₂ (l' D))) e₂ 0 :=
    fun b => hO2Ŷ₂ _ (Algebra.subset_adjoin (Or.inr (hBs b)))
  have hBŶ₁ : ∀ b : B, (single 0 (algebraMap B (FractionRing B) b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ Bs)) (fun D => φ₁ (l D))) e₁ 0 :=
    fun b => hO1Ŷ₁ _ (Algebra.subset_adjoin (Or.inr (hBs b)))
  have hNnT₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondGenerators_transfer C (fun i l => (hnn i l).1) hov (fun i => (hunit i).ne_zero) b₁ b₂ hb₁ hb₂ φ₁ φ₂
    hφ₁ hφ₂ sN (fun i i' => (hsN i i').1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') hB₁ hB₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O' l')
    G₁ a₁ hG₁0 ha₁ hy₁ hs₁ G₂ a₂ hG₂0 ha₂ hy₂ hs₂ _ hŶc₂ hBŶ₂ h₁₂ h₂₂
  have hNnT₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondGenerators_transfer C (fun i l => (hnn i l).1) hov (fun i => (hunit i).ne_zero) b₂ b₁ hb₂ hb₁ φ₂ φ₁
    hφ₂ hφ₁ sN (fun i i' y hy => by rw [Set.union_comm]; exact (hsN i' i).2 y hy) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    hB₂ hB₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O l) G₂ a₂ hG₂0 ha₂ hy₂ hs₂ G₁ a₁ hG₁0 ha₁ hy₁ hs₁ _ hŶc₁ hBŶ₁ h₂₁ h₁₁
  have hGnT₂ : ∀ g ∈ Gn, (single 0 (algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ^ 2 * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ g ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ Bs))
        (fun D => φ₂ (l' D))) e₂ 0) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' Gn') := by
    intro g hg
    have hg2 : g ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))) := by
      rw [← hGn2]; exact Submodule.subset_span hg
    have hsq := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_map_mem_span_image_of_forall (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) _ h₁₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))
      _ hNnT₂ g hg2
    refine (Submodule.span_le.2 ?_) hsq
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hxy : x * y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' := by
      rw [hGn2']; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_of_forall_map_mem_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') _ h₂₂ Gn' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' Gn')
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) _ hxy
    show _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ y ∈ _
    rw [← RingHom.map_mul]; exact this
  have hGnT₁ : ∀ g ∈ Gn', (single 0 (algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ^ 2 * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ g ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ Bs))
        (fun D => φ₁ (l D))) e₁ 0) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ '' Gn) := by
    intro g hg
    have hg2 : g ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))) := by
      rw [← hGn2']; exact Submodule.subset_span hg
    have hsq := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_map_mem_span_image_of_forall (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') _ h₂₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))
      _ hNnT₁ g hg2
    refine (Submodule.span_le.2 ?_) hsq
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hxy : x * y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn := by
      rw [hGn2]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_of_forall_map_mem_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) _ h₁₁ Gn (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ '' Gn)
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) _ hxy
    show _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ y ∈ _
    rw [← RingHom.map_mul]; exact this
  have hGnHom' : ∀ g ∈ Gn', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g := fun g hg => by
    obtain ⟨n, c, -, rfl⟩ := hGnh' g hg
    exact ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single n c⟩
  have hNgr' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O' l') Gn' hGnHom' cn' nn'
  have hΛN' : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') :=
    fun x hx => by
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, ← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom]
      exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hΛN : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) :=
    fun x hx => by
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, ← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom]
      exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hBR2 : ∀ b : B, (single 0 (algebraMap B (FractionRing B) b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') := fun b =>
    Algebra.subset_adjoin (Or.inr ⟨_, hBs b, rfl⟩)
  have hBR1 : ∀ b : B, (single 0 (algebraMap B (FractionRing B) b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := fun b =>
    Algebra.subset_adjoin (Or.inr ⟨_, hBs b, rfl⟩)
  have hY2R2 : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ Bs)) (fun D => φ₂ (l' D)),
      z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') := by
    rw [← hbc₂]
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup _ _ _ _)))
  have hY1R1 : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ Bs)) (fun D => φ₁ (l D)),
      z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := by
    rw [← hbc₁]
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup _ _ _ _)))
  have hsN'0 : algebraMap B (FractionRing B) sN ≠ 0 :=
    fun h0 => hsN0 (IsFractionRing.injective B (FractionRing B) (h0.trans (map_zero _).symm))
  have hx₂0 : e₂ * algebraMap B (FractionRing B) sN ≠ 0 := mul_ne_zero he₂0 hsN'0
  have hx₂R : (single 0 (e₂ * algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
    exact Subalgebra.mul_mem _ (hY2R2 _ heY2₂) (hBR2 sN)
  have hsinv : ∀ (R₀ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)) (e : FractionRing B),
      e ≠ 0 → (single 0 e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈ R₀ →
      (single 0 (algebraMap B (FractionRing B) sN)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ^ 2 ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R₀ (e * algebraMap B (FractionRing B) sN) 0 := by
    intro R₀ e he0 heR
    refine Subalgebra.pow_mem _ ?_ 2
    have ee : (single 0 (algebraMap B (FractionRing B) sN)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) =
        single 0 e * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (e * algebraMap B (FractionRing B) sN) 0 := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]; congr 1; field_simp
    rw [ee]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl heR)) (Algebra.subset_adjoin (Or.inr rfl))
  have hŶin : ∀ (R₀ Y0 : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)) (e : FractionRing B),
      e ≠ 0 → (single 0 (algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈ R₀ → (∀ z ∈ Y0, z ∈ R₀) →
      ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted Y0 e 0, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R₀ (e * algebraMap B (FractionRing B) sN) 0 := by
    intro R₀ Y0 e he0 hsR hY0 z hz
    refine (Algebra.adjoin_le ?_ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted Y0 e 0 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R₀ (e * algebraMap B (FractionRing B) sN) 0) hz
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin (Or.inl (hY0 x hx))
    · rw [Set.mem_singleton_iff.1 hx]
      have ee : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse e (0 : Fin r → ℤ) = (single 0 (algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) *
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (e * algebraMap B (FractionRing B) sN) 0 := by
        simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]; congr 1; field_simp
      rw [ee]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hsR)) (Algebra.subset_adjoin (Or.inr rfl))
  have hcc : ((single 0 (algebraMap B (FractionRing B) sN)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ^ 2) *
      (single 0 (algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ^ 2 = 1 := by
    rw [← mul_pow, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero, inv_mul_cancel₀ hsN'0, ← AddMonoidAlgebra.one_def, one_pow]
  have ht₂ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ₂ (l' D))⁻¹ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (φ₂ (l' D)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') := fun D =>
    ⟨hY2R2 _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))),
     hY2R2 _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart _ _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))⟩
  have ht₁ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ₁ (l D))⁻¹ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (φ₁ (l D)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := fun D =>
    ⟨hY1R1 _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))),
     hY1R1 _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart _ _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))⟩
  obtain ⟨hε, hε', hε0, hΛN3⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_comparison φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn Gn' cn cn' nn nn' hcn0 hcn0' hπ hπ'
    l l' hφl hφl' _ _ hR2c hΛN' hΛN ht₂ ht₁ _ (e₁ * algebraMap B (FractionRing B) sN) hx₂0 hx₂R _ _
    (hŶin _ _ e₂ he₂0 (hBR2 sN) hY2R2) (hŶin _ _ e₁ he₁0 (hBR1 sN) hY1R1) h₁₂ _ _ hcc
    (hsinv _ e₂ he₂0 (hY2R2 _ heY2₂)) (hsinv _ e₁ he₁0 (hY1R1 _ heY2₁)) hGnT₂ hGnT₁
  obtain ⟨M₁, M₂, M₃, hdesc⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_span_comparison 𝔈 IS C hOK hH b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ _ _
    (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup _ _ _ _ (hB₁ a)) (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup _ _ _ _ (hB₂ a)) hNgr' _ _ hL hL' h h'
    hh0 hh0' hhN hhN' sJ hsJ0 hsJ Bs hR2c hBR2 hΛN' _ _ hx₂0 hx₂R hε0 hε hΛN3 g hgs
  have hx₁R : (single 0 (e₁ * algebraMap B (FractionRing B) sN) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
    exact Subalgebra.mul_mem _ (hY1R1 _ heY2₁) (hBR1 sN)
  exact ⟨M₁, M₂, M₃, hx₂R, hx₁R, hε, hε', hdesc⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_localized_agreement (φ₁ φ₂ : FractionRing A →+* FractionRing B) (b₂ : A →+* B)
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (C3 C3' : Subalgebra A (FractionRing A)) (L' : List (FractionRing A)) (P : Ideal B)
    (Q : Ideal (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))))
    [hQ : Q.IsPrime] (hQP : Q.comap (algebraMap B _) ≤ P)
    (h h' : FractionRing A) (hh3 : h ∈ C3) (hh3' : h' ∈ C3')
    (hhT : φ₁ h * φ₂ h' ∈ Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))
    (hhQ : (⟨_, hhT⟩ : Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪
      φ₂ '' (C3' : Set (FractionRing A)))) ∉ Q)
    (sN sJ : B) (hsNP : sN ∉ P) (hsJP : sJ ∉ P)
    (O O' : Subalgebra k (FractionRing A)) (hOC : ∀ o ∈ O, o ∈ C3) (hOC' : ∀ o ∈ O', o ∈ C3')
    (hkB : ∀ c : k, ∃ b : B, algebraMap k (FractionRing B) c = algebraMap B _ b)
    (l l' : Fin r → FractionRing A) (hl : ∀ D, φ₁ (l D) ≠ 0) (hl' : ∀ D, φ₂ (l' D) ≠ 0)
    (cn cn' : FractionRing A) (hcn : φ₁ cn ≠ 0) (hcn' : φ₂ cn' ≠ 0) (nn nn' : Fin r → ℤ)
    (e₂ e₁ : FractionRing B) (he₂0 : e₂ ≠ 0) (he₁0 : e₁ ≠ 0)
    (he₂T : e₂ ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ φ₂ '' (O' : Set (FractionRing A)) ∪
      Set.range (algebraMap B (FractionRing B))))
    (he₂iT : e₂⁻¹ ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪ φ₂ '' (O' : Set (FractionRing A)) ∪
      Set.range (algebraMap B (FractionRing B))))
    (he₁T : e₁ ∈ Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ φ₁ '' (O : Set (FractionRing A)) ∪
      Set.range (algebraMap B (FractionRing B))))
    (he₁iT : e₁⁻¹ ∈ Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing A)) ∪ φ₁ '' (O : Set (FractionRing A)) ∪
      Set.range (algebraMap B (FractionRing B))))
    (hrat : ∀ D, φ₁ (l D) / φ₂ (l' D) ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪
        φ₂ '' (O' : Set (FractionRing A)) ∪ Set.range (algebraMap B (FractionRing B))) ∧
      φ₂ (l' D) / φ₁ (l D) ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing A)) ∪
        φ₂ '' (O' : Set (FractionRing A)) ∪ Set.range (algebraMap B (FractionRing B))))
    (Bs : Set (FractionRing B))
    (hBsT : ∀ z ∈ Bs, z ∈ Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))
    (hε2 : ∃ M : ℕ, (e₂ * algebraMap B _ sN) ^ M * ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) ∈
      Algebra.adjoin k (φ₂ '' (C3' : Set (FractionRing A)) ∪ Bs))
    (hε1 : ∃ M : ℕ, (e₁ * algebraMap B _ sN) ^ M * ((φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D)) ∈
      Algebra.adjoin k (φ₁ '' (C3 : Set (FractionRing A)) ∪ Bs))
    (N' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (Sq : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hsp' : ∀ z, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span N' Sq →
      z ∈ (Submodule.span (Algebra.adjoin A ((C3' : Set (FractionRing A)) ∪ {h'⁻¹})) {g | g ∈ L'} :
        Set (FractionRing A)))
    (g : FractionRing A) (M₁ M₂ M₃ : ℕ)
    (hdesc : (e₂ * algebraMap B _ sN) ^ M₁ * (((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) ^ M₂ *
        ((φ₁ h * φ₂ h' * algebraMap B _ sJ) ^ M₃ * φ₁ g)) ∈
      Submodule.span (Algebra.adjoin k Bs) (φ₂ '' {z | (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span N' Sq})) :
    ∃ m : Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))), m ∉ Q ∧
      m • φ₁ g ∈ Submodule.span (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪
        φ₂ '' (C3' : Set (FractionRing A)))) (φ₂ '' {g | g ∈ L'}) := by
  classical
  have hsN' : algebraMap B (FractionRing B) sN ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := Subalgebra.algebraMap_mem _ sN
  have hsJ' : algebraMap B (FractionRing B) sJ ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := Subalgebra.algebraMap_mem _ sJ
  have hvT : φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hhT hsN') hsJ'
  have hsQ : ∀ b : B, b ∉ P → algebraMap B (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) b ∉ Q := fun b hb hm => hb (hQP hm)
  have hvQ : (⟨_, hvT⟩ : (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))) ∉ Q := by
    have e : (⟨_, hvT⟩ : (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))) = (⟨_, hhT⟩ : (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))) * algebraMap B (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) sN * algebraMap B (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) sJ := rfl
    rw [e]
    intro hm
    rcases hQ.mem_or_mem hm with hm | hm
    · rcases hQ.mem_or_mem hm with hm | hm
      · exact hhQ hm
      · exact hsQ sN hsNP hm
    · exact hsQ sJ hsJP hm
  have hv0 : φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ ≠ 0 := by
    intro h0; apply hvQ
    have : (⟨_, hvT⟩ : (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))) = 0 := Subtype.ext h0
    rw [this]; exact Q.zero_mem
  have hsN0 : algebraMap B (FractionRing B) sN ≠ 0 := by
    intro h0; apply hsQ sN hsNP
    have : algebraMap B (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) sN = 0 := Subtype.ext h0
    rw [this]; exact Q.zero_mem
  have hloc : ∀ z ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))), z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) :=
    fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ hz
  have hinv_of : ∀ a b : FractionRing B, b ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) → a * b = φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ → a⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    intro a b hb hab
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact hv0 hab.symm
    have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact hv0 hab.symm
    have e : a⁻¹ = b * (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ)⁻¹ := by
      rw [← hab]; field_simp
    rw [e]
    exact Subalgebra.mul_mem _ (hloc _ hb) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
  have hφ1T : ∀ c ∈ C3, φ₁ c ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := fun c hc => Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)
  have hφ2T : ∀ c ∈ C3', φ₂ c ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := fun c hc => Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)
  have hkT : ∀ c : k, algebraMap k (FractionRing B) c ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := fun c => by
    obtain ⟨b, hb⟩ := hkB c; rw [hb]; exact Subalgebra.algebraMap_mem _ b
  have hsub : ∀ S : Set (FractionRing B), (∀ z ∈ S, z ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A))))) → ∀ z ∈ Algebra.adjoin k S, z ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := by
    intro S hS z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap c => exact hkT c
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  have hT12 := hsub (φ₁ '' (O : Set (FractionRing A)) ∪ φ₂ '' (O' : Set (FractionRing A)) ∪
      Set.range (algebraMap B (FractionRing B))) (by
    rintro z ((⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩) | ⟨b, rfl⟩)
    · exact hφ1T o (hOC o ho)
    · exact hφ2T o (hOC' o ho)
    · exact Subalgebra.algebraMap_mem _ b)
  have hT21 := hsub (φ₂ '' (O' : Set (FractionRing A)) ∪ φ₁ '' (O : Set (FractionRing A)) ∪
      Set.range (algebraMap B (FractionRing B))) (by
    rintro z ((⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩) | ⟨b, rfl⟩)
    · exact hφ2T o (hOC' o ho)
    · exact hφ1T o (hOC o ho)
    · exact Subalgebra.algebraMap_mem _ b)
  have hC2 := hsub (φ₂ '' (C3' : Set (FractionRing A)) ∪ Bs) (by
    rintro z (⟨c, hc, rfl⟩ | hz)
    · exact hφ2T c hc
    · exact hBsT z hz)
  have hC1 := hsub (φ₁ '' (C3 : Set (FractionRing A)) ∪ Bs) (by
    rintro z (⟨c, hc, rfl⟩ | hz)
    · exact hφ1T c hc
    · exact hBsT z hz)
  have hsNi : (algebraMap B (FractionRing B) sN)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) :=
    hinv_of _ (φ₁ h * φ₂ h' * algebraMap B _ sJ) (Subalgebra.mul_mem _ hhT hsJ') (by ring)
  have hx₂i : (e₂ * algebraMap B _ sN)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    rw [mul_inv]; exact Subalgebra.mul_mem _ (hloc _ (hT12 _ he₂iT)) hsNi
  have hx₁i : (e₁ * algebraMap B _ sN)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    rw [mul_inv]; exact Subalgebra.mul_mem _ (hloc _ (hT21 _ he₁iT)) hsNi
  have hεT : (φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    obtain ⟨M, hM⟩ := hε2
    have e : (φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D) =
        ((e₂ * algebraMap B _ sN)⁻¹) ^ M * ((e₂ * algebraMap B _ sN) ^ M *
          ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D))) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (mul_ne_zero he₂0 hsN0), one_pow, one_mul]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx₂i _) (hloc _ (hC2 _ hM))
  have hε'T : (φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    obtain ⟨M, hM⟩ := hε1
    have e : (φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D) =
        ((e₁ * algebraMap B _ sN)⁻¹) ^ M * ((e₁ * algebraMap B _ sN) ^ M *
          ((φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D))) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (mul_ne_zero he₁0 hsN0), one_pow, one_mul]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx₁i _) (hloc _ (hC1 _ hM))
  have hcn0 : φ₁ cn / φ₂ cn' ≠ 0 := div_ne_zero hcn hcn'
  have hεinv : ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D))⁻¹ =
      ((φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D)) *
        ∏ D, (φ₁ (l D) / φ₂ (l' D)) ^ (nn D - nn' D) := by
    have hP : ∀ D, φ₂ (l' D) ^ (nn D - nn' D) * (φ₁ (l D) ^ (nn' D - nn D) *
        (φ₁ (l D) / φ₂ (l' D)) ^ (nn D - nn' D)) = 1 := by
      intro D
      rw [show nn' D - nn D = -(nn D - nn' D) by ring, div_zpow, zpow_neg]
      field_simp [zpow_ne_zero _ (hl D), zpow_ne_zero _ (hl' D)]
    have hq : (φ₁ cn / φ₂ cn') ^ 2 * (φ₂ cn' / φ₁ cn) ^ 2 = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm (φ₂ cn'), div_self (mul_ne_zero hcn hcn'), one_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    calc (φ₁ cn / φ₂ cn') ^ 2 * (∏ D, φ₂ (l' D) ^ (nn D - nn' D)) *
          ((φ₂ cn' / φ₁ cn) ^ 2 * (∏ D, φ₁ (l D) ^ (nn' D - nn D)) * ∏ D, (φ₁ (l D) / φ₂ (l' D)) ^ (nn D - nn' D))
        = ((φ₁ cn / φ₂ cn') ^ 2 * (φ₂ cn' / φ₁ cn) ^ 2) * ∏ D, (φ₂ (l' D) ^ (nn D - nn' D) *
            (φ₁ (l D) ^ (nn' D - nn D) * (φ₁ (l D) / φ₂ (l' D)) ^ (nn D - nn' D))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      _ = 1 := by rw [hq, Finset.prod_eq_one (fun D _ => hP D), one_mul]
  have hεiT : ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D))⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    rw [hεinv]
    refine Subalgebra.mul_mem _ hε'T (Subalgebra.prod_mem _ fun D _ => ?_)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.zpow_mem_of_mem_of_inv_mem _ (hloc _ (hT12 _ (hrat D).1)) ?_ _
    rw [inv_div]; exact hloc _ (hT12 _ (hrat D).2)
  have hx₃T : φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sJ ∈ (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) := Subalgebra.mul_mem _ hhT hsJ'
  have hx₃i : (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sJ)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) :=
    hinv_of _ (algebraMap B _ sN) hsN' (by ring)
  have hx₂T : e₂ * algebraMap B (FractionRing B) sN ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) :=
    Subalgebra.mul_mem _ (hloc _ (hT12 _ he₂T)) (hloc _ hsN')
  set u := (e₂ * algebraMap B (FractionRing B) sN) ^ M₁ *
    (((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) ^ M₂ *
      (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sJ) ^ M₃) with hu
  have hu0 : u ≠ 0 := by
    have h3 : φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sJ ≠ 0 := by
      intro h0'; apply hv0
      rw [show φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ =
        (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sJ) * algebraMap B (FractionRing B) sN by ring, h0', zero_mul]
    rw [hu]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero he₂0 hsN0)) (mul_ne_zero (pow_ne_zero _
      (mul_ne_zero (pow_ne_zero _ hcn0) (Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hl' D))))
      (pow_ne_zero _ h3))
  have huT : u ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx₂T _)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hεT _) (Subalgebra.pow_mem _ (hloc _ hx₃T) _))
  have huiT : u⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ) := by
    rw [hu, mul_inv, mul_inv, ← inv_pow, ← inv_pow, ← inv_pow]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx₂i _)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hεiT _) (Subalgebra.pow_mem _ hx₃i _))
  have hw : u * φ₁ g ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ)) (φ₂ '' {g | g ∈ L'}) := by
    have e : u * φ₁ g = (e₂ * algebraMap B (FractionRing B) sN) ^ M₁ *
        (((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) ^ M₂ *
          ((φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sJ) ^ M₃ * φ₁ g)) := by
      rw [hu]; ring
    rw [e]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_subset_span_of_mem (fun x hx => hloc _ (hsub Bs hBsT x hx)) ?_ hdesc
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hsp' z hz
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image (A := A) (B := B) _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (Algebra.adjoin B ((φ₁ '' (C3 : Set (FractionRing A))) ∪ φ₂ '' (C3' : Set (FractionRing A)))) (φ₁ h * φ₂ h' * algebraMap B (FractionRing B) sN * algebraMap B (FractionRing B) sJ)) φ₂ ?_ _ z hz'
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin (A := A) _ _ φ₂ ?_ ?_
    · rintro x (hx | hx)
      · exact hloc _ (hφ2T x hx)
      · rw [Set.mem_singleton_iff.1 hx, map_inv₀]
        exact hinv_of _ (φ₁ h * algebraMap B _ sN * algebraMap B _ sJ)
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hφ1T h hh3) hsN') hsJ') (by ring)
    · intro a
      rw [hφ₂]; exact hloc _ (Subalgebra.algebraMap_mem _ _)
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_span_of_unit_mul _ Q hvT hvQ hv0 u hu0 huT huiT (φ₁ g) _ hw

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartScaling
