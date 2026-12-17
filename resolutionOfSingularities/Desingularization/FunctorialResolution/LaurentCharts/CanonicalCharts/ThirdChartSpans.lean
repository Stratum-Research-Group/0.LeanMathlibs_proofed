import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SpanDescent
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartComparison
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdGeneratorComponents
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.DegreeZeroLocalization
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CommonDenominators
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LinkedTransitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartSpans
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverseConstant_eq_piInverted {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)]
    {r : ℕ} (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (h : FractionRing A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S h 0 := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [neg_zero]

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_span_comparison (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C)
    (hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C) (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (N N' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hBN : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N)
    (hBN' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N')
    (hN'gr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N') (τ τ' : Fin r → FractionRing A) (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C N τ) (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C N' τ')
    (h h' : FractionRing A) (hh0 : h ≠ 0) (hh0' : h' ≠ 0)
    (hhN : (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N) (hhN' : (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N')
    (sJ : B) (hsJ0 : sJ ≠ 0)
    (hcanJ : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.jetGenerator i l),
      sJ • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.jetGenerator i' l')))
    (Bs : Set (FractionRing B)) (hR2c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N'))
    (hBR2 : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N')
    (hΛN' : ∀ x ∈ N', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N')
    (x₂ ε₀ : FractionRing B) (hx₂0 : x₂ ≠ 0) (hx₂R : (single 0 x₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N')
    (hε0 : ε₀ ≠ 0) (hε : (single 0 ε₀ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0)
    (hΛN : ∀ x ∈ N, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0)
    (g : FractionRing A)
    (hg : (single 0 g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N h)
      (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N h)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N h)))) :
    ∃ M₁ M₂ M₃ : ℕ, x₂ ^ M₁ * (ε₀ ^ M₂ * ((φ₁ h * φ₂ h' * algebraMap B _ sJ) ^ M₃ * φ₁ g)) ∈
      Submodule.span (Algebra.adjoin k Bs) (φ₂ '' {z | (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span N' (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h')))}) := by
  classical
  have hOK2 := hOK
  obtain ⟨-, -, -, hJ, -, -, -, -, hovJ⟩ := hOK2
  have hφh0 : φ₁ h ≠ 0 := (map_ne_zero φ₁).2 hh0
  have hφh0' : φ₂ h' ≠ 0 := (map_ne_zero φ₂).2 hh0'
  have hsJ'0 : algebraMap B (FractionRing B) sJ ≠ 0 :=
    fun h0 => hsJ0 (IsFractionRing.injective B (FractionRing B) (h0.trans (map_zero _).symm))
  have hx₃0 : φ₁ h * φ₂ h' * algebraMap B _ sJ ≠ 0 := mul_ne_zero (mul_ne_zero hφh0 hφh0') hsJ'0
  have hZ2c := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn hR2c hx₂0 hx₂R
  have hZ3c := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn hZ2c hε0 hε
  have hRZ3 : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N', z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0 := fun z hz =>
    Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hz)))
  have hx₃Z3 : (single 0 (φ₁ h * φ₂ h' * algebraMap B _ sJ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0 := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (hRZ3 _ (hBR2 sJ))
    · have := hΛN _ hhN; rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single] at this
    · have := hΛN' _ hhN'; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single] at this; exact hRZ3 _ this
  have hŶc := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn hZ3c hx₃0 hx₃Z3
  have hZ3Ŷ : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0,
      z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0) (φ₁ h * φ₂ h' * algebraMap B _ sJ) 0 :=
    fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hinvŶ : ∀ a b : FractionRing B, (single 0 b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0 →
      a * b = φ₁ h * φ₂ h' * algebraMap B _ sJ → a ≠ 0 →
      (single 0 a⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0) (φ₁ h * φ₂ h' * algebraMap B _ sJ) 0 := by
    intro a b hb hab ha0
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hab; exact hx₃0 hab.symm
    have e : (single 0 a⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) =
        single 0 b * single 0 (φ₁ h * φ₂ h' * algebraMap B _ sJ)⁻¹ := by
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero, ← hab]; congr 1; field_simp
    rw [e]
    exact Subalgebra.mul_mem _ (hZ3Ŷ _ hb) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_inv_mem_awayFromMonomial _ _)
  have hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0) (φ₁ h * φ₂ h' * algebraMap B _ sJ) 0 :=
    fun b => hZ3Ŷ _ (hRZ3 _ (hBR2 b))
  have hφh : (single 0 (φ₁ h) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0 := by
    have := hΛN _ hhN; rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single] at this
  have hφh' : (single 0 (φ₂ h') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0 := by
    have := hΛN' _ hhN'; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single] at this; exact hRZ3 _ this
  have h₁ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N h, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0) (φ₁ h * φ₂ h' * algebraMap B _ sJ) 0 := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin (A := k) _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁) ?_ ?_
    · rintro z (hz | hz)
      · exact hZ3Ŷ _ (hΛN z hz)
      · rw [Set.mem_singleton_iff.1 hz, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single, map_inv₀]
        refine hinvŶ _ (φ₂ h' * algebraMap B _ sJ) ?_ (by ring) hφh0
        rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
        exact Subalgebra.mul_mem _ hφh' (hRZ3 _ (hBR2 sJ))
    · intro c
      exact hZ3Ŷ _ (hΛN _ (N.algebraMap_mem c))
  have h₂ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0) (φ₁ h * φ₂ h' * algebraMap B _ sJ) 0 := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin (A := k) _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂) ?_ ?_
    · rintro z (hz | hz)
      · exact hZ3Ŷ _ (hRZ3 _ (hΛN' z hz))
      · rw [Set.mem_singleton_iff.1 hz, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single, map_inv₀]
        refine hinvŶ _ (φ₁ h * algebraMap B _ sJ) ?_ (by ring) hφh0'
        rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
        exact Subalgebra.mul_mem _ hφh (hRZ3 _ (hBR2 sJ))
    · intro c
      exact hZ3Ŷ _ (hRZ3 _ (hΛN' _ (N'.algebraMap_mem c)))
  have hsJŶ : (single 0 (algebraMap B _ sJ)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs N') x₂ 0) ε₀ 0) (φ₁ h * φ₂ h' * algebraMap B _ sJ) 0 := by
    refine hinvŶ _ (φ₁ h * φ₂ h') ?_ (by ring) hsJ'0
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
    exact Subalgebra.mul_mem _ hφh hφh'
  have hJT := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_linked_sq 𝔈 IS C hOK b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ N N' h h' hBN hBN'
    τ τ' hL hL' sJ hsJ0 hcanJ _ hBŶ h₁ h₂ hsJŶ
  have hsq := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_of_forall_map_mem_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N h) _ h₁ _ _ hJT _ hg
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single] at hsq
  obtain ⟨M₃, h3⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_awayFromMonomial hx₃0 hx₃Z3 hsq
  obtain ⟨M₂, h2⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_awayFromMonomial hε0 hε h3
  obtain ⟨M₁, h1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_awayFromMonomial hx₂0 hx₂R h2
  have e : (single 0 x₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ^ M₁ * ((single 0 ε₀) ^ M₂ *
      ((single 0 (φ₁ h * φ₂ h' * algebraMap B _ sJ)) ^ M₃ * single 0 (φ₁ g))) =
      single 0 (x₂ ^ M₁ * (ε₀ ^ M₂ * ((φ₁ h * φ₂ h' * algebraMap B _ sJ) ^ M₃ * φ₁ g))) := by
    simp only [single_pow, smul_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
  rw [e] at h1
  refine ⟨M₁, M₂, M₃, ?_⟩
  obtain ⟨i₀, l₀, g₀, -, -, hYP, -⟩ := hL'
  have hX : ∀ x ∈ C.secondChartAlgebra i₀ l₀, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
    intro x hx
    have hxY : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (N' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hYP]
      show IsIntegral (Algebra.adjoin A (((Algebra.adjoin A ((C.secondChartAlgebra i₀ l₀ : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g₀⁻¹}) :
        Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ' D))) ∪
        Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ' D)⁻¹)))) x
      have hm : x ∈ Algebra.adjoin A (((Algebra.adjoin A ((C.secondChartAlgebra i₀ l₀ : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g₀⁻¹}) :
          Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ' D))) ∪
          Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ' D)⁻¹))) :=
        Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin (Or.inl hx))))
      exact ⟨Polynomial.X - Polynomial.C ⟨x, hm⟩, Polynomial.monic_X_sub_C _, by simp⟩
    obtain ⟨z, hz, hzx⟩ := hxY
    exact ⟨z, Algebra.subset_adjoin (Or.inl hz), hzx⟩
  have hlocgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h') := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverseConstant_eq_piInverted]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.isGradedSub_localization hN'gr hh0' hhN'
  have hJgr := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_thirdGeneratorSet C hH (fun i l l' => (hJ i l l').1) hovJ (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h') hlocgr
    (fun a => Algebra.subset_adjoin (Or.inl (hBN' a))) i₀ l₀ hX
  have himg : (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) =
      ⇑(_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂) := funext fun f => _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ₂ f
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_adjoin_of_mem_span_baseChange φ₂ Bs N' hN'gr (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant N' h')) hJgr _ (by rw [himg]; exact h1)

section

variable {k K KB : Type u} [Field k] [Field K] [Field KB] [Algebra k K] [Algebra k KB] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_adjoin_of_piInverted (φ : K →+* KB) (Bs : Set KB) (N : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N) (C : Set K)
    (hC : (fun x => single 0 x) '' C = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) {x ε : KB} (hx0 : x ≠ 0)
    (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ Bs N) (hε : (single 0 ε : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ Bs N) x 0) :
    ∃ M : ℕ, x ^ M * ε ∈ Algebra.adjoin k (φ '' C ∪ Bs) := by
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial hx0 hx _ hε
  refine ⟨M, ?_⟩
  have e : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ^ M * single 0 ε = single 0 (x ^ M * ε) := by
    rw [single_pow, smul_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero]
  rw [e] at hM
  have hz : (single 0 (x ^ M * ε) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ Bs N) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)) :=
    ⟨hM, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants (k := k) _⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.degreeZeroPart_baseChange hN hC.symm] at hz
  obtain ⟨y, hy, hyx⟩ := hz
  have : y = x ^ M * ε := by
    have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r => f.coeff 0) hyx
    simpa using this
  rw [← this]; exact hy

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : Y ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y G c n := by
  intro y hy
  show y ∈ (integralClosure (Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨y, Algebra.subset_adjoin (Or.inl hy)⟩ :
    Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_subset_span_of_mem {B L : Type u} [CommRing B] [CommRing L] [Algebra k L] [Algebra B L]
    {R : Subalgebra k L} {R' : Subalgebra B L} (h : ∀ x ∈ R, x ∈ R') {S S' : Set L}
    (hS : S ⊆ Submodule.span R' S') : (Submodule.span R S : Set L) ⊆ Submodule.span R' S' := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : (c • a : L) = (⟨c, h c c.2⟩ : R') • a := rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartSpans
