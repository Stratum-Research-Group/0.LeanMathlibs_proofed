import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorTransfer
universe u

section

open AddMonoidAlgebra

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap (b : A →+* B) (hb : Function.Injective b) (a : A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) = algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (b a) := by
  rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap_mvPolynomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C, IsScalarTower.algebraMap_apply B (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r), MvPolynomial.algebraMap_eq]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_denominator_of_secondGenerators {p : Ideal B} [hp : p.IsPrime] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (ψ₁ ψ₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
    (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C p ψ₁ ψ₂) :
    ∃ s : B, s ∉ p ∧ ∀ i i',
      (∀ y ∈ ψ₁ '' Set.range (C.centerGenerator i), s • y ∈ Submodule.span
        (Algebra.adjoin B ((ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ ψ₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (ψ₂ '' Set.range (C.centerGenerator i'))) ∧
      (∀ y ∈ ψ₂ '' Set.range (C.centerGenerator i'), s • y ∈ Submodule.span
        (Algebra.adjoin B ((ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ ψ₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (ψ₁ '' Set.range (C.centerGenerator i))) := by
  classical
  have h' : ∀ i i', ∃ t : B, t ∉ p ∧
      (∀ x ∈ (Submodule.span (Algebra.adjoin B ((ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ ψ₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (ψ₁ '' Set.range (C.centerGenerator i))).restrictScalars B, t • x ∈
        (Submodule.span (Algebra.adjoin B ((ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ ψ₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (ψ₂ '' Set.range (C.centerGenerator i'))).restrictScalars B) ∧
      (∀ x ∈ (Submodule.span (Algebra.adjoin B ((ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ ψ₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (ψ₂ '' Set.range (C.centerGenerator i'))).restrictScalars B, t • x ∈
        (Submodule.span (Algebra.adjoin B ((ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ ψ₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (ψ₁ '' Set.range (C.centerGenerator i))).restrictScalars B) := fun i i' => h i i'
  choose t ht h12 h21 using h'
  refine ⟨∏ i, ∏ i', t i i', ?_, fun i i' => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · have : (∏ i, ∏ i', t i i') ∈ p.primeCompl :=
      Submonoid.prod_mem _ fun i _ => Submonoid.prod_mem _ fun i' _ => ht i i'
    exact this
  all_goals
    have hfac : (∏ i, ∏ i', t i i') = ((∏ j ∈ Finset.univ.erase i, ∏ i'', t j i'') *
        (∏ i'' ∈ Finset.univ.erase i', t i i'')) * t i i' := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i')]
      ring
    rw [hfac, mul_smul]
  · have := h12 i i' y (Submodule.subset_span hy)
    exact Submodule.smul_of_tower_mem _ _ this
  · have := h21 i i' y (Submodule.subset_span hy)
    exact Submodule.smul_of_tower_mem _ _ this

variable {k : Type u} [Field k] [Algebra k (FractionRing A)] [Algebra k (FractionRing B)]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondGenerators_transfer (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i)
    (hov : ∀ i i', Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i)) =
      Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i')))
    (hcc0 : ∀ i, C.chartGenerator i ≠ 0)
    (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x)) (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (s : B) (hs : ∀ i i', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.centerGenerator i), s • y ∈ Submodule.span
        (Algebra.adjoin B ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₁ hb₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₂ hb₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b₂ hb₂ '' Set.range (C.centerGenerator i')))
    (Y₁ Y₂ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB₁ : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y₁)
    (hB₂ : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y₂)
    (hY₂c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn Y₂)
    (G₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a₁ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG₁0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁ ≠ 0)
    (ha₁ : ∀ i, a₁ i ∈ Y₁) (hy₁ : ∀ i, ∃ y ∈ Y₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁)⁻¹)
    (hs₁ : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₁ i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁)⁻¹) = 1)
    (G₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a₂ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG₂0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂ ≠ 0)
    (ha₂ : ∀ i, a₂ i ∈ Y₂) (hy₂ : ∀ i, ∃ y ∈ Y₂, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹)
    (hs₂ : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₂ i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹) = 1)
    (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)) (hŶc : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn Ŷ)
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ)
    (h₁ : ∀ y ∈ Y₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ y ∈ Ŷ) (h₂ : ∀ y ∈ Y₂, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ y ∈ Ŷ) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y₁, (single 0 (algebraMap B _ s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈
      Submodule.span Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y₂) := by
  classical
  intro x hx
  set ψ₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ with hψ₁
  set ψ₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ with hψ₂
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ
  have hRc : ∀ z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r, IsIntegral R z → z ∈ R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra_of_isIntegral Ŷ hBŶ hŶc
  have hRA₁ : ∀ a : A, ψ₁ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ R := fun a => by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap]; exact R.algebraMap_mem _
  have hRA₂ : ∀ a : A, ψ₂ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ R := fun a => by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap]; exact R.algebraMap_mem _
  choose y₁ hy₁Y hy₁e using hy₁
  choose y₂ hy₂Y hy₂e using hy₂
  let e₁ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r := fun i => ψ₁ (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₁)⁻¹)
  let e₂ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r := fun i => ψ₂ (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹)
  have he₁R : ∀ i, e₁ i ∈ R := fun i =>
    ⟨_, h₁ _ (hy₁Y i), by rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁, hy₁e]⟩
  have he₂R : ∀ i, e₂ i ∈ R := fun i =>
    ⟨_, h₂ _ (hy₂Y i), by rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₂ hb₂ φ₂ hφ₂, hy₂e]⟩
  have he₁0 : ∀ i, e₁ i ≠ 0 := fun i =>
    (map_ne_zero ψ₁).2 (mul_ne_zero (hcc0 i) (inv_ne_zero hG₁0))
  have he₂0 : ∀ i, e₂ i ≠ 0 := fun i =>
    (map_ne_zero ψ₂).2 (mul_ne_zero (hcc0 i) (inv_ne_zero hG₂0))
  have hsum₁ : ∑ i, ψ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₁ i)) * e₁ i = 1 := by
    simp only [e₁, ← map_mul, ← map_sum, hs₁, map_one]
  have hsum₂ : ∑ i, ψ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₂ i)) * e₂ i = 1 := by
    simp only [e₂, ← map_mul, ← map_sum, hs₂, map_one]
  have ha₁R : ∀ i, ψ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₁ i)) ∈ R := fun i =>
    ⟨_, h₁ _ (ha₁ i), by rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁]⟩
  have ha₂R : ∀ i, ψ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₂ i)) ∈ R := fun i =>
    ⟨_, h₂ _ (ha₂ i), by rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₂ hb₂ φ₂ hφ₂]⟩
  have hratio : ∀ (G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ≠ 0 → ∀ i j,
      C.chartGenerator j * (C.chartGenerator i)⁻¹ = (C.chartGenerator j * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹)⁻¹ := by
    intro G hG i j
    field_simp [hcc0 i, hG]
  have hX₁ : ∀ i, ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₁ i) := by
    rintro i _ ⟨z, hz, rfl⟩
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_integralClosureOfBlowupAlgebra_le (A := A) C.chartGenerator i ψ₁ R hRc (he₁R i) (he₁0 i)
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ (hRA₁ a)) (fun j => ?_) z hz
    rw [hratio G₁ hG₁0 i j, map_mul, map_inv₀]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ (he₁R j))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R _)
  have hX₂ : ∀ i, ψ₂ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i) := by
    rintro i _ ⟨z, hz, rfl⟩
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_integralClosureOfBlowupAlgebra_le (A := A) C.chartGenerator i ψ₂ R hRc (he₂R i) (he₂0 i)
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ (hRA₂ a)) (fun j => ?_) z hz
    rw [hratio G₂ hG₂0 i j, map_mul, map_inv₀]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ (he₂R j))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R _)
  set RW := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y₂ hB₂
  have hRWc : ∀ z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, IsIntegral RW z → z ∈ RW := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra_of_isIntegral Y₂ hB₂ hY₂c
  have heWR : ∀ i, C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹ ∈ RW := fun i => ⟨_, hy₂Y i, hy₂e i⟩
  have heW0 : ∀ i, C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹ ≠ 0 := fun i => mul_ne_zero (hcc0 i) (inv_ne_zero hG₂0)
  have hXW : ∀ i, ∀ z ∈ C.chartAlgebra i,
      z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv RW (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹) := by
    intro i z hz
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_integralClosureOfBlowupAlgebra_le (A := A) C.chartGenerator i (RingHom.id _) RW hRWc (heWR i) (heW0 i)
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv RW _ (RW.algebraMap_mem a))
      (fun j => by
        rw [RingHom.id_apply, hratio G₂ hG₂0 i j]
        exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv RW _ (heWR j))
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv RW _)) z hz
  have hz : ∀ i, ψ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) ∈ Submodule.span (Algebra.adjoin B ((R : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) ∪ ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
      (ψ₁ '' Set.range (C.centerGenerator i)) := by
    intro i
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image _ _ ψ₁ (fun y hy => ?_) _ _ (hx.2 i)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin (A := A) _ _ ψ₁ ?_ ?_ y hy
    · rintro w (⟨v, hv, rfl⟩ | hw)
      · rw [hψ₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁]
        exact Algebra.subset_adjoin (Or.inl ⟨_, h₁ v hv, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨w, hw, rfl⟩)
    · intro a
      rw [hψ₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
  have hloc : ∀ i', ∀ y ∈ ψ₂ '' Set.range (C.centerGenerator i'),
      y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y₂)) := by
    rintro i' _ ⟨_, ⟨l, rfl⟩, rfl⟩
    obtain ⟨N, z, hz, hze⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_secondGenerator_mem_secondGeneratorSet C hnnX hov Y₂ hB₂ (fun i => C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹) heWR heW0 hXW i' l
    have key : ψ₂ (C.centerGenerator i' l) = ((e₂ i')⁻¹) ^ N * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ z) := by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₂ hb₂ φ₂ hφ₂, ← hψ₂, hze, map_mul, map_pow]
      show _ = ((e₂ i')⁻¹) ^ N * ((e₂ i') ^ N * ψ₂ (C.centerGenerator i' l))
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (he₂0 i'), one_pow, one_mul]
    rw [key]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R _) _)
      (Submodule.subset_span ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  have hT := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.smul_mem_span_of_local_transfer R (fun i => ψ₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) (fun i => ψ₂ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
    (fun i => ψ₁ '' Set.range (C.centerGenerator i)) (fun i => ψ₂ '' Set.range (C.centerGenerator i))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y₂)) (ψ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x)) e₁ (fun i => ψ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₁ i))) e₂
    (fun i => ψ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₂ i))) he₁R ha₁R hsum₁ he₁0 he₂R ha₂R hsum₂ he₂0 hX₁ hX₂ hz s hs hloc
  have hιs : s • ψ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r ((single 0 (algebraMap B _ s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x) := by
    rw [Algebra.smul_def, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.algebraMap_monomialFractionField_eq, map_mul, hψ₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁]
  rw [hιs] at hT
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_laurentToMonomialFractionField_mem Ŷ hBŶ _ hT

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorTransfer
