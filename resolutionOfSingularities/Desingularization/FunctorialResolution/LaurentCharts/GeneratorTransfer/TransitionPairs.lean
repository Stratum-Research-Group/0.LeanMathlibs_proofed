import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CoverImages
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.NormalizingPairCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.TransitionPairs
universe u

section

open AddMonoidAlgebra

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_pairs (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C)
    (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (Y Y' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (hB' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y')
    (hcov : _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
    (hcov' : _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y' hB') (fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
    (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cn cn' : FractionRing A) (nn nn' : Fin r → ℤ)
    (hcn : cn ≠ 0) (hcn' : cn' ≠ 0)
    (hh : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn) (hh' : (single nn' cn' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn')
    (hGn2 : Submodule.span Y Gn = Submodule.span Y (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y)))
    (hGn2' : Submodule.span Y' Gn' = Submodule.span Y' (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y') (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y')))
    (s : B) (hs0 : s ≠ 0)
    (hcan : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.jetGenerator i l),
      s • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.jetGenerator i' l')))
    (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ)
    (h₁ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Ŷ) (h₂ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y' Gn' cn' nn', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ Ŷ)
    (hsŶ : (single 0 (algebraMap B _ s)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Submodule.span Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y' Gn' cn' nn')) := by
  intro x hx
  classical
  obtain ⟨-, -, hnn, hJ, -, -, -, hovN, hovJ⟩ := hC
  have hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i := fun i l => (hnn i l).1
  have hnn0 : ∀ i l, C.centerGenerator i l ≠ 0 := fun i l => nonZeroDivisors.ne_zero (hnn i l).2
  have hJX : ∀ i l l', C.jetGenerator i l l' ∈ C.secondChartAlgebra i l := fun i l l' => (hJ i l l').1
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ
  set N := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn
  set N' := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y' Gn' cn' nn'
  have cN := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.covers_normalizing_pairs C hnnX hnn0 hovN Y hB hcov Gn cn nn hcn hh hGn2
  have cN' := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.covers_normalizing_pairs C hnnX hnn0 hovN Y' hB' hcov' Gn' cn' nn' hcn' hh' hGn2'
  obtain ⟨e₁, a₁, he₁, ha₁, hs₁, he₁0, hX₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_covers b₁ hb₁ φ₁ hφ₁ (hŶ := hBŶ) h₁ cN
  obtain ⟨e₂', a₂', he₂', ha₂', hs₂', he₂'0, hX₂'⟩ := cN'
  have hp₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b₁ hb₁ φ₁ hφ₁ (hN := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB Gn cn nn) (hŶ := hBŶ) h₁
  have hp₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b₂ hb₂ φ₂ hφ₂ (hN := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB' Gn' cn' nn') (hŶ := hBŶ) h₂
  have hA₁ : ∀ a : A, (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ R :=
    fun a => hp₁ _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB Gn cn nn)).algebraMap_mem a)
  have hA₂ : ∀ a : A, (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ R :=
    fun a => hp₂ _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N' (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB' Gn' cn' nn')).algebraMap_mem a)
  set W := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C N')
  have key : s • (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) ∈ Submodule.span R W := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transfer_span_of_partition R (fun p : (Σ i, Fin (C.centerCount i)) => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) '' (C.secondChartAlgebra p.1 p.2 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
      (fun p => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) '' Set.range (C.jetGenerator p.1 p.2)) (fun p : (Σ i, Fin (C.centerCount i)) => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) '' (C.secondChartAlgebra p.1 p.2 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
      (fun p => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) '' Set.range (C.jetGenerator p.1 p.2)) W _ e₁ a₁ (fun p => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (e₂' p)) (fun p => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (a₂' p))
      he₁ ha₁ hs₁ he₁0 (fun p => hp₂ _ (he₂' p)) (fun p => hp₂ _ (ha₂' p)) ?_
      (fun p => (map_ne_zero _).2 (he₂'0 p)) hX₁ ?_ ?_ s (fun p p' => hcan p.1 p.2 p'.1 p'.2) ?_
    · rw [← map_one (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂), ← hs₂', map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
    · rintro p _ ⟨y, hy, rfl⟩
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_mem_of_mem_localization _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) hp₂ hA₂ _ y (hX₂' p hy)
    · intro p
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (N : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra p.1 p.2))
        (Algebra.adjoin B ((R : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) ∪ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) '' (C.secondChartAlgebra p.1 p.2 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) ?_ _ _ (hx.2 p.1 p.2)
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) ?_ (fun a => Algebra.subset_adjoin (Or.inl (hA₁ a)))
      rintro y (⟨n, hn, rfl⟩ | hy)
      · exact Algebra.subset_adjoin (Or.inl (hp₁ _ ⟨n, hn, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    · rintro p _ ⟨_, ⟨l', rfl⟩, rfl⟩
      obtain ⟨n, w, hw, hwe⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_local_generators C hJX hovJ N' (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB' Gn' cn' nn') (he₂' p) (he₂'0 p) (hX₂' p) l'
      have hne : (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (e₂' p) ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 (he₂'0 p))
      have e1 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (C.jetGenerator p.1 p.2 l') = ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (e₂' p))⁻¹ ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ w) := by
        rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₂ hb₂ φ₂ hφ₂, hwe, map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ hne]
      rw [e1]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R _) _)
        (Submodule.subset_span ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁] at key
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_of_smul_mem Ŷ hBŶ s hs0 hsŶ _ _ key

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.TransitionPairs
