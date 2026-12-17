import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CoverImages
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CommonDenominators
universe u

section

open AddMonoidAlgebra

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M] {P : Ideal B} [hP : P.IsPrime]
    {ι : Type} [Fintype ι] (S₁ S₂ : ι → ι → Submodule B M) (h : ∀ i i', _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P (S₁ i i') (S₂ i i')) :
    ∃ s : B, s ∉ P ∧ ∀ i i', (∀ x ∈ S₁ i i', s • x ∈ S₂ i i') ∧ ∀ x ∈ S₂ i i', s • x ∈ S₁ i i' := by
  classical
  choose t htP h1 h2 using h
  refine ⟨∏ i, ∏ i', t i i', ?_, fun i i' => ?_⟩
  · have : (∏ i, ∏ i', t i i') ∈ P.primeCompl :=
      Submonoid.prod_mem _ fun i _ => Submonoid.prod_mem _ fun i' _ => htP i i'
    exact this
  · obtain ⟨c, hc⟩ : t i i' ∣ ∏ i, ∏ i', t i i' :=
      dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i')) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [hc, mul_comm]
    exact ⟨fun x hx => by rw [mul_smul]; exact Submodule.smul_mem _ _ (h1 i i' x hx),
      fun x hx => by rw [mul_smul]; exact Submodule.smul_mem _ _ (h2 i i' x hx)⟩

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator_normalizing (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) {P : Ideal B} [P.IsPrime] (φ₁ φ₂ : K →+* KB) (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C P φ₁ φ₂) :
    ∃ s : B, s ∉ P ∧
      (∀ i i', ∀ y ∈ φ₁ '' Set.range (C.centerGenerator i), s • y ∈ Submodule.span (Algebra.adjoin B (φ₁ '' (C.chartAlgebra i : Set K) ∪
        φ₂ '' (C.chartAlgebra i' : Set K))) (φ₂ '' Set.range (C.centerGenerator i'))) ∧
      (∀ i i', ∀ y ∈ φ₂ '' Set.range (C.centerGenerator i), s • y ∈ Submodule.span (Algebra.adjoin B (φ₂ '' (C.chartAlgebra i : Set K) ∪
        φ₁ '' (C.chartAlgebra i' : Set K))) (φ₁ '' Set.range (C.centerGenerator i'))) := by
  obtain ⟨s, hsP, hs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator _ _ h
  refine ⟨s, hsP, fun i i' y hy => (hs i i').1 y (Submodule.subset_span hy), fun i i' y hy => ?_⟩
  rw [Set.union_comm]
  exact (hs i' i).2 y (Submodule.subset_span hy)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator_transition (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) {P : Ideal B} [P.IsPrime] (φ₁ φ₂ : K →+* KB) (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C P φ₁ φ₂) :
    ∃ s : B, s ∉ P ∧
      (∀ i l i' l', ∀ y ∈ φ₁ '' Set.range (C.jetGenerator i l), s • y ∈ Submodule.span (Algebra.adjoin B
        (φ₁ '' (C.secondChartAlgebra i l : Set K) ∪ φ₂ '' (C.secondChartAlgebra i' l' : Set K))) (φ₂ '' Set.range (C.jetGenerator i' l'))) ∧
      (∀ i l i' l', ∀ y ∈ φ₂ '' Set.range (C.jetGenerator i l), s • y ∈ Submodule.span (Algebra.adjoin B
        (φ₂ '' (C.secondChartAlgebra i l : Set K) ∪ φ₁ '' (C.secondChartAlgebra i' l' : Set K))) (φ₁ '' Set.range (C.jetGenerator i' l'))) := by
  obtain ⟨s, hsP, hs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator (ι := Σ i, Fin (C.centerCount i))
    (fun p p' => (Submodule.span (Algebra.adjoin B ((φ₁ '' (C.secondChartAlgebra p.1 p.2 : Set K)) ∪ φ₂ '' (C.secondChartAlgebra p'.1 p'.2 : Set K)))
      (φ₁ '' Set.range (C.jetGenerator p.1 p.2))).restrictScalars B)
    (fun p p' => (Submodule.span (Algebra.adjoin B ((φ₁ '' (C.secondChartAlgebra p.1 p.2 : Set K)) ∪ φ₂ '' (C.secondChartAlgebra p'.1 p'.2 : Set K)))
      (φ₂ '' Set.range (C.jetGenerator p'.1 p'.2))).restrictScalars B) (fun p p' => h p.1 p.2 p'.1 p'.2)
  refine ⟨s, hsP, fun i l i' l' y hy => (hs ⟨i, l⟩ ⟨i', l'⟩).1 y (Submodule.subset_span hy),
    fun i l i' l' y hy => ?_⟩
  rw [Set.union_comm]
  exact (hs ⟨i', l'⟩ ⟨i, l⟩).2 y (Submodule.subset_span hy)

end

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.normalizing_transfer (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C)
    (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (Y Y' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (hB' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y')
    (hcov : _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
    (hcov' : _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y' hB') (fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
    (s : B) (hs0 : s ≠ 0)
    (hcan : ∀ i i', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.centerGenerator i),
      s • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.chartAlgebra i' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.centerGenerator i')))
    (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ)
    (h₁ : ∀ x ∈ Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Ŷ) (h₂ : ∀ x ∈ Y', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ Ŷ)
    (hsŶ : (single 0 (algebraMap B _ s)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Submodule.span Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y') := by
  intro x hx
  classical
  obtain ⟨-, -, hnn, -, -, -, -, hovN, -⟩ := hC
  have hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i := fun i l => (hnn i l).1
  obtain ⟨e₁, a₁, he₁, ha₁, hs₁, he₁0, hX₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_covers b₁ hb₁ φ₁ hφ₁ (hŶ := hBŶ) h₁ hcov
  obtain ⟨e₂', a₂', he₂', ha₂', hs₂', he₂'0, hX₂'⟩ := hcov'
  have hp₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b₁ hb₁ φ₁ hφ₁ (hN := hB) (hŶ := hBŶ) h₁
  have hp₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b₂ hb₂ φ₂ hφ₂ (hN := hB') (hŶ := hBŶ) h₂
  have hA₁ : ∀ a : A, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ :=
    fun a => hp₁ _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB).algebraMap_mem a)
  have hA₂ : ∀ a : A, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ :=
    fun a => hp₂ _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y' hB').algebraMap_mem a)
  have key : s • _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y')) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transfer_span_of_partition (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ) (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
      (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.centerGenerator i))
      (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
      (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.centerGenerator i)) _ _ e₁ a₁
      (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ (e₂' i)) (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ (a₂' i))
      he₁ ha₁ hs₁ he₁0 (fun i => hp₂ _ (he₂' i)) (fun i => hp₂ _ (ha₂' i)) ?_
      (fun i => (map_ne_zero _).2 (he₂'0 i)) hX₁ ?_ ?_ s hcan ?_
    · rw [← map_one (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂), ← hs₂', map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
    · rintro i _ ⟨y, hy, rfl⟩
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_mem_of_mem_localization _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) hp₂ hA₂ _ y (hX₂' i hy)
    · intro i
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.chartAlgebra i))
        (Algebra.adjoin B (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ : Subalgebra B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) ∪
          _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) ?_ _ _ (hx.2 i)
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) ?_ (fun a => Algebra.subset_adjoin (Or.inl (hA₁ a)))
      rintro y (⟨n, hn, rfl⟩ | hy)
      · exact Algebra.subset_adjoin (Or.inl (hp₁ _ ⟨n, hn, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    · rintro i _ ⟨_, ⟨l, rfl⟩, rfl⟩
      obtain ⟨n, w, hw, hwe⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_secondGenerator_mem_secondGeneratorSet C hnnX hovN Y' hB' e₂' he₂' he₂'0 (fun i x hx => hX₂' i hx) i l
      have hne : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ (e₂' i) ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 (he₂'0 i))
      have e1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ (C.centerGenerator i l) =
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ (e₂' i))⁻¹ ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ w) := by
        rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₂ hb₂ φ₂ hφ₂, hwe, map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ hne]
      rw [e1]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _) _)
        (Submodule.subset_span ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁] at key
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_of_smul_mem Ŷ hBŶ s hs0 hsŶ _ _ key

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CommonDenominators
