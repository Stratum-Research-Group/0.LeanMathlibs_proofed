import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CoverImages
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.PairSpans
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LinkedTransitions
universe u

section

open AddMonoidAlgebra

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_single (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C)
    (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (N N' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hN : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N)
    (hN' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N')
    (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (hX : (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N hN)
    (i' : Fin C.chartCount) (l' : Fin (C.centerCount i')) (hX' : (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N' hN')
    (s : B) (hs0 : s ≠ 0)
    (hcan : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.jetGenerator i l),
      s • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.jetGenerator i' l')))
    (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ)
    (h₁ : ∀ x ∈ N, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Ŷ) (h₂ : ∀ x ∈ N', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ Ŷ)
    (hsŶ : (single 0 (algebraMap B _ s)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C N, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Submodule.span Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C N') := by
  intro x hx
  classical
  obtain ⟨-, -, -, hJ, -, -, -, -, hovJ⟩ := hC
  have hJX : ∀ i l l', C.jetGenerator i l l' ∈ C.secondChartAlgebra i l := fun i l l' => (hJ i l l').1
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ
  have hp₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b₁ hb₁ φ₁ hφ₁ (hN := hN) (hŶ := hBŶ) h₁
  have hp₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b₂ hb₂ φ₂ hφ₂ (hN := hN') (hŶ := hBŶ) h₂
  have hA₁ : ∀ a : A, (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) ∈ R :=
    fun a => hp₁ _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N hN).algebraMap_mem a)
  set W := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C N')
  have hR1 : ∀ z ∈ R, z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R 1 :=
    fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ hz
  have key : s • (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) ∈ Submodule.span R W := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transfer_span_of_partition R (fun _ : Unit => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
      (fun _ => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) '' Set.range (C.jetGenerator i l))
      (fun _ : Unit => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))
      (fun _ => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) '' Set.range (C.jetGenerator i' l')) W _ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => R.one_mem) (fun _ => R.one_mem) (by simp) (fun _ => one_ne_zero)
      (fun _ => R.one_mem) (fun _ => R.one_mem) (by simp) (fun _ => one_ne_zero) ?_ ?_ ?_ s
      (fun _ _ => hcan i l i' l') ?_
    · rintro - _ ⟨y, hy, rfl⟩
      exact hR1 _ (hp₁ _ (hX hy))
    · rintro - _ ⟨y, hy, rfl⟩
      exact hR1 _ (hp₂ _ (hX' hy))
    · intro _
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (N : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra i l))
        (Algebra.adjoin B ((R : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) ∪ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) ?_ _ _ (hx.2 i l)
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁) ?_ (fun a => Algebra.subset_adjoin (Or.inl (hA₁ a)))
      rintro y (⟨n, hn, rfl⟩ | hy)
      · exact Algebra.subset_adjoin (Or.inl (hp₁ _ ⟨n, hn, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    · rintro - _ ⟨_, ⟨l'', rfl⟩, rfl⟩
      have hX1 : (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N' hN') 1 :=
        fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hX' hz)
      obtain ⟨n, w, hw, hwe⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_local_generators C hJX hovJ N' hN' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N' hN').one_mem one_ne_zero hX1 l''
      have e1 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂) (C.jetGenerator i' l' l'') = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ w) := by
        rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₂ hb₂ φ₂ hφ₂, hwe, one_pow, one_mul]
      rw [e1]
      exact Submodule.subset_span ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b₁ hb₁ φ₁ hφ₁] at key
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_of_smul_mem Ŷ hBŶ s hs0 hsŶ _ _ key

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_chainSet_of_linked (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S N : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hSN : S ≤ N)
    (hN : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N) (τ : Fin r → FractionRing A)
    (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C S τ) : ∃ (i : Fin C.chartCount) (l : Fin (C.centerCount i)), (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N hN := by
  obtain ⟨i, l, g, -, -, hS, -⟩ := hL
  refine ⟨i, l, fun y hy => ?_⟩
  have hy' : y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹})) τ := by
    have h1 : y ∈ Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹}) := Algebra.subset_adjoin (Or.inl hy)
    have h2 : y ∈ Algebra.adjoin A (((Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹}) :
        Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
        Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹))) :=
      Algebra.subset_adjoin (Or.inl (Or.inl h1))
    exact isIntegral_algebraMap (R := Algebra.adjoin A _) (x := ⟨y, h2⟩)
  rw [← hS] at hy'
  obtain ⟨z, hz, rfl⟩ := hy'
  exact ⟨z, hSN hz, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.le_localization (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (h : FractionRing A) : S ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_linked (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C) (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (S S' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (h h' : FractionRing A)
    (hS : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S)
    (hS' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S')
    (τ τ' : Fin r → FractionRing A) (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C S τ) (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C S' τ')
    (s : B) (hs0 : s ≠ 0)
    (hcan : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.jetGenerator i l),
      s • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.jetGenerator i' l')))
    (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ)
    (h₁ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Ŷ) (h₂ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ Ŷ)
    (hsŶ : (single 0 (algebraMap B _ s)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h), _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Submodule.span Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h')) := by
  have hN : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.le_localization S h (hS a)
  have hN' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h' :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.le_localization S' h' (hS' a)
  obtain ⟨i, l, hX⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_chainSet_of_linked C S (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h) (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.le_localization S h) hN τ hL
  obtain ⟨i', l', hX'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_chainSet_of_linked C S' (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h') (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.le_localization S' h') hN' τ' hL'
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_single 𝔈 IS C hC b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ _ _ hN hN' i l hX i' l' hX' s hs0 hcan Ŷ hBŶ h₁ h₂ hsŶ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_linked_sq (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C) (b₁ b₂ : A →+* B) (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x))
    (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (S S' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (h h' : FractionRing A)
    (hS : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S)
    (hS' : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S')
    (τ τ' : Fin r → FractionRing A) (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C S τ) (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C S' τ')
    (s : B) (hs0 : s ≠ 0)
    (hcan : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' Set.range (C.jetGenerator i l),
      s • y ∈ Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₁ hb₁ '' (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b₂ hb₂ '' Set.range (C.jetGenerator i' l')))
    (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ)
    (h₁ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ x ∈ Ŷ) (h₂ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h', _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ x ∈ Ŷ)
    (hsŶ : (single 0 (algebraMap B _ s)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) :
    ∀ z ∈ Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h)),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ z ∈ Submodule.span Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S' h'))) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_mem_span_image2_mul Ŷ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂) _ _
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_linked 𝔈 IS C hC b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ S S' h h' hS hS' τ τ' hL hL' s hs0 hcan Ŷ hBŶ h₁ h₂ hsŶ)

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LinkedTransitions
