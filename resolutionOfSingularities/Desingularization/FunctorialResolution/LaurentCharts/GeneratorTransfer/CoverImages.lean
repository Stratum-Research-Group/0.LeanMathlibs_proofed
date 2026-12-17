import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CoverImages
universe u

section

open AddMonoidAlgebra

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image (b : A →+* B) (hb : Function.Injective b) (φ : FractionRing A →+* FractionRing B)
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap B _ (b x)) {N : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {hN}
    {Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)} {hŶ} (h : ∀ x ∈ N, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ x ∈ Ŷ) :
    ∀ w ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N hN, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb w ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hŶ := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, h y hy, (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField b hb φ hφ y).symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.embedding_single_zero (c : FractionRing B) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (single 0 c) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField B r c := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, ofAdd_zero, map_one, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_covers (b : A →+* B) (hb : Function.Injective b) (φ : FractionRing A →+* FractionRing B)
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap B _ (b x)) {N : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {hN}
    {Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)} {hŶ} (h : ∀ x ∈ N, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ x ∈ Ŷ) {ι : Type} [Fintype ι]
    {X : ι → Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hc : _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N hN) X) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hŶ) (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb '' X i) := by
  obtain ⟨e, a, he, ha, hs, he0, hX⟩ := hc
  have hp := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_image b hb φ hφ (hN := hN) (hŶ := hŶ) h
  refine ⟨fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b hb (e i), fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b hb (a i), fun i => hp _ (he i), fun i => hp _ (ha i), ?_,
    fun i => (map_ne_zero _).2 (he0 i), fun i => ?_⟩
  · rw [← map_one (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb), ← hs, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  · rintro _ ⟨y, hy, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_mem_of_mem_localization _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b hb) hp (fun a => hp _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra N hN).algebraMap_mem a)) _ y (hX i hy)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_of_smul_mem (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hBŶ : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) (s : B) (hs0 : s ≠ 0)
    (hsŶ : (single 0 (algebraMap B _ s)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Ŷ) (V : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) (hkey : s • _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' V)) :
    z ∈ Submodule.span Ŷ V := by
  have hsK : algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) s = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField B r (algebraMap B (FractionRing B) s) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.algebraMap_monomialFractionField_eq, _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.embedding_single_zero]
  have hs0' : algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) s ≠ 0 := by
    rw [hsK]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hs0)
  have hsinv : (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) s)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Ŷ hBŶ := ⟨_, hsŶ, by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.embedding_single_zero, map_inv₀, hsK]⟩
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_laurentToMonomialFractionField_mem Ŷ hBŶ _ ?_
  have e2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r z = (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) s)⁻¹ * (s • _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r z) := by
    rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hs0', one_mul]
  rw [e2]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra hsinv hkey

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CoverImages
