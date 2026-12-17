import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.PairSpans
universe u

section

open AddMonoidAlgebra

section

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_mem_span_image2_mul (R : Subalgebra k L) {S T : Set L} {x y : L} (hx : x ∈ Submodule.span R S)
    (hy : y ∈ Submodule.span R T) : x * y ∈ Submodule.span R (Set.image2 (· * ·) S T) := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    induction hy using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span ⟨s, hs, t, ht, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_mem_span_image2_mul {P Q : Type u} [CommRing P] [CommRing Q] (Ŷ : Subalgebra k L) (Λ₁ : P →+* L)
    (Λ₂ : Q →+* L) (M : Set P) (M' : Set Q) (h : ∀ x ∈ M, Λ₁ x ∈ Submodule.span Ŷ (Λ₂ '' M')) :
    ∀ z ∈ Set.image2 (· * ·) M M, Λ₁ z ∈ Submodule.span Ŷ (Λ₂ '' Set.image2 (· * ·) M' M') := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [map_mul]
  refine Submodule.span_mono ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_mem_span_image2_mul Ŷ (h x hx) (h y hy))
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul _ _ _⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_mem_span_range_pairs (R : Subalgebra k L) {ι κ : Type} (f : ι → L) (g : κ → L) {x y : L}
    (hx : x ∈ Submodule.span R (Set.range f)) (hy : y ∈ Submodule.span R (Set.range g)) :
    x * y ∈ Submodule.span R (Set.range fun q : ι × κ => f q.1 * g q.2) := by
  refine Submodule.span_mono ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_mem_span_image2_mul R hx hy)
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨(a, b), rfl⟩

end

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.embedding_monomialInverse {c : FractionRing A} (hc : c ≠ 0) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, neg_add_cancel, inv_mul_cancel₀ hc]
  exact map_one _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_monomialInverse_mem_normalizedGradedBlowup {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {cn : FractionRing A} {nn : Fin r → ℤ} {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hz : z ∈ Submodule.span Y Gn) :
    z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn := by
  have hgen : ∀ g ∈ Gn, g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn := fun g hg =>
    isIntegral_algebraMap
      (R := Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) '' Gn))
      (x := ⟨_, Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)⟩)
  induction hz using Submodule.span_induction with
  | mem g hg => exact hgen g hg
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup Y Gn cn nn c.2) hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.pow_mul_mem_span_pairs (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y) (i : Fin C.chartCount) {e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (he : e ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (he0 : e ≠ 0)
    (hX : (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) e)
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    (hz : z ∈ Submodule.span Y (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y))) :
    ∃ n : ℕ, e ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB)
      (Set.range fun q : Fin (C.centerCount i) × Fin (C.centerCount i) => C.centerGenerator i q.1 * C.centerGenerator i q.2) := by
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB
  have h1 : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y, ∃ n : ℕ, e ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ Submodule.span R (Set.range (C.centerGenerator i)) := by
    intro x hx
    have hle : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.chartAlgebra i) ≤
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e :=
      Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ hx) hX)
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse he he0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hle (hx.2 i))
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    obtain ⟨n, hn⟩ := h1 x hx
    obtain ⟨m, hm⟩ := h1 y hy
    refine ⟨n + m, ?_⟩
    have e1 : e ^ (n + m) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (x * y) = (e ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) * (e ^ m * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y) := by
      rw [map_mul, pow_add]; ring
    rw [e1]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_mem_span_range_pairs R _ _ hn hm
  | zero => exact ⟨0, by rw [map_zero, mul_zero]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨n + m, ?_⟩
    have e1 : e ^ (n + m) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a + b) =
        e ^ m * (e ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r a) + e ^ n * (e ^ m * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r b) := by
      rw [map_add]; ring
    rw [e1]
    exact Submodule.add_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (R.pow_mem he _) hn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (R.pow_mem he _) hm)
  | smul c a _ ha =>
    obtain ⟨n, hn⟩ := ha
    refine ⟨n, ?_⟩
    have e1 : e ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (c • a) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * (e ^ n * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r a) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; ring
    rw [e1]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra ⟨_, c.2, rfl⟩ hn

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.PairSpans
