import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
universe u

section

open AddMonoidAlgebra

section

variable {A B K' L : Type u} [CommRing A] [CommRing B] [CommRing K'] [CommRing L] [Algebra A K'] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image (S : Subalgebra A K') (S' : Subalgebra B L) (ψ : K' →+* L) (hS : ∀ x ∈ S, ψ x ∈ S')
    (G : Set K') : ∀ z ∈ Submodule.span S G, ψ z ∈ Submodule.span S' (ψ '' G) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : ψ (c • a) = (⟨ψ c, hS c c.2⟩ : S') • ψ a := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin (U : Set K') (S' : Subalgebra B L) (ψ : K' →+* L) (hU : ∀ x ∈ U, ψ x ∈ S')
    (hA : ∀ a : A, ψ (algebraMap A K' a) ∈ S') : ∀ x ∈ Algebra.adjoin A U, ψ x ∈ S' := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact hU z hz
  | algebraMap a => exact hA a
  | add a b _ _ ha hb => rw [map_add]; exact S'.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact S'.mul_mem ha hb

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_secondGenerator_mem_secondGeneratorSet (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i)
    (hov : ∀ i i', Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i)) =
      Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i')))
    (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (e : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (he : ∀ i, e i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (he0 : ∀ i, e i ≠ 0)
    (hX : ∀ i, ∀ x ∈ C.chartAlgebra i, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (e i))
    (i : Fin C.chartCount) (l : Fin (C.centerCount i)) :
    ∃ N : ℕ, ∃ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z = e i ^ N * C.centerGenerator i l := by
  classical
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB
  obtain ⟨w, hw, n₀, hwn⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff (he i) (he0 i)).1 (hX i _ (hnnX i l))
  have hj : ∀ j, ∃ n : ℕ, e i ^ n * C.centerGenerator i l ∈
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.chartAlgebra j))
        (Set.range (C.centerGenerator j)) := by
    intro j
    set U := Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.chartAlgebra j)
    have hRU : R ≤ U := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have h1 : C.centerGenerator i l ∈ Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra j))
        (Set.range (C.centerGenerator j)) := by
      rw [← hov i j]; exact Submodule.subset_span ⟨l, rfl⟩
    have hle : Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra j) ≤
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv U (e i) := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverse_mono hRU _ (hX i x hx)) ?_)
      exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv U _ (Algebra.subset_adjoin (Or.inr hx))
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (hRU (he i)) (he0 i) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hle h1)
  choose nj hnj using hj
  set N := n₀ + ∑ j, nj j
  have hN : e i ^ N * C.centerGenerator i l ∈ R := by
    have e1 : e i ^ N * C.centerGenerator i l = e i ^ (∑ j, nj j) * w := by
      rw [hwn, inv_pow, pow_add]; field_simp [pow_ne_zero _ (he0 i)]
    rw [e1]; exact R.mul_mem (R.pow_mem (he i) _) hw
  obtain ⟨z, hz, hzeq⟩ := hN
  refine ⟨N, z, ⟨hz, fun j => ?_⟩, hzeq⟩
  rw [hzeq]
  have hle : nj j ≤ N :=
    le_add_left (Finset.single_le_sum (fun j' _ => Nat.zero_le (nj j')) (Finset.mem_univ j))
  have e1 : e i ^ N * C.centerGenerator i l = e i ^ (N - nj j) * (e i ^ nj j * C.centerGenerator i l) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [e1]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (Algebra.subset_adjoin (Or.inl (R.pow_mem (he i) _))) (hnj j)

end

section

variable {B : Type u} [CommRing B] [IsDomain B] {k : Type u} [Field k] [Algebra k (FractionRing B)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_laurentToMonomialFractionField_mem (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hB : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Y) (W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r} (hz : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' W)) :
    z ∈ Submodule.span Y W := by
  let M : Submodule (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) :=
    { carrier := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (Submodule.span Y W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, Submodule.add_mem _ hx hy, map_add _ _ _⟩
      zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
      smul_mem' := by
        rintro ⟨c, hc⟩ _ ⟨x, hx, rfl⟩
        obtain ⟨c', hc', rfl⟩ := hc
        refine ⟨c' * x, ?_, ?_⟩
        · have e : c' * x = (⟨c', hc'⟩ : Y) • x := rfl
          rw [e]; exact Submodule.smul_mem _ _ hx
        · rw [map_mul]; rfl }
  have hle : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' W) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩
  obtain ⟨w, hw, hwz⟩ := hle hz
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective hwz]
  exact hw

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
