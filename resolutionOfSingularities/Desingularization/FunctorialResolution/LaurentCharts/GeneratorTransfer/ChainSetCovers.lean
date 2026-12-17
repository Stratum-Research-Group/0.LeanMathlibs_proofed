import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (cn : FractionRing A) (nn : Fin r → ℤ) :
    ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn :=
  fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup Y Gn cn nn (hB a)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_local_generators (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hJX : ∀ i l l', C.jetGenerator i l l' ∈ C.secondChartAlgebra i l)
    (hov : ∀ i l i' l', Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i' l'))
        (Set.range (C.jetGenerator i l)) =
      Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i' l')) (Set.range (C.jetGenerator i' l')))
    (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S)
    {i : Fin C.chartCount} {l : Fin (C.centerCount i)} {e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (he : e ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra S hB) (he0 : e ≠ 0)
    (hX : (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra S hB) e) (l' : Fin (C.jetCount i l)) :
    ∃ N : ℕ, ∃ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C S, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z = e ^ N * C.jetGenerator i l l' := by
  classical
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra S hB
  obtain ⟨w, hw, n₀, hwn⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff he he0).1 (hX (hJX i l l'))
  have hj : ∀ p : Σ i, Fin (C.centerCount i), ∃ n : ℕ, e ^ n * C.jetGenerator i l l' ∈
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra p.1 p.2))
        (Set.range (C.jetGenerator p.1 p.2)) := by
    intro p
    set U := Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra p.1 p.2)
    have hRU : R ≤ U := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have h1 : C.jetGenerator i l l' ∈ Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra p.1 p.2))
        (Set.range (C.jetGenerator p.1 p.2)) := by
      rw [← hov i l p.1 p.2]; exact Submodule.subset_span ⟨l', rfl⟩
    have hle : Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra p.1 p.2) ≤
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv U e := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverse_mono hRU _ (hX hx)) ?_)
      exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv U _ (Algebra.subset_adjoin (Or.inr hx))
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (hRU he) he0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hle h1)
  choose nj hnj using hj
  set N := n₀ + ∑ p, nj p
  have hN : e ^ N * C.jetGenerator i l l' ∈ R := by
    have e1 : e ^ N * C.jetGenerator i l l' = e ^ (∑ p, nj p) * w := by
      rw [hwn, inv_pow, pow_add]; field_simp [pow_ne_zero _ he0]
    rw [e1]; exact R.mul_mem (R.pow_mem he _) hw
  obtain ⟨z, hz, hzeq⟩ := hN
  refine ⟨N, z, ⟨hz, fun i' l'' => ?_⟩, hzeq⟩
  rw [hzeq]
  have hle : nj ⟨i', l''⟩ ≤ N :=
    le_add_left (Finset.single_le_sum (fun p _ => Nat.zero_le (nj p)) (Finset.mem_univ _))
  have e1 : e ^ N * C.jetGenerator i l l' = e ^ (N - nj ⟨i', l''⟩) * (e ^ nj ⟨i', l''⟩ * C.jetGenerator i l l') := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [e1]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (Algebra.subset_adjoin (Or.inl (R.pow_mem he _))) (hnj ⟨i', l''⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.covers_chainSets (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hcc : ∀ i, C.chartGenerator i ≠ 0) (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hY : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn Y) (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ≠ 0)
    (ha : ∀ i, a i ∈ Y) (hc : ∀ i, ∃ y ∈ Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹)
    (hsum : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) = 1) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) := by
  have he0 : ∀ i, C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹ ≠ 0 := fun i => mul_ne_zero (hcc i) (inv_ne_zero hG0)
  refine ⟨fun i => C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹, fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i), fun i => hc i, fun i => ⟨a i, ha i, rfl⟩, hsum,
    he0, fun i x hx => ?_⟩
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_integralClosureOfBlowupAlgebra_le (A := A) C.chartGenerator i (RingHom.id _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra_of_isIntegral Y hB hY) (hc i) (he0 i)
    (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB).algebraMap_mem a)) (fun j => ?_) x hx
  have e1 : RingHom.id (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C.chartGenerator j * (C.chartGenerator i)⁻¹) = (C.chartGenerator j * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹)⁻¹ := by
    rw [RingHom.id_apply]; field_simp [hcc i, hG0]
  rw [e1]
  exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hc j))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
