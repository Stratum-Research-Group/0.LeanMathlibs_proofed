import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonicRoots
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
universe u

section

open AddMonoidAlgebra Polynomial

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.component_mul_mem (B : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
    (ha : ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r a) ∈ B) (hb : ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r b) ∈ B) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r a * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r b) ∈ B := by
  rw [← map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_coeff_mul, map_sum]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  rw [map_sum]
  refine Subalgebra.sum_mem _ fun m' _ => ?_
  split_ifs
  · rw [map_mul, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding]
    exact Subalgebra.mul_mem _ (ha m) (hb m')
  · rw [map_zero]
    exact Subalgebra.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isHomogeneousOfWeight_inverse {g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight g n) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (Ring.inverse g) (-n) := by
  refine h.elim fun c hc => ?_
  by_cases h0 : c = 0
  · rw [hc, h0, single_zero, map_zero, Ring.inverse_zero]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_zero _
  · refine ⟨c⁻¹, ?_⟩
    rw [Ring.inverse_eq_inv', hc]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, single_mul_single, add_neg_cancel, mul_inv_cancel₀ h0, ← one_def, map_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isGraded_adjoin (S : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hS : ∀ x ∈ S, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x ∈ Algebra.adjoin A S) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (Algebra.adjoin A S) := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap a =>
    refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap a), fun n => ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap a)]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ a
    · exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨?_, fun n => ?_⟩
    · exact hx.1.elim fun a ha => hy.1.elim fun b hb => ⟨a + b, by rw [map_add, ha, hb]⟩
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_add hx.1 hy.1]
      exact Subalgebra.add_mem _ (hx.2 n) (hy.2 n)
  | mul x y _ _ hx hy =>
    refine hx.1.elim fun a ha => hy.1.elim fun b hb => ⟨⟨a * b, by rw [map_mul, ha, hb]⟩, fun n => ?_⟩
    rw [← ha, ← hb]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.component_mul_mem _ a b (fun m => by rw [ha]; exact hx.2 m) (fun m => by rw [hb]; exact hy.2 m) n

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra (k : Type u) [Field k] [Algebra k A] (B : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
  { B.toSubsemiring.comap (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) with
    algebraMap_mem' := fun c => by
      show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) c) ∈ B
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent, IsScalarTower.algebraMap_apply k A (FractionRing A), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]
      exact B.algebraMap_mem (algebraMap k A c) }

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra_isGraded (k : Type u) [Field k] [Algebra k A] (B : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded B) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra k B) := by
  intro f hf n
  show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n (f.coeff n)) ∈ B
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding]
  exact (hB _ hf).2 n

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.component_isIntegral (k : Type u) [Field k] [Algebra k A] (B : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded B) {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : IsIntegral B x) :
    x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧ ∀ n, IsIntegral B (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x) := by
  obtain ⟨p, hpm, hpe⟩ := hx
  have hxr : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.mem_range_of_monic_eval_eq_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul (p.map (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) (hpm.map _) (fun i => ?_) x ?_
    · rw [Polynomial.coeff_map]
      exact (hB _ (p.coeff i).2).1
    · rw [eval_map]
      exact hpe
  refine ⟨hxr, fun n => ?_⟩
  refine hxr.elim fun x' hx' => ?_
  let φ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra k B →+* B :=
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r).comp (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra k B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))).codRestrict B (fun z => z.2)
  have hφ : (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).comp φ = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r).comp (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra k B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) :=
    RingHom.ext fun _ => rfl
  have hl : p ∈ lifts φ := (lifts_iff_coeff_lifts _).2 fun i =>
    ((hB _ (p.coeff i).2).1).elim fun z hz =>
      ⟨⟨z, show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z ∈ B by rw [hz]; exact (p.coeff i).2⟩, Subtype.ext hz⟩
  have hint : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra k B) x' := by
    refine (lifts_and_natDegree_eq_and_monic hl hpm).elim fun q hq => ⟨q, hq.2.2, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_injective ?_⟩
    rw [hom_eval₂, hx', map_zero, ← hφ, ← eval₂_map, hq.1]
    exact hpe
  have h2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_component (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra k B) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.toLaurentSubalgebra_isGraded k B hB) hint n).map_of_comp_eq φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) hφ
  rw [← hx', _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding]
  exact h2

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_normalizedBlowup (k : Type u) [Field k] [Algebra k A] (T G : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hT : ∀ x ∈ T, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧
      ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x ∈ Algebra.adjoin A (T ∪ (fun n => n * Ring.inverse g) '' G))
    (hG : ∀ x ∈ G, ∃ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) (hg : ∃ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight g n) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) T G g) := by
  have hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (Algebra.adjoin A (T ∪ (fun n => n * Ring.inverse g) '' G)) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isGraded_adjoin _ fun x hx => ?_
    refine hx.elim (fun hxT => hT x hxT) (fun hxG => ?_)
    refine hxG.elim fun h hh => ?_
    refine (hG h hh.1).elim fun m hm => hg.elim fun n hn => ?_
    have hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x (m + -n) := by
      rw [← hh.2]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul hm (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isHomogeneousOfWeight_inverse hn)
    refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight hH, fun p => ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight hH]
    split_ifs
    · exact Algebra.subset_adjoin hx
    · exact Subalgebra.zero_mem _
  intro x hx
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.component_isIntegral k _ hB hx
  exact ⟨h.1, fun n => h.2 n⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_chainSubalgebra (k : Type u) [Field k] [Algebra k A] {mc : ℕ} (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hcc : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) (i : Fin mc) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_normalizedBlowup k _ _ _ (fun x hx => ?_) (fun x hx => ?_) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous (hcc i))
  · refine hx.elim fun a ha => ?_
    have hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x 0 := by
      rw [← ha]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap a
    refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight hH, fun n => ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight hH]
    split_ifs
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact Subalgebra.zero_mem _
  · refine hx.elim fun j hj => ?_
    rw [← hj]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous (hcc j)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_overlapSubalgebra (k : Type u) [Field k] [Algebra k A] {mc : ℕ} (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) {mn : Fin mc → ℕ}
    (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hcc : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i))
    (hnn : ∀ i l, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (nnG i l)) (i : Fin mc) (l : Fin (mn i)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) := by
  have hX := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_chainSubalgebra k cc hcc i
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_normalizedBlowup k _ _ _
    (fun x hx => ⟨(hX x hx).1, fun n => Algebra.subset_adjoin (Or.inl ((hX x hx).2 n))⟩)
    (fun x hx => ?_) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous (hnn i l))
  refine hx.elim fun j hj => ?_
  rw [← hj]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous (hnn i j)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
