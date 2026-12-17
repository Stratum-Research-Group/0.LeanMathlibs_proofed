import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
universe u

section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover {B L : Type u} [CommRing B] [Field L] [Algebra B L] (R : Subalgebra B L) {ι : Type} [Fintype ι]
    (X : ι → Set L) : Prop :=
  ∃ e a : ι → L, (∀ i, e i ∈ R) ∧ (∀ i, a i ∈ R) ∧ ∑ i, a i * e i = 1 ∧ (∀ i, e i ≠ 0) ∧
    ∀ i, X i ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e i)

section

variable {B L : Type u} [CommRing B] [Field L] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_span_of_unit_partition {R : Subalgebra B L} {S : Set L} {ι : Type} [Fintype ι] (e a : ι → L)
    (he : ∀ i, e i ∈ R) (ha : ∀ i, a i ∈ R) (hsum : ∑ i, a i * e i = 1) (z : L)
    (hz : ∀ i, ∃ n : ℕ, e i ^ n * z ∈ Submodule.span R S) : z ∈ Submodule.span R S := by
  let σ := Fintype.equivFin ι
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_partition_of_unity (e ∘ σ.symm) (a ∘ σ.symm) (fun i => he _) (fun i => ha _) ?_ z
    (fun i => hz _)
  rw [← hsum]
  exact Equiv.sum_comp σ.symm (fun i => a i * e i)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.map_mem_of_mem_localization {A K' : Type u} [CommRing A] [Field K'] [Algebra A K'] (R : Subalgebra A K')
    (R' : Subalgebra B L)
    (ψ : K' →+* L) (hR : ∀ x ∈ R, ψ x ∈ R') (hA : ∀ a : A, ψ (algebraMap A K' a) ∈ R') (e : K') :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e,
      ψ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R' (ψ e) := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_of_mem_adjoin _ _ ψ (fun x hx => ?_)
    (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R' _ (hA a))
  rcases hx with hx | hx
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R' _ (hR x hx)
  · rw [Set.mem_singleton_iff.1 hx, map_inv₀]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R' _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transfer_span_of_partition {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (R : Subalgebra B L) (X₁ g₁ : ι₁ → Set L)
    (X₂ g₂ : ι₂ → Set L) (W : Set L) (z : L) (e₁ a₁ : ι₁ → L) (e₂ a₂ : ι₂ → L)
    (he₁ : ∀ i, e₁ i ∈ R) (ha₁ : ∀ i, a₁ i ∈ R) (hs₁ : ∑ i, a₁ i * e₁ i = 1) (he₁0 : ∀ i, e₁ i ≠ 0)
    (he₂ : ∀ i, e₂ i ∈ R) (ha₂ : ∀ i, a₂ i ∈ R) (hs₂ : ∑ i, a₂ i * e₂ i = 1) (he₂0 : ∀ i, e₂ i ≠ 0)
    (hX₁ : ∀ i, X₁ i ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₁ i))
    (hX₂ : ∀ i, X₂ i ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i))
    (hz : ∀ i, z ∈ Submodule.span (Algebra.adjoin B ((R : Set L) ∪ X₁ i)) (g₁ i)) (s : B)
    (hcan : ∀ i i', ∀ y ∈ g₁ i, s • y ∈ Submodule.span (Algebra.adjoin B (X₁ i ∪ X₂ i')) (g₂ i'))
    (hloc : ∀ i', ∀ y ∈ g₂ i', y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i')) W) :
    s • z ∈ Submodule.span R W := by
  have hU : ∀ i', s • z ∈ Submodule.span (Algebra.adjoin B ((R : Set L) ∪ X₂ i')) (g₂ i') := by
    intro i'
    set U := Algebra.adjoin B ((R : Set L) ∪ X₂ i')
    have hRU : R ≤ U := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_span_of_unit_partition e₁ a₁ (fun i => hRU (he₁ i)) (fun i => hRU (ha₁ i)) hs₁ _
      (fun i => ?_)
    have hV : Algebra.adjoin B ((R : Set L) ∪ X₁ i ∪ X₂ i') ≤
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv U (e₁ i) := by
      refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv U _ (hRU hx)
      · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverse_mono hRU _ (hX₁ i hx)
      · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv U _ (Algebra.subset_adjoin (Or.inr hx))
    have h1 : s • z ∈ Submodule.span (Algebra.adjoin B ((R : Set L) ∪ X₁ i ∪ X₂ i')) (g₂ i') :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.smul_mem_span_of_forall_generators (Algebra.adjoin_mono (Set.subset_union_left)) s
        (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le (Algebra.adjoin_mono (Set.union_subset_union_left _
          Set.subset_union_right)) (hcan i i' y hy)) z (hz i)
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (hRU (he₁ i)) (he₁0 i) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hV h1)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mem_span_of_unit_partition e₂ a₂ he₂ ha₂ hs₂ _ (fun i' => ?_)
  have hUl : Algebra.adjoin B ((R : Set L) ∪ X₂ i') ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i') :=
    Algebra.adjoin_le (Set.union_subset
      (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ hx) (hX₂ i'))
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (he₂ i') (he₂0 i') (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le_of_subset_span hUl (hloc i') (hU i'))

end

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
