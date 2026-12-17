import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.HomogeneousGenerators
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.embedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.mem_span_of_le {L : Type u} [CommRing L] [Algebra A L] {R R' : Subalgebra A L} (h : R ≤ R') (s : Set L)
    {x : L} (hx : x ∈ Submodule.span R s) : x ∈ Submodule.span R' s := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul t y _ hy =>
    have e : t • y = (⟨(t : L), h t.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.subset_integralHull (X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A) :
    (X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X1 τ := fun x hx => by
  show IsIntegral _ x
  have hx' : x ∈ Algebra.adjoin A ((X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹))) :=
    Algebra.subset_adjoin (Or.inl (Or.inl hx))
  exact isIntegral_algebraMap (x := (⟨x, hx'⟩ : Algebra.adjoin A _))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.integralHullSubalgebra (X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A) : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  (integralClosure (Algebra.adjoin A ((X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹)))) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).restrictScalars A

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.coe_integralHullSubalgebra (X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.integralHullSubalgebra X1 τ : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X1 τ := rfl

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_homogeneous_generators (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A)
    (i : Fin C.chartCount) (l' : Fin (C.centerCount i)) (X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X1 τ) (hX1 : (C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ X1)
    (hJX : ∀ a, C.jetGenerator i l' a ∈ C.secondChartAlgebra i l') (hhom : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (C.jetGenerator i l' a)) :
    ∃ (w : Fin (C.jetCount i l') → Fin r → ℤ) (c : Fin (C.jetCount i l') → FractionRing A), (∀ a, c a ≠ 0) ∧
      (∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S) ∧ ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a) = C.jetGenerator i l' a := by
  have hmem : ∀ a, ∃ y ∈ S, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.jetGenerator i l' a := fun a => by
    have h : C.jetGenerator i l' a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := hS ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.subset_integralHull X1 τ (hX1 (hJX a))
    obtain ⟨y, hy, e⟩ := h
    exact ⟨y, hy, e⟩
  choose n cc hcc hJ using hhom
  refine ⟨n, cc, hcc, fun a => ?_, fun a => (hJ a).symm⟩
  obtain ⟨y, hy, e⟩ := hmem a
  have : y = single (n a) (cc a) := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.embedding_injective (e.trans (hJ a))
  show single (n a) (cc a) ∈ S
  rwa [← this]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.secondCenter_eq_span (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A)
    (i : Fin C.chartCount) (l' : Fin (C.centerCount i)) (X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X1 τ) (hX1 : (C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ X1)
    (hcomp : ∀ (i2 : Fin C.chartCount) (l2 : Fin (C.centerCount i2)),
      Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i2 l2)) (Set.range (C.jetGenerator i l')) =
        Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i2 l2)) (Set.range (C.jetGenerator i2 l2)))
    (w : Fin (C.jetCount i l') → Fin r → ℤ) (c : Fin (C.jetCount i l') → FractionRing A) (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S)
    (hxι : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a) = C.jetGenerator i l' a) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C S = (Submodule.span S (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
  have hSsub : ∀ x ∈ Submodule.span S (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c)), x ∈ S := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hxS a
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul s x _ hx => exact S.mul_mem s.2 hx
  have hR1 : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra i l') ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.integralHullSubalgebra X1 τ := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.coe_integralHullSubalgebra, ← hS]; exact hx
    · intro x hx; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.coe_integralHullSubalgebra]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.subset_integralHull X1 τ (hX1 hx)
  ext x
  constructor
  · rintro ⟨hxS', hx⟩
    have h1 := hx i l'
    obtain ⟨f, hf⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.mp h1
    have hf' : ∀ a, ((f a : Algebra.adjoin A _) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := fun a => by
      have h2 := hR1 (f a).2
      rw [← SetLike.mem_coe, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.coe_integralHullSubalgebra, ← hS] at h2
      exact h2
    choose s hs hsf using hf'
    have hx' : x = ∑ a, s a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a := by
      apply _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.embedding_injective
      rw [map_sum, ← hf]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hsf a, hxι a]
      rfl
    rw [hx']
    refine Submodule.sum_mem _ fun a _ => ?_
    have e : s a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a = (⟨s a, hs a⟩ : S) • _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    refine ⟨hSsub x hx, fun i2 l2 => ?_⟩
    have hle : Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.secondChartAlgebra i2 l2) ≤
        Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra i2 l2) := by
      refine Algebra.adjoin_mono (Set.union_subset_union_left _ fun y hy => ?_)
      rw [hS]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.subset_integralHull X1 τ (hX1 hy)
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [hxι a]
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.mem_span_of_le hle _ ?_
      rw [← hcomp i2 l2]
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul s y _ hy =>
      have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (s • y) = (⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r s, Algebra.subset_adjoin (Or.inl ⟨s, s.2, rfl⟩)⟩ :
          Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ C.secondChartAlgebra i2 l2)) • _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y := by
        show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * y) = _
        rw [map_mul]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_image2_mul_span {B : Type u} [CommRing B] [Algebra k B] (S : Subalgebra k B) (X : Set B) :
    Submodule.span S (Set.image2 (· * ·) (Submodule.span S X : Set B) (Submodule.span S X : Set B)) =
      Submodule.span S (Set.image2 (· * ·) X X) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image2_subset Submodule.subset_span Submodule.subset_span))
  rintro _ ⟨u, hu, v, hv, rfl⟩
  show u * v ∈ Submodule.span S (Set.image2 (· * ·) X X)
  induction hu using Submodule.span_induction with
  | mem x hx =>
    show x * v ∈ Submodule.span S (Set.image2 (· * ·) X X)
    induction hv using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul s y _ hy =>
      have e : x * (s • y) = s • (x * y) := by
        show x * ((s : B) * y) = (s : B) * (x * y)
        ring
      rw [e]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul s x _ hx =>
    have e : (s • x) * v = s • (x * v) := by
      show ((s : B) * x) * v = (s : B) * (x * v)
      ring
    rw [e]; exact Submodule.smul_mem _ _ hx

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.HomogeneousGenerators
