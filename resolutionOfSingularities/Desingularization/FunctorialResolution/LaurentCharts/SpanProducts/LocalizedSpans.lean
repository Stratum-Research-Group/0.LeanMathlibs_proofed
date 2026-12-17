import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.SecondChartDirection
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.GeneratorIdeals
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.SquareMembership
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LocalizedSpans
universe u

section

open AddMonoidAlgebra

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.span_image2_mul_span (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    Submodule.span Y (Set.image2 (· * ·) (Submodule.span Y S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Submodule.span Y S)) =
      Submodule.span Y (Set.image2 (· * ·) S S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image2_subset Submodule.subset_span
    Submodule.subset_span))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span, ← Set.image2_mul] at h
  exact h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.constant_mul_mem_span (O : Subalgebra k K) (l : Fin r → K) {T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {o z : K} (ho : o ∈ O)
    (hz : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) T) :
    (single 0 (o * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) T := by
  have e : (single 0 (o * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      (⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap (x := (⟨o, ho⟩ : O)))⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) • single 0 z := by
    rw [Subalgebra.smul_def, smul_eq_mul, single_mul_single, add_zero]; rfl
  rw [e]; exact Submodule.smul_mem _ _ hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_span_of_subalgebra_le {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] [Algebra R₁ K] [Algebra R₂ K]
    {O : Subalgebra R₁ K} {P : Subalgebra R₂ K} (h : ∀ x ∈ O, x ∈ P) {s : Set K} {x : K}
    (hx : x ∈ Submodule.span O s) : x ∈ Submodule.span P s := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_le h hx

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_degreeZeroSquare_iff (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hspan : (Submodule.span Y Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) (z : FractionRing A) :
    z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan Y (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) ↔ (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn) := by
  show (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span Y (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y)) ↔ _
  rw [← hspan, _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.span_image2_mul_span]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_pow_mul_mem_of_adjoin_inv (X2 : Subalgebra A (FractionRing A)) (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ X2)
    {f : FractionRing A} (hf : f ∈ X2) :
    ∀ y ∈ Algebra.adjoin k ((X2 : Set (FractionRing A)) ∪ {f⁻¹}), ∃ M : ℕ, f ^ M * y ∈ X2 := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation X2 hf) ?_ (fun c => ⟨0, by rw [pow_zero, one_mul]; exact hk c⟩)
  rintro z (hz | hz)
  · exact ⟨0, by rw [pow_zero, one_mul]; exact hz⟩
  · rw [Set.mem_singleton_iff] at hz; subst hz
    refine ⟨1, ?_⟩
    by_cases h0 : f = 0
    · rw [h0, inv_zero, mul_zero]; exact X2.zero_mem
    · rw [pow_one, mul_inv_cancel₀ h0]; exact X2.one_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_of_adjoin_inv_zero (X2 : Subalgebra A (FractionRing A)) (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ X2)
    {f : FractionRing A} (hf : f = 0) :
    ∀ y ∈ Algebra.adjoin k ((X2 : Set (FractionRing A)) ∪ {f⁻¹}), y ∈ X2 := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (T := X2) ?_ hk
  rintro z (hz | hz)
  · exact hz
  · rw [Set.mem_singleton_iff] at hz; rw [hz, hf, inv_zero]; exact X2.zero_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_normalizedChart_of_mem {X : Subalgebra A (FractionRing A)} {G : Set (FractionRing A)} {g : FractionRing A}
    {x : FractionRing A} (hx : x ∈ X) : x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g := by
  show IsIntegral (Algebra.adjoin A ((X : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G)) x
  exact isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ :
    Algebra.adjoin A ((X : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.generator_mul_inv_mem_normalizedChart {X : Subalgebra A (FractionRing A)} {G : Set (FractionRing A)} {g : FractionRing A}
    {s : FractionRing A} (hs : s ∈ G) : s * g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g := by
  show IsIntegral (Algebra.adjoin A ((X : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G)) _
  rw [← Ring.inverse_eq_inv']
  exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩ :
    Algebra.adjoin A ((X : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_normalizedChart_of_mem_span {R₁ : Type*} [CommSemiring R₁] [Algebra R₁ (FractionRing A)] {B : Subalgebra R₁ (FractionRing A)}
    {X : Subalgebra A (FractionRing A)} {G : Set (FractionRing A)} {g : FractionRing A}
    (hB : ∀ x ∈ B, x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g) {w : FractionRing A}
    (hw : w ∈ Submodule.span B G) : w * g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.generator_mul_inv_mem_normalizedChart hs
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Subalgebra.add_mem _ ha hb
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact Subalgebra.mul_mem _ (hB _ a.2) hy

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LocalizedSpans
