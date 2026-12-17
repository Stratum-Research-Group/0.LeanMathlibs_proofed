import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.HomogeneousDecomposition
universe u

section

open AddMonoidAlgebra

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_subalgebra_of_mem_span_of_subset {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hS : S ⊆ R) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hz : z ∈ Submodule.span R S) : z ∈ R := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.constant_square_mem_span_mul (O : Subalgebra k K) (l : Fin r → K) {Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {n : Fin r → ℤ} {c : K}
    (hg : single n c ∈ Gn) :
    (single 0 (c ^ 2 * ∏ D, (l D)⁻¹ ^ (-(n D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn) := by
  have hτ : ∀ D ∈ (Finset.univ : Finset (Fin r)),
      (single (2 • Pi.single D (1 : ℤ)) ((fun D => (l D)⁻¹) D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
      (single (-(2 • Pi.single D (1 : ℤ))) ((fun D => (l D)⁻¹) D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun D _ => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart O l D, by simp only [inv_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart O l D⟩
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_prod_weightTwo_mem hτ (-n) (fun D hD => absurd (Finset.mem_univ D) hD)
  have e : (single 0 (c ^ 2 * ∏ D, (l D)⁻¹ ^ (-(n D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      (⟨_, ht⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) • (single n c * single n c) := by
    rw [Subalgebra.smul_def, smul_eq_mul, single_mul_single, single_mul_single]
    congr 1
    · ext D; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]; ring
    · simp only [Pi.neg_apply]; ring
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hg, _, hg, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.single_coeff_mem_span_of_graded {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hY : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Y) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hG : ∀ g ∈ G, ∃ (n : Fin r → ℤ) (c : K), g = single n c) {p : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hp : p ∈ Submodule.span Y G) :
    ∀ n : Fin r → ℤ, (single n (p.coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span Y G := by
  classical
  induction hp using Submodule.span_induction with
  | mem g hg =>
    intro n
    obtain ⟨m, c, rfl⟩ := hG g hg
    by_cases h : m = n
    · subst h; rw [coeff_single, Finsupp.single_eq_same]; exact Submodule.subset_span hg
    · rw [coeff_single, Finsupp.single_apply, if_neg h, single_zero]; exact Submodule.zero_mem _
  | zero => intro n; rw [coeff_zero, Finsupp.zero_apply, single_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    intro n; rw [coeff_add, Finsupp.add_apply, single_add]; exact Submodule.add_mem _ (ha n) (hb n)
  | smul y p _ hp =>
    intro n
    rw [Subalgebra.smul_def, smul_eq_mul, coeff_mul_apply_left, Finsupp.sum]
    rw [show (single n (∑ m ∈ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m * p.coeff (-m + n)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      ∑ m ∈ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, single n ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m * p.coeff (-m + n)) from
        map_sum (singleAddHom n) _ _]
    refine Submodule.sum_mem _ fun m _ => ?_
    have e : (single n ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m * p.coeff (-m + n)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        (⟨_, hY y y.2 m⟩ : Y) • single (-m + n) (p.coeff (-m + n)) := by
      rw [Subalgebra.smul_def, smul_eq_mul, single_mul_single, add_neg_cancel_left]
    rw [e]; exact Submodule.smul_mem _ _ (hp (-m + n))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_sum_mul_of_mem_span_image2_mul {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {N : ℕ} (e : Fin N → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {v : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hv : v ∈ Submodule.span Y (Set.image2 (· * ·) (Set.range e) (Set.range e))) :
    ∃ f : Fin N → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, (∀ a, f a ∈ Submodule.span Y (Set.range e)) ∧ v = ∑ a, e a * f a := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hv
    refine ⟨Pi.single a (e b), fun j => ?_, ?_⟩
    · by_cases h : j = a
      · subst h; rw [Pi.single_eq_same]; exact Submodule.subset_span ⟨b, rfl⟩
      · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single a (fun j _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
  | zero => exact ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨f', hf', rfl⟩ := hb
    exact ⟨f + f', fun j => Submodule.add_mem _ (hf j) (hf' j), by
      rw [← Finset.sum_add_distrib]; simp only [Pi.add_apply, mul_add]⟩
  | smul y v _ hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    refine ⟨fun j => (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * f j, fun j => ?_, ?_⟩
    · have : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * f j = y • f j := by rw [Subalgebra.smul_def, smul_eq_mul]
      show (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * f j ∈ _
      rw [this]; exact Submodule.smul_mem _ _ (hf j)
    · rw [Subalgebra.smul_def, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.HomogeneousDecomposition
