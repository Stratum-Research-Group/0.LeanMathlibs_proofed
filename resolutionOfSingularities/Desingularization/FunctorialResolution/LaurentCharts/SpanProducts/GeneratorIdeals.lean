import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.HomogeneousDecomposition
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.GeneratorIdeals
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

private noncomputable def squareSpanIdeal (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Ideal O where
  carrier := {z | (single 0 (z : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn)}
  add_mem' := by
    intro a b ha hb
    show (single 0 ((a : K) + b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn)
    rw [single_add]; exact Submodule.add_mem _ ha hb
  zero_mem' := by
    show (single 0 (0 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn)
    rw [single_zero]; exact Submodule.zero_mem _
  smul_mem' := by
    intro c z hz
    show (single 0 ((c : K) * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn)
    have e : (single 0 ((c : K) * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        (⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap (x := c))⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) • single 0 (z : K) := by
      rw [Subalgebra.smul_def, smul_eq_mul, single_mul_single, add_zero]; rfl
    rw [e]; exact Submodule.smul_mem _ _ hz

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_generators_of_span_mul (O : Subalgebra k K) (l : Fin r → K) (hl : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O)
    (hOic : ∀ x : K, IsIntegral O x → x ∈ O) (hOfg : O.FG)
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hfin : Gn.Finite) (hne : Gn.Nonempty)
    (hmon : ∀ g ∈ Gn, ∃ (n : Fin r → ℤ) (c : K), c ≠ 0 ∧ g = single n c) (hGY : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :
    ∃ Lq : List K, Lq ≠ [] ∧
      (∀ c ∈ Lq, c ≠ 0 ∧ ∃ (na ny : Fin r → ℤ) (ca cy : K), ca ≠ 0 ∧ cy ≠ 0 ∧ single na ca ∈ Gn ∧
        single ny cy ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn ∧ (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single na ca * single ny cy) ∧
      ∀ z : K, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn) →
        z ∈ Submodule.span O {c | c ∈ Lq} := by
  classical
  obtain ⟨N, e, he⟩ := hfin.fin_embedding
  have hmemG : ∀ a : Fin N, e a ∈ Gn := fun a => he ▸ ⟨a, rfl⟩
  choose na ca hca using fun a => hmon (e a) (hmemG a)
  have hspec := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k K r O l hl hlO
  have hOicIn : IsIntegrallyClosedIn O K :=
    isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, hOic x hx⟩, rfl⟩⟩
  have hz0 : ∀ z : K, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l → z ∈ O := fun z h => (hspec.2.2 hOicIn z).1 h
  have hsubY : Set.image2 (· * ·) Gn Gn ⊆ (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).mul_mem (hGY hx) (hGY hy)
  haveI : Algebra.FiniteType k O := (Subalgebra.fg_iff_finiteType O).1 hOfg
  haveI : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing k O
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (squareSpanIdeal O l Gn) : (squareSpanIdeal O l Gn).FG)
  have hGe : Gn = Set.range e := he.symm
  have hdec : ∀ z : s, ∃ f : Fin N → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, (∀ a, f a ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.range e)) ∧
      (single 0 ((z : O) : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ a, e a * f a := by
    intro z
    have hz : (z : O) ∈ squareSpanIdeal O l Gn := by rw [← hs]; exact Ideal.subset_span z.2
    have hz' : (single 0 ((z : O) : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (Set.range e) (Set.range e)) := by rw [← hGe]; exact hz
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_sum_mul_of_mem_span_image2_mul e hz'
  choose F hF hFe using hdec
  let t : s → Fin N → K := fun z a => ca a * (F z a).coeff (-(na a))
  have hsum : ∀ z : s, ((z : O) : K) = ∑ a, t z a := by
    intro z
    have h := congrArg (fun v : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => v.coeff 0) (hFe z)
    simp only [coeff_single, Finsupp.single_eq_same, coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hca a).2, coeff_single_mul_apply, add_zero]
  let Lq : List K := ((s.attach.toList).flatMap fun z => List.ofFn (t z)).filter (fun c => decide (c ≠ 0))
  have hmemL : ∀ c, c ∈ Lq ↔ (∃ (z : s) (a : Fin N), t z a = c) ∧ c ≠ 0 := by
    intro c
    simp only [Lq, List.mem_filter, List.mem_flatMap, List.mem_ofFn, Finset.mem_toList, Finset.mem_attach,
      true_and, decide_eq_true_eq]
  have htL : ∀ (z : s) (a : Fin N), t z a ∈ Submodule.span O {c | c ∈ Lq} := by
    intro z a
    by_cases h0 : t z a = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ((hmemL _).2 ⟨⟨z, a, rfl⟩, h0⟩)
  have hJL : ∀ w : O, w ∈ squareSpanIdeal O l Gn → (w : K) ∈ Submodule.span O {c | c ∈ Lq} := by
    intro w hw
    rw [← hs] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      have := hsum ⟨x, hx⟩
      simp only at this
      rw [this]
      exact Submodule.sum_mem _ fun a _ => htL _ a
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have e1 : ((c • x : O) : K) = c • (x : K) := by
        rw [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.smul_def, smul_eq_mul]
      rw [e1]; exact Submodule.smul_mem _ _ hx
  have hall : ∀ z : K, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn) →
      z ∈ Submodule.span O {c | c ∈ Lq} := by
    intro z hz
    have hzO : z ∈ O := hz0 z (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_subalgebra_of_mem_span_of_subset hsubY hz)
    exact hJL ⟨z, hzO⟩ hz
  refine ⟨Lq, ?_, ?_, hall⟩
  · intro hnil
    obtain ⟨g, hg⟩ := hne
    obtain ⟨n, c, hc, rfl⟩ := hmon g hg
    have h1 := hall _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.constant_square_mem_span_mul O l hg)
    rw [hnil] at h1
    simp only [List.not_mem_nil, Set.setOf_false, Submodule.span_empty, Submodule.mem_bot] at h1
    exact mul_ne_zero (pow_ne_zero 2 hc) (Finset.prod_ne_zero_iff.2 fun D _ =>
      zpow_ne_zero _ (inv_ne_zero (hl D))) h1
  · intro c hc
    obtain ⟨⟨z, a, rfl⟩, h0⟩ := (hmemL c).1 hc
    have hκ : (F z a).coeff (-(na a)) ≠ 0 := fun h => h0 (by simp only [t, h, mul_zero])
    refine ⟨h0, na a, -(na a), ca a, (F z a).coeff (-(na a)), (hca a).1, hκ, (hca a).2 ▸ hmemG a, ?_, ?_⟩
    · have := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.single_coeff_mem_span_of_graded (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O l) (G := Set.range e) (fun g ⟨b, hb⟩ =>
        ⟨na b, ca b, by rw [← hb, (hca b).2]⟩) (hF z a) (-(na a))
      rw [hGe]; exact this
    · rw [single_mul_single, add_neg_cancel]
end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.GeneratorIdeals
