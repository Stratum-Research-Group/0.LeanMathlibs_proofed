import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ComponentHoms
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SpanDescent
universe u

section

open AddMonoidAlgebra

section

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

private theorem constantsSubalgebra_coeff {B : Set K'} {c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hc : c ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B)) :
    ∃ x ∈ Algebra.adjoin k B, c = single 0 x := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨b, hb, rfl⟩ := hx; exact ⟨b, Algebra.subset_adjoin hb, rfl⟩
  | algebraMap a =>
    exact ⟨algebraMap k K' a, Subalgebra.algebraMap_mem _ a, by rw [AddMonoidAlgebra.coe_algebraMap]; rfl⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨x1, m1, rfl⟩ := h1; obtain ⟨y1, m2, rfl⟩ := h2
    exact ⟨x1 + y1, Subalgebra.add_mem _ m1 m2, by rw [single_add]⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨x1, m1, rfl⟩ := h1; obtain ⟨y1, m2, rfl⟩ := h2
    exact ⟨x1 * y1, Subalgebra.mul_mem _ m1 m2, by rw [single_mul_single, add_zero]⟩

private noncomputable def baseChangeSpan (φ : K →+* K') (B : Set K') (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (V : Submodule Y (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    Submodule (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' (V : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))

private theorem combinationSpan_mul_mem_baseChangeSpan (φ : K →+* K') (B : Set K') (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (V : Submodule Y (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    {c a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hc : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B Y) (ha : a ∈ baseChangeSpan φ B Y V) : c * a ∈ baseChangeSpan φ B Y V := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    refine hx.elim fun y hy => ?_
    rw [← hy]
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, hv, rfl⟩ := hz
      rw [← map_mul]
      refine Submodule.subset_span ⟨(y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * v, ?_, rfl⟩
      have := V.smul_mem y hv
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    | zero => rw [mul_zero]; exact zero_mem _
    | add z t _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

private theorem component_zero_mem_baseChangeSpan (φ : K →+* K') (B : Set K') (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (V : Submodule Y (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hV : ∀ v ∈ V, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 v ∈ V) :
    ∀ a ∈ baseChangeSpan φ B Y V, ∃ x ∈ Submodule.span (Algebra.adjoin k B) (φ '' {z | (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ V}),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 a = single 0 x := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨φ (v.coeff 0), Submodule.subset_span ⟨v.coeff 0, hV v hv, rfl⟩, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_mapRingHom]
  | zero => exact ⟨0, zero_mem _, by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x1, m1, e1⟩ := ha; obtain ⟨y1, m2, e2⟩ := hb
    refine ⟨x1 + y1, add_mem m1 m2, ?_⟩
    rw [single_add, ← e1, ← e2]; simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, single_add]
  | smul c a _ ha =>
    obtain ⟨x1, m1, e1⟩ := ha
    obtain ⟨c1, mc, ec⟩ := constantsSubalgebra_coeff c.2
    refine ⟨c1 * x1, ?_, ?_⟩
    · have := Submodule.smul_mem _ (⟨c1, mc⟩ : Algebra.adjoin k B) m1
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    · rw [Subalgebra.smul_def, smul_eq_mul, ec, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous 0 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 c1), sub_zero, e1,
        single_mul_single, add_zero, mul_comm]

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_adjoin_of_mem_span_baseChange {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
    (φ : K →+* K') (B : Set K') (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hY : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Y) (N : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hN : ∀ x ∈ N, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ N) (w : K')
    (hw : (single 0 w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B Y)
      ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' Set.image2 (· * ·) N N)) :
    w ∈ Submodule.span (Algebra.adjoin k B)
      (φ '' {z | (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span Y (Set.image2 (· * ·) N N)}) := by
  set V := Submodule.span Y (Set.image2 (· * ·) N N) with hVdef
  have hsub : ∀ a ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B Y)
      ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' Set.image2 (· * ·) N N),
      a ∈ baseChangeSpan φ B Y V := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      dsimp only
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap]
      exact Submodule.subset_span ⟨f, Submodule.subset_span hf, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact combinationSpan_mul_mem_baseChangeSpan φ B Y V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange c.2) ha
  have hV : ∀ v ∈ V, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 v ∈ V := fun v hv => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_span_products hY hN v hv 0
  obtain ⟨x, hx, e⟩ := component_zero_mem_baseChangeSpan φ B Y V hV _ (hsub _ hw)
  have e2 : (single 0 w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = single 0 x := by
    rw [← e, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_single, Finsupp.single_eq_same]
  have e3 : w = x := by simpa using congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r => f.coeff 0) e2
  rw [e3]
  exact hx

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SpanDescent
