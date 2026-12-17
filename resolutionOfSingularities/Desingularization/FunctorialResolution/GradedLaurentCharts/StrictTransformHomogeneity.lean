import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformHomogeneity
universe u

section

open AddMonoidAlgebra

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_mono_subalgebra (hRC : R ≤ C) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x : R} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G) :
    (⟨x, hRC x.2⟩ : C) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Ideal.subset_span hy
  | zero => exact Ideal.zero_mem _
  | add y z _ _ hy hz =>
    have e : (⟨((y + z : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hRC (y + z).2⟩ : C) = ⟨y, hRC y.2⟩ + ⟨z, hRC z.2⟩ := rfl
    rw [e]
    exact Ideal.add_mem _ hy hz
  | smul a y _ hy =>
    have e : (⟨((a • y : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hRC (a • y).2⟩ : C) = ⟨a, hRC a.2⟩ * ⟨y, hRC y.2⟩ := rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ hy

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_of_le (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra C) (hRC : R ≤ C) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G) := by
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_span hC
  intro t ht m h
  have htR : (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hGR ht
  have h1 : (⟨t, htR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G := Ideal.subset_span ht
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_mono_subalgebra hRC G (hG ⟨t, htR⟩ h1 m (hR _ htR m))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_strictTransformSet (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra C) (hRC : R ≤ C) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)) (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G)) := by
  have hGC := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_of_le hR hC hRC hGR hG
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_span hC
  intro t ht m h
  apply (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_idealOfSet_strictTransformSet hzC _).mpr
  obtain ⟨htC, N, y, hy, hty⟩ := ht
  have hyC : y ∈ C := by
    rw [← hty]
    exact Subalgebra.mul_mem _ htC (Subalgebra.pow_mem _ hzC _)
  have hy' : (⟨y, hyC⟩ : C) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet G ⟨y, hyC⟩).mp hy
  have hcomp := hGC ⟨y, hyC⟩ hy' (m + N • n) (hC y hyC _)
  have heq : (single (m + N • n) (y.coeff (m + N • n)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
      = single m ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) * (single n c) ^ N := by
    rw [← hty, single_pow, coeff_mul_single_apply, add_neg_cancel_right, single_mul_single]
  exact ⟨h, N, _, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet G _).mpr hcomp, heq.symm⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_single (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra C) (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C {single n c}) := by
  classical
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_span hC
  intro t ht m h
  have ht' : (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single n c := ht
  by_cases hm : m = n
  · subst hm
    have e : (⟨_, h⟩ : C) = t := Subtype.ext (by simp [ht', coeff_single])
    rw [e]
    exact Ideal.subset_span ht
  · have e : (⟨_, h⟩ : C) = 0 := Subtype.ext (by simp [ht', coeff_single, Ne.symm hm])
    rw [e]
    exact Ideal.zero_mem _

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformHomogeneity
