import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.TraceGeneratorIdeals
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormSpan
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squareNorm_mem_span_squareNorms {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} {τ : Fin r → K} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hwt : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0)
    (hτ0 : ∀ D ∈ Dset, τ D ≠ 0)
    (hτ : ∀ D ∈ Dset, (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (F : List (K × (Fin r → ℤ))) (hF : ∀ p ∈ F, p.1 ≠ 0 ∧ (single p.2 p.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (c : K) (m : Fin r → ℤ) (hc : c ≠ 0) (hm : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hsq : (⟨single m c ^ 2, R.pow_mem hm 2⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R F) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ F}) := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal at hsq
  rw [Submodule.mem_span_set'] at hsq
  refine hsq.elim fun n hn => hn.elim fun a ha => ha.elim fun g hg => ?_
  have hp0 : ∀ j, ∃ p ∈ F, (((g j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = single p.2 p.1 ^ 2 := fun j => (g j).2
  choose p hpF hp using hp0
  let b : Fin n → K := fun j => (a j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (2 • m - 2 • (p j).2)
  have hcoef : c ^ 2 = ∑ j, b j * (p j).1 ^ 2 := by
    have h1 := congrArg (fun y : R => (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (2 • m)) hg
    simp only [AddSubmonoidClass.coe_finsetSum, coeff_sum, Finsupp.finsetSum_apply] at h1
    rw [single_pow, coeff_single, Finsupp.single_eq_same] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((a j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((g j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).coeff (2 • m) = _
    rw [hp j, single_pow, coeff_mul_single_apply, ← sub_eq_add_neg]
  let P : (Fin r → ℤ) → K := fun w => ∏ D, τ D ^ (-(w D))
  have hmD : ∀ D ∉ Dset, m D = 0 :=
    hwt _ hm m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single m c) (single_ne_zero.mpr hc)
  have hterm : ∀ j, ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R,
      (single 0 (b j * (p j).1 ^ 2 * P m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (p j).1 (p j).2 := by
    intro j
    by_cases hb : b j = 0
    · refine ⟨0, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R).zero_mem, ?_⟩
      rw [hb, zero_mul, zero_mul, single_zero, zero_mul]
    · have hwR : (single (2 • m - 2 • (p j).2) (b j) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hR _ (a j).2 _
      have hpD : ∀ D ∉ Dset, (p j).2 D = 0 :=
        hwt _ (hF _ (hpF j)).2 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _) (single_ne_zero.mpr (hF _ (hpF j)).1)
      have hw0 : ∀ D ∉ Dset, (m - (p j).2) D = 0 := by
        intro D hD
        have h2 := hwt _ hwR _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _) (single_ne_zero.mpr hb) D hD
        rw [← smul_sub, Pi.smul_apply, two_nsmul] at h2
        omega
      refine ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_mul_prod_mem_degreeZeroPart hτ (m - (p j).2) hw0 (b j) (by rwa [smul_sub]), ?_⟩
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
      rw [single_mul_single, zero_add]
      congr 1
      have hP : P m = P (m - (p j).2) * P (p j).2 := by
        simp only [P]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun D _ => ?_
        by_cases hD : D ∈ Dset
        · rw [← zpow_add₀ (hτ0 D hD)]
          congr 1
          simp only [Pi.sub_apply]
          ring
        · rw [hmD D hD, hpD D hD, Pi.sub_apply, hmD D hD, hpD D hD]
          simp
      rw [hP]
      simp only [P]
      ring
  choose z hz hzeq using hterm
  have hsum : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m = ∑ j, (single 0 (b j * (p j).1 ^ 2 * P m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
    rw [hcoef, Finset.sum_mul]
    exact map_sum (singleAddHom (0 : Fin r → ℤ)) _ _
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hzeq j]
  have hs := Submodule.smul_mem (Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ F}))
    (⟨z j, hz j⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) (Submodule.subset_span ⟨p j, hpF j, rfl⟩)
  rw [Subalgebra.smul_def] at hs
  exact hs

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormSpan
