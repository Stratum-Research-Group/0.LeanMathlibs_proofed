import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ZeroPartDegrees
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := iInf_le _ D

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.projection_eq_self_of_weightZero {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 f = f := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_of_weightZero D hf

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.rootFactorization_zeroPart {Dset : Finset (Fin r)} (hD : D ∈ Dset) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) (Dset.erase D) := by
  intro f hf lam hl
  have hfR := ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R f).1 hf).1
  have hfW := ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R f).1 hf).2
  by_cases hf0 : f = 0
  · refine ⟨1, Subalgebra.one_mem _, 1, Subalgebra.one_mem _, 0, Subalgebra.zero_mem _, mul_one 1,
      ⟨0, ?_⟩, Subalgebra.zero_mem _, by rw [hf0, mul_zero]⟩
    rw [one_def]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _
  have hlD : lam D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.degree_eq_zero_of_mem_weightZero hfW hl hf0
  obtain ⟨v, hv, v', hv', g, hg, hvv, ⟨μ, hμ⟩, hgW, hfe⟩ := hroot f hfR lam hl
  rw [← Finset.mul_prod_erase Dset _ hD, hlD] at hfe
  simp only [Int.zero_emod, Int.toNat_zero, pow_zero, one_mul] at hfe
  set Pr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := ∏ x ∈ Dset.erase D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ Int.toNat (lam x % 2) with hPr
  have hPrW : Pr ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := Subalgebra.prod_mem _ fun x hx =>
    Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.coordinate_mem_weightZero (k := k) (Finset.ne_of_mem_erase hx)) _
  have hgW0 : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D hgW
  have hvW : v ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
    have e : f = (Pr * g) * v := by rw [hfe]; ring
    have hPg : Pr * g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := Subalgebra.mul_mem _ hPrW hgW0
    have e2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.projection_eq_self_of_weightZero hfW
    rw [e, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mul_weightZero D hPg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_homogeneous D 0 hμ] at e2
    by_cases hμD : μ D = 0
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D hμ hμD
    · rw [if_neg hμD, mul_zero] at e2
      exact absurd (e.trans e2.symm) hf0
  have hv0 : v ≠ 0 := by
    intro h; apply hf0; rw [hfe, h, mul_zero, zero_mul]
  have hv'W : v' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hμ
    have hcv : v.coeff μ ≠ 0 := by intro h; rw [h, single_zero] at hμ; exact hv0 hμ
    have hinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (v.coeff μ) μ * v = 1 := by
      have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (v.coeff μ) μ * single μ (v.coeff μ) = 1 := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, neg_add_cancel, inv_mul_cancel₀ hcv]; rfl
      rw [← hμ] at h1; exact h1
    have : v' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (v.coeff μ) μ := by
      calc v' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (v.coeff μ) μ * v * v' := by rw [hinv, one_mul]
        _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (v.coeff μ) μ := by rw [mul_assoc, hvv, mul_one]
    rw [this]
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _) ?_
    have := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff D v).1 hvW μ (by rw [Finsupp.mem_support_iff]; exact hcv)
    simp [this]
  refine ⟨v, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_zeroPart_piInverted ht hc hπ hv hvW, v', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_zeroPart_piInverted ht hc hπ hv' hv'W, g, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_zeroPart_piInverted ht hc hπ hg hgW0, hvv,
    ⟨μ, hμ⟩, hgW, ?_⟩
  rw [hfe]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
