import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParityFactorization
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_hasParityFactorization : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartHasParityFactorization.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D _hD hI c n hc hg _hgt f hf lam hl
  have hcπ : cπ ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset := hI.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hg hf
  have ha : f * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) ∈ R := by
    rw [two_mul, pow_add, ← mul_assoc]; exact R.mul_mem hN (R.pow_mem hg _)
  have hla := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.homogeneous_mul_pow (c := c) (m := n) hl (2 * N)
  obtain ⟨v, hv, v', hv', w, hw, hvv, hvh, hwW, hae⟩ := hRoot _ ha _ hla
  have hpar : ∀ E, Int.toNat ((lam + ((2 * N : ℕ) : ℤ) • n) E % 2) = Int.toNat (lam E % 2) := by
    intro E
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [show (2 : ℤ) * N * n E = 2 * (N * n E) by ring]
    exact Int.add_mul_emod_self_left _ _ _
  rw [Finset.prod_congr rfl (fun E _ => by rw [hpar E])] at hae
  refine ⟨v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (2 * N), Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.piInverted_le_piInverted hcπ hc hg hv)
      (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_generator_mem_piInverted hcπ hc (hI.2.2.2.2.2.2.2.2.1)) _),
    v' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N), Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.piInverted_le_piInverted hcπ hc hg hv')
      (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg)) _),
    w, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.piInverted_le_piInverted hcπ hc hg hw, ?_, ?_, hwW, ?_⟩
  · calc v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (2 * N) * (v' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N))
        = v * v' * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ^ (2 * N) := by ring
      _ = 1 := by rw [hvv, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_pow, one_mul]
  · refine hvh.elim fun m hm => ⟨m + (2 * N) • (-n), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single _ _)
  · calc f = f * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ^ (2 * N) := by
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_pow, mul_one]
      _ = (f * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (2 * N) := by ring
      _ = _ := by rw [hae]; ring

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParityFactorization
