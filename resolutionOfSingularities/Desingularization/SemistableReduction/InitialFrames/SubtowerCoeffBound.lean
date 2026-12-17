import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.SemistableReduction.InitialFrames.UnitNormEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem norm_coeff_le_norm_eval_subtowerField_of_baseField [Fact p.Prime] [CharP k p] (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s)
    {m : ℕ} (y : Fin m → E.Q) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hK : ∀ G : MvPolynomial (Fin m) E.Q, (∀ I, G.coeff I ∈ L.K') →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖) :
    ∀ G : MvPolynomial (Fin m) E.Q, (∀ I, G.coeff I ∈ L.Kj) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖ := by
  classical
  intro G hG I
  by_cases hGI : G.coeff I = 0
  · rw [hGI, norm_zero]
    exact norm_nonneg _
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨d, e, b, hb, hspan, horth⟩ := L.rad
  have hK'Kj : L.K' ≤ L.Kj := by
    rw [L.Kj_eq]
    exact le_sup_left
  have happ := OrthonormalBasisNormOne.exists_norm_pow_pow_sub_lt_one_of_orthonormal_basis L.K' L.Kj b (fun i => (hb i).2) hspan horth
  have hne : G.support.Nonempty := ⟨I, MvPolynomial.mem_support_iff.mpr hGI⟩
  obtain ⟨J0, hJ0, hmax⟩ := G.support.exists_max_image (fun J => ‖G.coeff J‖) hne
  have hM : 0 < ‖G.coeff J0‖ := norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hJ0)
  have hle : ∀ J, ‖G.coeff J‖ ≤ ‖G.coeff J0‖ := by
    intro J
    by_cases hJ : J ∈ G.support
    · exact hmax J hJ
    · rw [MvPolynomial.notMem_support_iff.mp hJ, norm_zero]
      exact hM.le
  obtain ⟨c, hcK, hc⟩ := hv _ hM
  have h1 := OrthonormalBasisNormOne.one_le_norm_eval_of_norm_coeff_eq_one L.K' L.Kj e happ y hy hK (MvPolynomial.C c⁻¹ * G)
    (fun J => by
      rw [MvPolynomial.coeff_C_mul]
      exact L.Kj.mul_mem (hK'Kj (L.K'.inv_mem hcK)) (hG J))
    (fun J => by
      rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv, hc, inv_mul_le_iff₀ hM, mul_one]
      exact hle J) J0
    (by
      rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv, hc]
      exact inv_mul_cancel₀ hM.ne')
  rw [map_mul, MvPolynomial.eval_C, norm_mul, norm_inv, hc, le_inv_mul_iff₀ hM, mul_one] at h1
  exact (hle I).trans h1
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
