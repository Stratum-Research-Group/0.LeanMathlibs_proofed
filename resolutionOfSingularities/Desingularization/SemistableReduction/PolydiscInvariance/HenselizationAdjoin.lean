import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormUnitCoeff
import Desingularization.SemistableReduction.StableCharts.GaussProductChart
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.NormValuation
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
universe u
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nonempty_henselizationSubalgebra_sup_adjoin [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (L : IntermediateField k Ω) (C' : MonomialChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) (hG : IsGaussTuple (normValuation Ω) L.val a 1) :
    Nonempty (HenselizationSubalgebra (normValuation Ω) (C'.R ⊔ Algebra.adjoin k (Set.range a))) := by
  obtain ⟨D, hD, -⟩ := FormalFlows.existsGaussProductChart (Charts.TrivialOnBase.chartExtendsTranscendentalResidue_of_isTrivialOnBase hw) (Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) (Charts.TrivialOnBase.residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw)
    L C' N a hG
  exact nonempty_henselizationSubalgebra (FormalFlows.chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw)) D hD

variable {B : Subalgebra k Ω}

theorem zpow_mem_of_inv_mem (S : Subalgebra k Ω) {y : Ω} (hy : y ∈ S) (hy' : y⁻¹ ∈ S) (n : ℤ) : y ^ n ∈ S := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hy n
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hy' _

theorem inv_mem_of_norm_eq_one (H : HenselizationSubalgebra (normValuation Ω) B) {y : Ω} (hy : y ∈ H.S) (h1 : ‖y‖ = 1) : y⁻¹ ∈ H.S :=
  H.inv y hy (LocalHenselianPoint.normValuation_eq_one_iff.2 h1)

theorem mul_inv_mem_of_isMonomial (H : HenselizationSubalgebra (normValuation Ω) B) (g : Ω ≃ₐ[k] Ω) (hgn : ∀ z, ‖g z‖ = ‖z‖)
    (hgS : ∀ z ∈ H.S, g z ∈ H.S) {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (hCS : C'.R ≤ H.S)
    (hx : ∀ i, g (C'.x i) / C'.x i ∈ H.S) {z : Ω} (hz : C'.IsMonomial z) : g z * z⁻¹ ∈ H.S := by
  obtain ⟨e, he, he1, α, rfl⟩ := hz
  have hq : ∀ i, (g (C'.x i) / C'.x i) ^ α i ∈ H.S := fun i => by
    refine zpow_mem_of_inv_mem _ (hx i) ?_ _
    by_cases h0 : C'.x i = 0
    · rw [h0, div_zero, inv_zero]
      exact zero_mem _
    · refine inv_mem_of_norm_eq_one H (hx i) ?_
      rw [norm_div, hgn, div_self (norm_ne_zero_iff.2 h0)]
  have he' : ‖e‖ = 1 := by
    have := LocalHenselianPoint.normValuation_eq_one_iff.1 he1
    exact this
  have hp : ∏ i, (g (C'.x i) / C'.x i) ^ α i = (∏ i, g (C'.x i) ^ α i) * (∏ i, C'.x i ^ α i)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_zpow, div_eq_mul_inv]
  have hid : g (e * ∏ i, C'.x i ^ α i) * (e * ∏ i, C'.x i ^ α i)⁻¹ =
      (g e * e⁻¹) * ∏ i, (g (C'.x i) / C'.x i) ^ α i := by
    rw [map_mul, map_prod]
    simp only [map_zpow₀]
    rw [hp, mul_inv]
    ring
  rw [hid]
  exact mul_mem (mul_mem (hgS _ (hCS he)) (inv_mem_of_norm_eq_one H (hCS he) he'))
    (prod_mem fun i _ => hq i)

end Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
