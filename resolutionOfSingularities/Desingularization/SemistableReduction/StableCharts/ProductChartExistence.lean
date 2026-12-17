import Desingularization.SemistableReduction.StableCharts.SpecializationChart
import Desingularization.SemistableReduction.StableCharts.GaussTupleVariables
import Desingularization.SemistableReduction.StableCharts.ProductChartOfGaussTuple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem adjoinTuple_variables (Z : LaterGaussExtension Y) : adjoinTuple K (parameterAndGaussVariables Z) = adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  classical
  rw [adjoinTuple_gaussVariables_eq_sup_adjoin_variables, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem normValuation_secondNormalizer_div_parameter_le_one (Y : PushedValuation X) : normValuation Ω (((X.ν₂ : K) : Ω) / Y.u) ≤ 1 := by
  rw [map_div₀, normValuation_parameter]
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have hru := Y.ru_pos
  have hw : normValuation Ω ((X.ν₂ : K) : Ω) = ‖((X.ν₂ : K) : Ω)‖₊ := rfl
  rw [hw, div_le_one hru]
  exact (lt_of_mul_lt_mul_left (h1.trans_lt h2) bot_le).le

theorem existsProductChart : ExistsProductChart (X := X) (Y := Y) := by
  intro Z hB hc hΩ hk A₂ hA₂ hC₂
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
    ext; simpa using hB.triv c hc0
  have hPM : ExistsProductChartGauss k Ω := existsProductChartGauss hw
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ∧
      (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i < 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨Y.ru_pos, Y.ru_lt⟩
    · simp only [Fin.cons_succ]
      exact Z.r_mem j
  obtain ⟨D, B, -, -, -, hDen, hRle, hMx, hMz, -⟩ :=
    hPM K X.C₂ A₂ hA₂ hC₂ (Z.m + 1) (parameterAndGaussVariables Z) _ hr (isGaussTuple_variables Z)
  obtain ⟨D', hR', hM'⟩ := MonomialChartAdjoinGauss.exists_monomialChart_isMonomial_iff_of_eq (adjoinTuple_variables Z) D
  have hDen' := MonomialChartAdjoinGauss.hasMonomialDenominatorsOver_of_isMonomial_iff hR' hM' hDen
  have hν : D'.IsMonomial (((X.ν₂ : K) : Ω) / Y.u) := by
    refine MonomialChart.IsMonomial.div ?_ ?_
    · exact (hM' _).2 (MonomialChartAdjoinGauss.isMonomial_of_localRing_le hRle hMx (X.h₂ true).mono)
    · have h0 := (hM' _).2 (hMz 0)
      simpa [parameterAndGaussVariables] using h0
  obtain ⟨C'', hLE, hSees, -, -, -, -, -⟩ := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsToricRefinement_of_isTrivialOnBase hw _ D'
    {((X.ν₂ : K) : Ω) / Y.u}
    (fun ψ hψ => by rw [Finset.mem_singleton.1 hψ]; exact hν)
  obtain ⟨B'', hB'', hR''⟩ := C''.exists_isAffineModel_localRing_eq
  refine ⟨C'', B'', hB'', by rw [hR'']; rfl, hDen'.of_isDominatedBy hLE, fun i => hLE.isMonomial ?_,
    fun i => hLE.isMonomial ?_, (hSees _ (Finset.mem_singleton_self _)).2.1 (normValuation_secondNormalizer_div_parameter_le_one Y),
    (hR' ▸ hRle).trans hLE.localRing_le⟩
  · exact (hM' _).2 (hMx i)
  · exact (hM' _).2 (hMz i)

end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
