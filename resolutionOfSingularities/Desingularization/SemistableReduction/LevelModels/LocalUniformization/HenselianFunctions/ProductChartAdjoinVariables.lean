import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartOfGaussTuple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem adjoinParams_variables (Z : LaterGaussExtension Y) : adjoinParams K (allVars Z) = adjoinParams (adjoinParams K ![Y.u]) Z.b := by
  classical
  rw [adjoinParams_eq_sup_adjoin_variables, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem normValuation_secondScale_div_distinguishedVar_le_one (Y : PushedValuationData X) : normValuation Ω (((X.ν₂ : K) : Ω) / Y.u) ≤ 1 := by
  rw [map_div₀, normValuation_distinguishedVar]
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have hru := Y.ru_pos
  have hw : normValuation Ω ((X.ν₂ : K) : Ω) = ‖((X.ν₂ : K) : Ω)‖₊ := rfl
  rw [hw, div_le_one hru]
  exact (lt_of_mul_lt_mul_left (h1.trans_lt h2) bot_le).le

theorem exists_productChart : ExistsProductChart (X := X) (Y := Y) := by
  intro Z hB hc hΩ hk A₂ hA₂ hC₂
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  have hPM : ExistsProductChartOfGaussTuple k Ω := existsProductChartOfGaussTuple hw
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ∧
      (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i < 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨Y.ru_pos, Y.ru_lt⟩
    · simp only [Fin.cons_succ]
      exact Z.r_mem j
  obtain ⟨D, B, -, -, -, hDen, hRle, hMx, hMz, -⟩ :=
    hPM K X.C₂ A₂ hA₂ hC₂ (Z.m + 1) (allVars Z) _ hr (isGaussTuple_variables Z)
  obtain ⟨D', hR', hM'⟩ := MonomialChartOfGaussTuple.exists_chart_of_eq_isMonomial_iff (adjoinParams_variables Z) D
  have hDen' := MonomialChartOfGaussTuple.hasMonomialDenominatorsOver_of_ring_eq hR' hM' hDen
  have hν : D'.IsMonomial (((X.ν₂ : K) : Ω) / Y.u) := by
    refine ValuationChart.IsMonomial.div ?_ ?_
    · exact (hM' _).2 (MonomialChartOfGaussTuple.isMonomial_of_le_of_isMonomial_boundaryCoord hRle hMx (X.h₂ true).mono)
    · have := (hM' _).2 (hMz 0)
      simpa [allVars] using this
  obtain ⟨C'', hLE, hSees, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsToricRefinement hw _ D' {((X.ν₂ : K) : Ω) / Y.u}
    (fun ψ hψ => by rw [Finset.mem_singleton.1 hψ]; exact hν) 0 zero_lt_one
  obtain ⟨B'', hB'', hR''⟩ := C''.exists_isAffineModel_eq_centerSubalgebra
  refine ⟨C'', B'', hB'', by rw [hR'']; rfl, hDen'.trans_isRefinedBy hLE, fun i => hLE.isMonomial ?_,
    fun i => hLE.isMonomial ?_,
    (hSees _ (Finset.mem_singleton_self _)).2.1 (normValuation_secondScale_div_distinguishedVar_le_one Y), (hR' ▸ hRle).trans hLE.ring_le⟩
  · exact (hM' _).2 (hMx i)
  · exact (hM' _).2 (hMz i)

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
