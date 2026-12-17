import Desingularization.SemistableReduction.StableCharts.IsometricExtensionOfGaussTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem pointLevel_subset_of_le (X : ChartTowerData p K a FF ℓA) {m l : ℕ} (h : l ≤ m) : X.Lev m ⊆ X.Lev l := by
  induction m with
  | zero => rw [Nat.le_zero.1 h]
  | succ m ih =>
    rcases Nat.lt_or_ge l (m + 1) with hl | hl
    · exact (X.lev_anti m).trans (ih (Nat.lt_succ_iff.1 hl))
    · rw [le_antisymm h hl]

theorem nnnorm_normalizedParameter_eq_inv_parameterNorm (Y : PushedEmbedding X) (i : Fin X.e) : ‖normalizedParameter Y i‖₊ = Y.ru⁻¹ := by
  obtain ⟨hu, hs, -⟩ := nnnorm_pushedEmbedding_variables Y
  simp [normalizedParameter, nnnorm_div, hu, hs i]

theorem nnnorm_normalizedParameter_le_radius (Y : PushedEmbedding X) (i : Fin X.e) : ‖normalizedParameter Y i‖₊ ≤ X.ρ := by
  rw [nnnorm_normalizedParameter_eq_inv_parameterNorm]
  have h := Y.ru_gt
  have hr := Y.ru_pos
  rw [inv_le_iff_one_le_mul₀' hr]
  rw [mul_comm]
  exact h.le

theorem norm_secondNormalizer_mul_normalizedParameter_le_one (Y : PushedEmbedding X) (i : Fin X.e) : ‖((X.ν₂ : K) : Ω) * normalizedParameter Y i‖ ≤ 1 := by
  have h1 := X.ν_le.1
  have h2 : ‖((X.ν₂ : K) : Ω) * normalizedParameter Y i‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖((X.ν₂ : K) : Ω)‖₊ * ‖normalizedParameter Y i‖₊ ≤ ‖((X.ν₂ : K) : Ω)‖₊ * X.ρ :=
          mul_le_mul_of_nonneg_left (nnnorm_normalizedParameter_le_radius Y i) zero_le
      _ = X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := mul_comm _ _
      _ ≤ 1 := h1
  exact_mod_cast h2

theorem isAdmissible_maximalIdealMvPolynomial_evalPoint (X : ChartTowerData p K a FF ℓA) (σ : Fin X.e → Ω) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) σ) := by
  refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) (restrictPoint K.val (chartSubring X.C₂))
    (fun r => ⟨?_, fun hr => ?_⟩) σ hσ
  · exact norm_le_one_of_mem_localRing X.C₂ r.2
  · have : normValuation Ω ((r : K) : Ω) < 1 := hr
    rw [normValuation_apply] at this
    show ‖((r : K) : Ω)‖ < 1
    exact_mod_cast this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
