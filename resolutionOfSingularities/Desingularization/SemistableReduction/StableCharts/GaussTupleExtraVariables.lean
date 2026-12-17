import Desingularization.SemistableReduction.StableCharts.TranscendenceDegreeFinite
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem isGaussTuple_append_extraVariables [CompleteSpace Ω] (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (d : Fin X.e → Ω)
    (hd : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1) :
    IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append Y.c d) 1 := by
  have h1 := isGaussTuple_comp_injective (isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y hga) (Fin.natAdd_injective X.e N)
  have hc : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val Y.c 1 := by
    convert h1 using 1 <;> funext i <;> simp
  have hle : Y.Q.fieldRange ⊔ adjoin k (range Y.c) ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right (le_trans ?_ le_sup_left)
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm := PushedEmbedding.mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.natAdd 1 (Fin.natAdd X.e i))
    rwa [Fin.append_right, Fin.append_right] at hm
  have h2 := isGaussTuple_append hc (isGaussTuple_of_le hle hd)
  rwa [DominatingCharts.fin_append_one] at h2

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
