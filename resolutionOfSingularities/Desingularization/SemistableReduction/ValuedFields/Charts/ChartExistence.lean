import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueFieldExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem exists_chart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω]
    (hw : type_of% (let x : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ _ := _;
      let _ := le_trdeg_residueField x; x))
    (hA : IsAbhyankar k Ω w) (hS : HasSeparatingCoordinate k Ω w) : ExistsEtaleSemistableChart k Ω w := by
  intro K B r c s π x0 x y W hB hπ hπlt hprod hx0 hx hy hW hmax hxv hWr hr hs hdim
  obtain ⟨s', W', hW'c, hW'i, hW'sep, hW'max⟩ := hS B hB.1 hB.2.1
  have hK := hB.essFiniteType
  have hctrK : center w B ≤ K.toSubalgebra.restrictScalars (valuationRing k w) := center_le_field hB.le
  have h1 : s ≤ s' := hW'max s W hW hWr
  have h2 : s' ≤ residueTranscendenceDegree k (restrict w K) :=
    le_trdeg_residueField hw hA hK (fun l => hctrK (hW'c l)) hW'i
  have hss : s' = s := by omega
  refine ⟨MonomialChart.mk r c s' π x0 x y W' (center w B) ⟨B, hB, rfl⟩ hπ hπlt hprod hx0 hx hy hW'c ?_ hxv
    hW'i hW'sep hr (by rw [hss]; exact hs) (by rw [hss]; exact hdim), rfl, ?_, ⟨rfl, rfl⟩⟩
  · intro f hf hf1
    obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hmax f hf hf1
    refine ⟨ϖ, a₀, a (.inl ()), fun i => a (.inr (.inl i)), fun j => a (.inr (.inr j)), hϖ, ha₀,
      ha _, fun i => ha _, fun j => ha _, ?_⟩
    simp [initialGenerators, Fintype.sum_sum_type, add_assoc]
  · exact ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
