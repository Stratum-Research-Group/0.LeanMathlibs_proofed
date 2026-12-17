import LargeCharacteristic.SaturatedField
import LargeCharacteristic.Foundations.SeparablePoint
import LargeCharacteristic.Foundations.SeparableTensor
import LargeCharacteristic.Foundations.Ultraproduct
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Foundations.ValuationConjugate
import LargeCharacteristic.Foundations.ValuationInitialForm
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.FiniteAlgebraDVR
import LargeCharacteristic.Foundations.FiniteAlgebraProduct
import LargeCharacteristic.Foundations.WeightedReesRing
import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.Foundations.PBasisFiniteType
import LargeCharacteristic.Foundations.FormalFibre
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic

universe u

theorem exists_isPSeparable_isSaturatedField {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] :
    ∃ (Ω : Type u) (_ : Field Ω), CharP Ω p ∧ ∃ j : k →+* Ω, IsPSeparable p j ∧ IsSaturatedField Ω := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let K : ℕ → Type u := fun _ => SeparableClosure k
  let j : k →+* Ultraproduct U K :=
    (Ultraproduct.diag U (SeparableClosure k)).comp (algebraMap k (SeparableClosure k))
  refine ⟨Ultraproduct U K, inferInstance, charP_of_injective_ringHom j.injective p, j, ?_, ?_⟩
  · exact IsPSeparable.comp (isPSeparable_algebraMap_separableClosure k)
      (ultraproduct_diag_isPSeparable U (SeparableClosure k))
  · exact ⟨ultraproduct_isSepClosed (Filter.Eventually.of_forall fun _ => inferInstance),
      fun S hS hfin => ultraproduct_exists_common_zero U Filter.hyperfilter_le_cofinite S hS hfin⟩

theorem Gauge.costSet_biUnion_not_strictMono {N : ℕ} (g : Gauge N) (μ₀ : ℕ) :
    ¬ ∃ a : ℕ → ℝ, StrictMono a ∧ ∀ i, a i ∈ ⋃ μ ∈ Set.Iic μ₀, g.costSet μ := by
  rintro ⟨a, ha, hmem⟩
  refine g.costSet_not_strictMono μ₀ ⟨a, ha, fun i => ?_⟩
  obtain ⟨μ, hμ, hx⟩ := Set.mem_iUnion₂.mp (hmem i)
  exact g.costSet_mono hμ hx

end LargeCharacteristic

end
