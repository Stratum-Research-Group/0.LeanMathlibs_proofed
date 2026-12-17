import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartOfEquality
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem stableAt_of_isTorus (hTorStab : StableAtOfTorusComposite k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω)
    {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {N : ℕ} {a : Fin N → Ω} (C : MonomialChart (normValuation Ω) (adjoinTuple L b))
    (hN : 0 < N) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1)
    (htor : ∀ i, ∃ Φ : IsometricFamily (adjoinTuple L b) a, Φ.IsTorus L b i ∧ StableAt C a Φ.g) :
    ∀ (Φ : IsometricFamily (adjoinTuple L b) a) i, Φ.IsTorus L b i → StableAt C a Φ.g := by
  rintro Φ i ⟨l, hL, hb⟩
  refine hTorStab hB L m b N a C hN ha htor Φ.g ⟨Φ.iso, Φ.apply_param, hL, ?_⟩ ?_
  · rintro _ ⟨j, rfl⟩
    rw [hb j]
    split_ifs
    · exact Or.inr ⟨l, rfl⟩
    · exact Or.inl rfl
  · intro f hf
    rw [← Φ.hens_eq]
    exact ⟨f, hf, rfl⟩

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
