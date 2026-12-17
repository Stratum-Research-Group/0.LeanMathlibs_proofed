import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartTransportAlongEq
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isStableAt_of_isTorusAction_of_exists (hTorStab : TorusStability k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {N : ℕ} {a : Fin N → Ω} (C : ValuationChart (normValuation Ω) (adjoinTuple L b))
    (hCG : C.IsCenterOfFiniteType κg) (hL : IsSmallFiniteTypeOverGround κg L) (hN : 0 < N) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1)
    (htor : ∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple L b) a, Φ.IsTorusAction L b i ∧ IsStableAt κg C a Φ.g) :
    ∀ (Φ : AutomorphismFamily κg (adjoinTuple L b) a) i, Φ.IsTorusAction L b i → IsStableAt κg C a Φ.g := by
  rintro Φ i ⟨l, hLf, hb⟩
  refine hTorStab κg hB L m b N a C hCG hL hN ha htor Φ.g ⟨Φ.iso, Φ.apply_param_eq, hLf, ?_⟩ ?_
  · rintro _ ⟨j, rfl⟩
    rw [hb j]
    split_ifs
    · exact Or.inr ⟨l, rfl⟩
    · exact Or.inl rfl
  · intro f hf
    rw [← Φ.hens_eq]
    exact ⟨f, hf, rfl⟩

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
