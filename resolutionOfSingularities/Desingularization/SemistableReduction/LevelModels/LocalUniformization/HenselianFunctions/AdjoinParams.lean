import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTorusHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace GaussTorus
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_append_left {F : IntermediateField k Ω} {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    {r : Fin N → ℝ≥0} {r' : Fin M → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val (Fin.append a c) (Fin.append r r')) : IsGaussTuple (normValuation Ω) F.val a r := by
  refine ⟨fun i => by simpa using hG.1 (Fin.castAdd M i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename (Fin.castAdd M) p) (d.mapDomain (Fin.castAdd M))
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective _ _),
    MvPolynomial.eval₂_rename] at h
  have e : (Fin.append a c ∘ Fin.castAdd M) = a := by
    funext i
    simp
  rw [e] at h
  have h1 : ∀ i : Fin M, (d.mapDomain (Fin.castAdd M)) (Fin.natAdd N i) = 0 := fun i =>
    Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
  have hp : ∏ i, (Fin.append r r') i ^ (d.mapDomain (Fin.castAdd M)) i = ∏ i, r i ^ d i := by
    rw [Fin.prod_univ_add]
    simp [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective _ _), h1]
  rwa [hp] at h

end GaussTorus
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
