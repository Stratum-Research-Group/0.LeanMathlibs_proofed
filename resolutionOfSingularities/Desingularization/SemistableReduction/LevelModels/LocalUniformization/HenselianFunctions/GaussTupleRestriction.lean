import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsMonomials
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_eq_aeval_div_of_mem_adjoinParams {F : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω) {f : Ω} (hf : f ∈ adjoinParams F b) :
    ∃ r s : MvPolynomial (Fin m) F, f = aeval b r / aeval b s := by
  rw [adjoinParams, ← restrictScalars_adjoin_eq_sup] at hf
  obtain ⟨r, hr, s, hs, rfl⟩ := (mem_adjoin_iff_div (F := F)).1 hf
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨r', rfl⟩ := hr
  obtain ⟨s', rfl⟩ := hs
  exact ⟨r', s', rfl⟩

theorem isGaussTuple_of_le {F F' : IntermediateField k Ω} (h : F' ≤ F) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val a r) : IsGaussTuple (normValuation Ω) F'.val a r := by
  refine ⟨hG.1, fun p d => ?_⟩
  have h2 := hG.2 (MvPolynomial.map (inclusion h).toRingHom p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
  exact h2

theorem isGaussTuple_of_append {F : IntermediateField k Ω} {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    (hG : IsGaussTuple (normValuation Ω) F.val (Fin.append a c) 1) : IsGaussTuple (normValuation Ω) F.val a 1 := by
  refine ⟨fun i => by simpa using hG.1 (Fin.castAdd M i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename (Fin.castAdd M) p) (d.mapDomain (Fin.castAdd M))
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective _ _), MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  have e : (Fin.append a c ∘ Fin.castAdd M) = a := by funext i; simp
  rwa [e] at h

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
