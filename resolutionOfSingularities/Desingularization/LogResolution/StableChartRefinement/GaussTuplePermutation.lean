import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.RationalSpecialization
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.GaussTupleHead
namespace Approximation
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem range_fin_append {N M : ℕ} (a : Fin N → Ω) (c : Fin M → Ω) :
    Set.range (Fin.append a c) = Set.range a ∪ Set.range c := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a c j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a c j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd M j, Fin.append_left a c j⟩
    · exact ⟨Fin.natAdd N j, Fin.append_right a c j⟩

theorem isGaussTuple_comp_perm {n : ℕ} {u : Fin n → Ω} (hG : IsGaussTuple w K.val u 1) (e : Fin n ≃ Fin n) :
    IsGaussTuple w K.val (u ∘ e) 1 := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective, MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

end Approximation
end Desingularization.LogResolution.PushedBall
