import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialSubringQuotients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeReflexivity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
universe u

namespace IsCubeOfComp
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {A B C : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem exists_equiv_mul_prod_pow_mem_component (hb : IsCube A B i v (fun a => N' (e (Sum.inl a)))) (hc : IsCube A C (h.comp i) v' N')
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∃ σ : Fin C.j ≃ Fin B.j ⊕ κ, ∀ l (e' : κ → ℤ) f, f ∈ B.F.G.pc l →
      h f * ∏ b, (fun b => v' (e (Sum.inr b))) b ^ e' b ∈ C.F.G.pc (fun c => Sum.elim l e' (σ c)) := by
  obtain ⟨σ₁, hw1⟩ := hb.wt
  obtain ⟨σ₂, hw2⟩ := hc.wt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hb.indep.ne_zero a
  refine ⟨σ₂.trans ((Equiv.sumCongr (Equiv.refl _) e.symm).trans ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr σ₁.symm (Equiv.refl κ)))), fun l e' f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_mem_component_eq_mul_variableMonomial hv0 hb.gen hw1 l f hf
  set E : ι' → ℤ := fun a' => Sum.elim (adjoinedVariableExponents σ₁ l) e' (e.symm a') with hE
  have hprod : h (i g * variableMonomial σ₁ v l) * ∏ b, v' (e (Sum.inr b)) ^ e' b = (h.comp i) g * ∏ a', v' a' ^ E a' := by
    rw [map_mul, variableMonomial, map_prod, ← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp [hE, map_zpow₀, hv, mul_assoc]
  simp only
  rw [hprod]
  have := hw2 (baseExponents σ₁ l) E g hg
  convert this using 2
  funext c
  rcases hc2 : σ₂ c with x | a'
  · simp [hc2, baseExponents]
  · obtain ⟨d, rfl⟩ := e.surjective a'
    cases d <;> simp [hc2, hE, adjoinedVariableExponents]
end IsCubeOfComp

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isCubeOfComp_of_familyLemmas (L : AlgebraicLemmas vk) (_FC : FamilyLemmas vk) : IsCubeOfComp vk := by
  intro A B C i h ι κ ι' _ _ _ e v v' N' hb hc hv
  exact ⟨fun a => hc.pos _, algebraicIndependent_remaining_of_comp hv hb.gen hc.indep, adjoin_remaining_eq_top_of_comp hv hc.gen, variety_eq_cubeModelSpace L hb hc hv,
    boundaryIdeal_eq_pullbackIdeal L hb hc hv, exists_equiv_mul_prod_pow_mem_component hb hc hv, lifts_of_isCube L hb hc hv⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
