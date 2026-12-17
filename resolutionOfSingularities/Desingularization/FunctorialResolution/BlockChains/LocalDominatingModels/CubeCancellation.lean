import Desingularization.SemistableReduction.LocalDominatingModels.CubeCancellation
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CubeLifts
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CubeOfEmpty
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes.IsCubeOfComp
universe u

namespace IsCubeOfComp
variable {k : Type u} [Field k] {A B C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.exists_equiv_mul_prod_mem_component (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a)))) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N')
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∃ σ : Fin C.j ≃ Fin B.j ⊕ κ, ∀ l (e' : κ → ℤ) f, f ∈ B.F.G.pc l →
      h f * ∏ b, (fun b => v' (e (Sum.inr b))) b ^ e' b ∈ C.F.G.pc (fun c => Sum.elim l e' (σ c)) := by
  obtain ⟨σ₁, hw1⟩ := hb.wt
  obtain ⟨σ₂, hw2⟩ := hc.wt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hb.indep.ne_zero a
  refine ⟨σ₂.trans ((Equiv.sumCongr (Equiv.refl _) e.symm).trans ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr σ₁.symm (Equiv.refl κ)))), fun l e' f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_mem_component_eq_mul_varMonomial hv0 hb.gen hw1 l f hf
  set E : ι' → ℤ := fun a' => Sum.elim (cubeExponents σ₁ l) e' (e.symm a') with hE
  have hprod : h (i g * varMonomial σ₁ v l) * ∏ b, v' (e (Sum.inr b)) ^ e' b = (h.comp i) g * ∏ a', v' a' ^ E a' := by
    rw [map_mul, varMonomial, map_prod, ← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp [hE, map_zpow₀, hv, mul_assoc]
  simp only
  rw [hprod]
  have := hw2 (baseExponents σ₁ l) E g hg
  convert this using 2
  funext c
  rcases hc2 : σ₂ c with x | a'
  · simp [hc2, baseExponents]
  · obtain ⟨d, rfl⟩ := e.surjective a'
    cases d <;> simp [hc2, hE, cubeExponents]
end IsCubeOfComp

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isCubeOfComp_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp k := by
  intro A B C i h ι κ ι' _ _ _ e v v' N' hb hc hv
  exact ⟨fun a => hc.pos _, algebraicIndependent_of_comp hv hb.gen hc.indep, adjoin_range_eq_top_of_comp hv hc.gen, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.variety_eq_cubeExtensionSpace_of_isCube_comp L hb hc hv,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.boundaryIdeal_eq_pullAlong_of_isCube_comp L hb hc hv, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.exists_equiv_mul_prod_mem_component hb hc hv, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.lifts_of_isCube_comp L hb hc hv⟩
end Desingularization.SemistableReduction.Cubes
