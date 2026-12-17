import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem prod_one_add_X_comp_pow_ne_zero {L : Type u} [Field L] {σ τ : Type} [Fintype τ] (e : τ → σ) (F : τ → ℕ) :
    (∏ b, (1 + X (e b) : MvPowerSeries σ L) ^ F b) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro b _
  refine pow_ne_zero _ (fun h => ?_)
  have hc := congrArg constantCoeff h
  simp at hc

theorem adjoin_iUnion_component_eq_top {j : ℕ} (G : TorusGrading vk K j) : IntermediateField.adjoin k (⋃ l, (G.pc l : Set K)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac x
  have hS : ∀ y ∈ ⨆ l, G.pc l, y ∈ IntermediateField.adjoin k (⋃ l, (G.pc l : Set K)) := by
    intro y hy
    refine Submodule.iSup_induction (fun l => G.pc l) (motive := fun y => y ∈ IntermediateField.adjoin k
      (⋃ l, (G.pc l : Set K))) hy (fun l y hy => ?_) (zero_mem _) (fun _ _ h1 h2 => add_mem h1 h2)
    exact IntermediateField.subset_adjoin k _ (Set.mem_iUnion.2 ⟨l, hy⟩)
  exact div_mem (hS a ha) (hS b hb)

variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j)
  (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation vk K) (tor' : LocalPresentation vk K')

theorem expansion_map_of_mem_component (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    tor'.τ (i f) = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ f)) := by
  have hif : i f ∈ G'.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) := by
    have hmem : i f ∈ (G'.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) : Set K') := by
      rw [hpc]; exact ⟨f, hf, by simp⟩
    exact hmem
  have h1 := hτ' _ _ hif
  have h2 := congrArg (fun F => rename (baseVarEmbedding σ hN hN') (MvPowerSeries.map (i : K →+* K') F)) (hτ l f hf)
  simp only [map_mul] at h2
  have e3 := rename_baseVarEmbedding_prod_one_add_X_pow (R := K') σ hN hN' (fun m => (-l m).toNat)
  have e4 := rename_baseVarEmbedding_prod_one_add_X_pow (R := K') σ hN hN' (fun m => (l m).toNat)
  beta_reduce at e3 e4
  rw [map_prod_one_add_X_pow, map_prod_one_add_X_pow, e3, e4, map_C, rename_C] at h2
  have e1 := prod_one_add_X_pow_eq_mul_cubeVarEquiv (R := K') σ hN' (fun s => (-Sum.elim l (0 : ι → ℤ) s).toNat)
  have e2 := prod_one_add_X_pow_eq_mul_cubeVarEquiv (R := K') σ hN' (fun s => (Sum.elim l (0 : ι → ℤ) s).toNat)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero,
    Finset.prod_const_one, mul_one] at e1 e2
  rw [e1, e2] at h1
  rw [mapCoeffs_eq_map]
  exact mul_right_cancel₀ (prod_one_add_X_comp_pow_ne_zero _ _) (h1.trans h2.symm)

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
