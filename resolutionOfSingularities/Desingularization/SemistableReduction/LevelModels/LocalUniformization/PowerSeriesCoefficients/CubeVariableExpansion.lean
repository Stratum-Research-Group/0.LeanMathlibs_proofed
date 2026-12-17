import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeComponentExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j)
  (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation vk K) (tor' : LocalPresentation vk K')

theorem expansion_map_eq_rename_mapCoeffs (hB : PowerSeriesExtensionProperties vk) (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (x : K) :
    tor'.τ (i x) = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ x)) := by
  have : IsDomain (MvPowerSeries (Fin tor'.N) K') := NoZeroDivisors.to_isDomain _
  let Ψ : K →ₐ[k] MvPowerSeries (Fin tor'.N) K' :=
    ((rename (baseVarEmbedding σ hN hN') : MvPowerSeries (Fin tor.N) K' →ₐ[K'] _).restrictScalars k).comp
      ((MvPowerSeries.mapAlgHom i).comp tor.τ)
  have hΨ : ∀ y, Ψ y = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ y)) := by
    intro y; rw [mapCoeffs_eq_map]; rfl
  have key : tor'.τ.comp i = Ψ := by
    refine hB.hom_ext _ _ _ (adjoin_iUnion_component_eq_top G) ?_
    intro f hf
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
    rw [AlgHom.comp_apply, hΨ, expansion_map_of_mem_component i v G G' σ tor tor' hpc hN hN' hτ hτ' l f hl]
  rw [← hΨ, ← key, AlgHom.comp_apply]

theorem expansion_cubeVariable (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN' : tor'.N = j')
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (a : ι) :
    tor'.τ (v a) = C (v a) * (1 + X ((cubeVarEquiv σ hN').symm (Sum.inr a))) := by
  classical
  have hva : v a ∈ G'.pc (fun b => Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) (σ b)) := by
    have : v a ∈ (G'.pc (fun b => Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) (σ b)) : Set K') := by
      rw [hpc]
      refine ⟨1, G.one, ?_⟩
      rw [map_one, one_mul, Fintype.prod_eq_single a]
      · simp
      · intro b hb; simp [Pi.single_apply, hb]
    exact this
  have h1 := hτ' _ _ hva
  have e1 := prod_one_add_X_pow_eq_mul_cubeVarEquiv (R := K') σ hN' (fun s => (-Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) s).toNat)
  have e2 := prod_one_add_X_pow_eq_mul_cubeVarEquiv (R := K') σ hN' (fun s => (Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) s).toNat)
  beta_reduce at e1 e2
  rw [e1, e2] at h1
  have p1 : ∀ b : ι, (-((Pi.single a 1 : ι → ℤ) b)).toNat = 0 := by
    intro b; by_cases hb : b = a
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  have p2 : (∏ b : ι, (1 + X ((cubeVarEquiv σ hN').symm (Sum.inr b)) : MvPowerSeries (Fin tor'.N) K') ^
      ((Pi.single a 1 : ι → ℤ) b).toNat) = 1 + X ((cubeVarEquiv σ hN').symm (Sum.inr a)) := by
    rw [Fintype.prod_eq_single a]
    · simp
    · intro b hb; simp [Pi.single_apply, hb]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero,
    Finset.prod_const_one, one_mul, p1, mul_one, p2] at h1
  exact h1
end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
