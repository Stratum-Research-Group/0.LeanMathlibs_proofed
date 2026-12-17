import Desingularization.SemistableReduction.CubeCharts.HomogeneousZpowFactorization
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CellDecompositionProperties
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.HomogeneousCells.exists_eq_mul_prod_zpow_of_homogeneous (hQ : CubeGradingDetermined k) {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ N) {f : Ac.K} (hf : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous Ac.F.G f) :
    ∃ g, ∃ n : ι → ℤ, f = ic g * ∏ b, μ b ^ n b := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨m, hm⟩ := hf
  have hQ' := (hQ ic ι μ N A₀.F.G Ac.F.G σ ⟨hc.pos, hc.indep, hc.gen⟩ hσ).1
  let l : Fin A₀.j → ℤ := fun i => m (σ.symm (Sum.inl i))
  let e : ι → ℤ := fun a => m (σ.symm (Sum.inr a))
  have hm' : (fun b => Sum.elim l e (σ b)) = m := by
    funext b
    rcases h : σ b with i | a
    · simp only [Sum.elim_inl, l]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr, e]
      rw [← h, Equiv.symm_apply_apply]
  have hmem : f ∈ (Ac.F.G.pc (fun b => Sum.elim l e (σ b)) : Set Ac.K) := by
    rw [hm']
    exact hm
  rw [hQ' l e] at hmem
  obtain ⟨g, -, rfl⟩ := hmem
  exact ⟨g, e, rfl⟩

end Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
