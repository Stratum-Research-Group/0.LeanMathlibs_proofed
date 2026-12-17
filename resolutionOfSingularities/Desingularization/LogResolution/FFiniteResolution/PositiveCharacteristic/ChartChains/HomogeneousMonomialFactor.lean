import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CellDecompositionConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem exists_eq_mul_prod_zpow_of_isHomogeneous (hQ : CubeGradingCharacterization k) {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {N : ι → ℕ} (hc : IsCube A₀ Ac ic μ N) {f : Ac.K} (hf : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G f) :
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

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
