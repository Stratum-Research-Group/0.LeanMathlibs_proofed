import Desingularization.SemistableReduction.CubeCharts.HomogeneousComponentMaps
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData.isHomogeneous_map_of_mem_component {A₀ Ac A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι Γ : Type} [Fintype ι] [Fintype Γ] [DecidableEq ι] [DecidableEq Γ]
    {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {i₁ : A₀.K →ₐ[k] A₁.K} {v : Γ × ι → A₁.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1)) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1)) (κ : Ac.K →ₐ[k] A₁.K) (γ : Γ)
    (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (γ, b)) :
    ∀ y l, y ∈ Ac.F.G.pc l → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₁.F.G (κ y) := by
  intro y l hy
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, map_zero]; exact zero_mem _⟩
  obtain ⟨σc, hwc⟩ := hc.wt
  have hμ : ∀ b, μ b ≠ 0 := fun b => hc.indep.ne_zero b
  obtain ⟨l', e, g, hg, rfl, -⟩ := exists_eq_mul_monomial_of_mem_component A₀.F.G Ac.F.G σc ic μ hμ ⟨hc.indep, hc.gen⟩ hwc hy hy0
  obtain ⟨σ₁, hw₁⟩ := h1.wt
  have hw := hw₁ l' (fun x => if x.1 = γ then e x.2 else 0) g hg
  have e1 : κ (ic g * monomial μ e) = i₁ g * ∏ a, v a ^ (if a.1 = γ then e a.2 else 0) := by
    rw [map_mul, hκ1, prod_pow_ite_fst_eq]
    congr 1
    simp only [monomial, map_prod, map_zpow₀, hκ2]
  rw [e1]
  exact ⟨_, hw⟩

end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
