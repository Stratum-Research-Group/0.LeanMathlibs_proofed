import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousElements
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MuGradingWall
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j)

end

section
variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.HomogeneousCharts.isHomogeneous_map {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {x : A.K}
    (hx : BirationalAlgebra.IsHomogeneous A.F.G x) : BirationalAlgebra.IsHomogeneous B.F.G (i x) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hx
  have := hσ l (fun _ => 0) x hl
  simp only [zpow_zero, Finset.prod_const_one, mul_one] at this
  exact ⟨_, this⟩

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.HomogeneousCharts.isHomogeneous_mu {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) :
    BirationalAlgebra.IsHomogeneous B.F.G μ := by
  obtain ⟨σ, hσ⟩ := hc.wt
  have := hσ 0 (fun _ => 1) 1 A.F.G.one
  simp only [zpow_one, map_one, one_mul, Finset.univ_unique, Finset.prod_singleton] at this
  exact ⟨_, this⟩
end
end Desingularization.SemistableReduction.BallFamilies.HomogeneousCharts
