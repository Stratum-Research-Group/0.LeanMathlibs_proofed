import Desingularization.SemistableReduction.SeriesFamilies.CubeVariablesPullback
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodnessPullback
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isCubeVariables_of_isCube {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isHomogeneous_map_and_vars_of_isCube {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : (∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A.F.G f → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B.F.G (i f)) ∧ ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  refine ⟨fun f ⟨l, hl⟩ => ⟨fun b => Sum.elim l 0 (σ b), by simpa using hσ l 0 f hl⟩,
    fun a => ⟨fun b => Sum.elim 0 (Pi.single a 1) (σ b), ?_⟩⟩
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have hp : (∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b) = v a := by
    rw [Fintype.prod_eq_single a (fun b hb => by simp [hb])]
    simp
  rwa [map_one, one_mul, hp] at h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.frameIdeal_pullAlong_of_isCube (hP : CubePullbackIdeals k) (hI : CoherentIdealProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) :
    B.F.IsAdmissibleIdeal B.space (pullAlong i A.space s) := by
  obtain ⟨-, hJ⟩ := hP i ι v N A.F (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hJ s hs.1
  have hX : B.space = cubeExtensionSpace i A.F.X A.F.π v N := hc.X_eq
  refine ⟨hX ▸ h1, hX ▸ (h3 B.F.G (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isHomogeneous_map_and_vars_of_isCube hc).1 (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isHomogeneous_map_and_vars_of_isCube hc).2).2 hs.2.1, ?_⟩
  intro R' hR'
  have hc2 := h2 (Desingularization.LogRegularModels.pullback A.F.X A.F.π) hs.2.2 R' (hX ▸ hR')
  rw [hI.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR',
    pullAlong_congr i (fun R hR => (hI.pull_self A.F.var A.F.idl hR).symm) R']
  exact hc2
end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodnessPullback
