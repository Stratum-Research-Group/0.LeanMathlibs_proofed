import Desingularization.SemistableReduction.SeriesFamilies.TorificIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MuGradingWall
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TorificIdeal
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

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isAdmissible_torus_of_isOneVariableCube (hS : CoeffSpanProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) :
    IsAdmissible i μ B.c.tor.τ := by
  obtain ⟨σ, hw⟩ := hc.wt
  refine ⟨hasCoeffsIn_range_of_gradedPieces hS i B.c.tor.τ B.c.tor.id0 A.F.G fun l a ha => ?_, ?_⟩
  · have h1 := hw l (fun _ => 0) a ha
    have h2 : i a ∈ B.F.G.pc (fun b => Sum.elim l (fun _ => 0) (σ b)) := by convert h1 using 1; simp
    obtain ⟨U, hU⟩ := expand_eq_C_mul_map_of_isTorusPresentation B.c.isTor _ _ h2
    intro d
    rw [hU, coeff_C_mul, coeff_map]
    exact Subalgebra.mul_mem _ (AlgHom.mem_range_self i a) (Subalgebra.algebraMap_mem _ _)
  · have h1 := hw 0 (fun _ => 1) 1 A.F.G.one
    have h2 : μ ∈ B.F.G.pc (fun b => Sum.elim 0 (fun _ => 1) (σ b)) := by convert h1 using 1; simp
    obtain ⟨U, hU⟩ := expand_eq_C_mul_map_of_isTorusPresentation B.c.isTor _ _ h2
    exact ⟨_, hasCoeffsIn_map_algebraMap _ U, hU⟩
end
end Desingularization.SemistableReduction.BallFamilies.TorificIdeal
