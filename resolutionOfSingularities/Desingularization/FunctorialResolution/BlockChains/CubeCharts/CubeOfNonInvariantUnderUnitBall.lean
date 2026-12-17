import Desingularization.SemistableReduction.CubeCharts.CubeOfNonInvariantUnderUnitBall
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace ExistsCubeModel
variable {k}
end ExistsCubeModel

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.cubeConclusionOfNotInvariantUnderUnitBall_of_cubeModel (n : ℕ) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists k) (hH : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents k) (hT : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel k n) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube k) (hG : GaussExtensionProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfNotInvariantUnderUnitBall k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS
  obtain ⟨Ξ₁, Γ, hΓ, r, ζ, C, e, D, m, hst, href, hD, hm, hmD, hcell, hcov⟩ :=
    hC A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS
  obtain ⟨S, J, n', hS, hJ, hhom⟩ := hH A₀ Ac ic ι μ (fun _ => 1) hIn.cube Ξ₁ hst
  let X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q :=
    { Ξ₁ := Ξ₁, Γ := Γ, instFintypeIndex := hΓ, r := r, ζ := ζ, C := C, e := e, D := D, m := m, st := hst,
      ref := href, D_ge := hD, m_pos := hm, m_lt := hmD, cell := hcell, cover := hcov, S := S,
      J := J, n := n', S_ne := hS, J_st := hJ, hom := hhom }
  obtain ⟨υ, hυ, N, c, hc, hΘ⟩ := hT A₀ Ac ι ic μ η Ξ J₀ Q hn hIn hNS X
  refine ⟨υ, hυ, N, c, hc, ?_⟩
  intro AU B iU u jc jU hSq
  have hfr : SpansFractionField η.R := ExistsCubeModel.isFrac_of_mem_variety A₀.F hIn.mem.1.1
  obtain ⟨η', hη', -⟩ := hG.ex iU u c η ⟨hSq.cU.indep, hSq.cU.gen⟩ hfr
    (fun a => lt_trans (Real.exp_pos _) (hc a).2.1)
  exact hF A₀ Ac ι ic μ η Ξ J₀ Q hIn X υ N c AU B iU u jc jU η' (fun a => (hc a).2) hSq hη'
    (hΘ AU iU u η' hSq.cU hη')
end Desingularization.SemistableReduction.CubeTranslations
