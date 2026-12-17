import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace ThetaCubeExists
variable {k}
theorem isFrac_of_mem_space {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : IsFractionSubalgebra R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  rw [hX] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, p, -, rfl⟩ := hR
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hs A hA).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩
end ThetaCubeExists

theorem of_thetaCubeExists_of_cells (n : ℕ) (hC : ExistsCellDecomposition k) (hH : HomogeneousComponentsOfStableIdeal k) (hT : ThetaCubeExists k n) (hF : GoodIdealOnSquareExists k) (hG : GaussExtensionProperties k) :
    LocalConclusionNonMonomial k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS
  obtain ⟨Ξ₁, Γ, hΓ, r, ζ, C, e, D, m, hst, href, hD, hm, hmD, hcell, hcov⟩ :=
    hC A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS
  obtain ⟨S, J, n', hS, hJ, hhom⟩ := hH A₀ Ac ic ι μ (fun _ => 1) hIn.cube Ξ₁ hst
  let X : CellDecomposition A₀ Ac ic μ η Ξ Q :=
    { Ξ₁ := Ξ₁, Γ := Γ, instFintypeCells := hΓ, r := r, ζ := ζ, C := C, e := e, D := D, m := m, st := hst, ref := href,
      D_ge := hD, m_pos := hm, m_lt := hmD, cell := hcell, cover := hcov, S := S, J := J, n := n',
      S_ne := hS, J_st := hJ, hom := hhom }
  obtain ⟨υ, hυ, N, c, hc, hΘ⟩ := hT A₀ Ac ι ic μ η Ξ J₀ Q hn hIn hNS X
  refine ⟨υ, hυ, N, c, hc, ?_⟩
  intro AU B iU u jc jU hSq
  have hfr : IsFractionSubalgebra η.R := ThetaCubeExists.isFrac_of_mem_space A₀.F hIn.mem.1.1
  obtain ⟨η', hη', -⟩ := hG.ex iU u c η ⟨hSq.cU.indep, hSq.cU.gen⟩ hfr
    (fun a => lt_trans (Real.exp_pos _) (hc a).2.1)
  exact hF A₀ Ac ι ic μ η Ξ J₀ Q hIn X υ N c AU B iU u jc jU η' (fun a => (hc a).2) hSq hη'
    (hΘ AU iU u η' hSq.cU hη')
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
