import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace ExistsCubeModel
variable {k}
theorem isFrac_of_mem_variety {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : SpansFractionField R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  rw [hX] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, p, -, rfl⟩ := hR
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hs A hA).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩
end ExistsCubeModel

theorem cubeConclusionOfNotInvariantUnderUnitBall_of_cubeModel (n : ℕ) (hC : CellDecompositionExists k) (hH : StableIdealHomogeneousComponents k) (hT : ExistsCubeModel k n) (hF : ExistsGoodModelOnProductCube k) (hG : GaussExtensionProperties k) :
    CubeConclusionOfNotInvariantUnderUnitBall k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS
  obtain ⟨Ξ₁, Γ, hΓ, r, ζ, C, e, D, m, hst, href, hD, hm, hmD, hcell, hcov⟩ :=
    hC A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS
  obtain ⟨S, J, n', hS, hJ, hhom⟩ := hH A₀ Ac ic ι μ (fun _ => 1) hIn.cube Ξ₁ hst
  let X : CellDecomposition A₀ Ac ic μ η Ξ Q :=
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
