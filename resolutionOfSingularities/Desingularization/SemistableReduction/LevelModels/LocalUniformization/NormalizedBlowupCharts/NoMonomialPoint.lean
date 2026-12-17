import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace ExistsThetaCube
variable {vk}
theorem isFractionSubalgebra_of_mem_variety {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) : IsFractionSubalgebra R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  rw [hX] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, p, -, rfl⟩ := hR
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hs A hA).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩
end ExistsThetaCube

theorem localConclusionOfNoMonomialPoint_of_existsThetaCube (n : ℕ) (hC : ExistsCellDecomposition vk) (hH : StableIdealHomogeneousComponents vk) (hT : ExistsThetaCube vk n) (hF : CubeSquareResolves vk) (hG : GaussExtensionProperties vk) :
    LocalConclusionOfNoMonomialPoint vk n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS
  obtain ⟨Ξ₁, Γ, hΓ, r, ζ, C, e, D, m, hst, href, hD, hm, hmD, hcell, hcov⟩ :=
    hC A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS
  obtain ⟨S, J, n', hS, hJ, hhom⟩ := hH A₀ Ac ic ι μ (fun _ => 1) hIn.cube Ξ₁ hst
  let X : CellDecomposition A₀ Ac ic μ η Ξ Q :=
    { Ξ₁ := Ξ₁, Γ := Γ, instFintypeCell := hΓ, r := r, ζ := ζ, C := C, e := e, D := D, m := m, st := hst, ref := href,
      D_ge := hD, m_pos := hm, m_lt := hmD, cell := hcell, cover := hcov, S := S, J := J, n := n',
      S_ne := hS, J_st := hJ, hom := hhom }
  obtain ⟨υ, hυ, N, c, hc, hΘ⟩ := hT A₀ Ac ι ic μ η Ξ J₀ Q hn hIn hNS X
  refine ⟨υ, hυ, N, c, hc, ?_⟩
  intro AU B iU u jc jU hSq
  have hfr : IsFractionSubalgebra η.R := ExistsThetaCube.isFractionSubalgebra_of_mem_variety A₀.F hIn.mem.1.1
  obtain ⟨η', hη', -⟩ := hG.ex iU u c η ⟨hSq.cU.indep, hSq.cU.gen⟩ hfr
    (fun a => lt_trans (Real.exp_pos _) (hc a).2.1)
  exact hF A₀ Ac ι ic μ η Ξ J₀ Q hIn X υ N c AU B iU u jc jU η' (fun a => (hc a).2) hSq hη'
    (hΘ AU iU u η' hSq.cU hη')
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
