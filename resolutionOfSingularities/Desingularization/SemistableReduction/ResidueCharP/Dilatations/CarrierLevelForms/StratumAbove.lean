import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PrimeStratum
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealNorm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

theorem existsStratumAbove_of_logChartMonomials (g : RankOneBase kk) (hM : LogChartMonomialsUnitTimesTerm.{u}) : ExistsStratumAbove g := by
  intro A L φs hL hG S hS hV
  obtain ⟨A', ⟨r, s, m, t, e, z, hA⟩, hSA, hsub⟩ := hG.lg S hS
  obtain ⟨P, -, -, hξA, hξV, hξM⟩ := exists_prime_stratum_of_isInClosedFiber hM L hA hSA hV
  exact ⟨localizationAt S P, ⟨hsub hξA, hξV, hξM⟩, self_le_localizationAt S P⟩

theorem exists_mem_ideal_of_mem_span {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}
    (P : Ideal R) {X : Set K} (hX : ∀ x ∈ X, ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ P) {y : K} (hy : y ∈ span R X) :
    ∃ h : y ∈ R, (⟨y, h⟩ : R) ∈ P := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => exact ⟨R.zero_mem, P.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨R.add_mem hx1 hy1, P.add_mem hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨R.mul_mem a.2 hx1, P.mul_mem_left a hx2⟩

end Desingularization.SemistableReduction.LevelIdeals
