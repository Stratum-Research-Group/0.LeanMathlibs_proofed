import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (h : IsSeparatedVariety W) : IsOpenSubspace W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := h
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, hRA, fun R' hR' => hW ▸ Set.mem_iUnion₂.2 ⟨A, hA, hR'⟩⟩

theorem codimLE_mono {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V} (c : PresentationChain F V) (W : ModelSpace vk K)
    (w : SeminormPoint vk K) {m m' : ℕ} (h : c.CodimLE W w m) (hm : m ≤ m') : c.CodimLE W w m' := by
  obtain ⟨R, hR, hc, l, hl, η, hη, ξ, hξ, hηc, ρ, n, d, a, b, htr, hi, hL⟩ := h
  exact ⟨R, hR, hc, l, hl, η, hη, ξ, hξ, hηc, ρ, n, d, a, b,
    le_trans htr (by exact_mod_cast Nat.add_le_add_left hm ρ), hi, hL⟩

theorem exists_mem_presentationsAt {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (M : PresentationFamily V) {z : Subalgebra vk.integer K}
    (hz : z ∈ V) : ∃ p, p ∈ M.presentationsAt z := by
  obtain ⟨i, hi⟩ := M.cover z hz
  exact ⟨M.p i, i, rfl, z, hi, le_rfl, le_rfl⟩

theorem codimLE_of_isUnitIn (hM : CommutativeAlgebra.ModelProperties vk) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {V : ModelSpace vk A.K}
    {C : EquivariantVarietyWithBoundary vk B.K B.j} {c c' : PresentationChain C C.X} (happ : AppendsBallFamily (A := A) i T V c c') (m : ℕ)
    (u : SeminormPoint vk B.K) (hu : u ∈ C.tube C.X) (z : Subalgebra vk.integer B.K) (hz : z ∈ C.X) (hcz : u.HasCenter z) (hT : IsUnitIn z T) :
    c'.CodimLE C.X u m := by
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpT : p.T = T := ((hball z hz p hp).1.choose_spec.2).1
  have hmem : mb ∈ c'.M := by rw [hM']; simp
  have h0 := (hCodimZeroOfUnitRadius B.K B.j C C.X C.X c' (hM.self C).1 (isOpenSubspace_self C.var) C.inv u hu z hz hcz
    ⟨mb, hmem, p, hp, hpT ▸ hT⟩).1
  exact codimLE_mono c' C.X u h0 (Nat.zero_le m)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
