import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ContinuousIdealNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem idealNorm_boundaryIdeal_pos (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {η : A.Point} (hη : η ∈ A.F.tube A.variety) : 0 < A.idealNorm A.F.π η := by
  obtain ⟨hmod, hq⟩ := hL.model.self A.F
  have hop : IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hL.var.pt A.F.var hR⟩
  exact hL.model.pos hmod hop hq.1 hq.2.2 hη

def radiusBox {A : LocalizedFrame vk} {ι : Type} (η : A.Point) (N : ι → ℕ) : Set (ι → ℝ) :=
  {c | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1}

theorem isClosed_radiusBox {A : LocalizedFrame vk} {ι : Type} (η : A.Point) (N : ι → ℕ) : IsClosed (radiusBox η N) := by
  have e : radiusBox η N = ⋂ a, ({c : ι → ℝ | A.idealNorm A.F.π η ^ N a ≤ c a} ∩ {c | c a ≤ 1}) := by
    ext c
    simp only [radiusBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_le (continuous_apply a) continuous_const)

theorem pos_of_mem_radiusBox (hL : CubeTowers.AlgebraicLemmas vk) {A : LocalizedFrame vk} {ι : Type} {η : A.Point} (hη : η ∈ A.F.tube A.variety) (N : ι → ℕ) :
    ∀ c ∈ radiusBox η N, ∀ a, 0 < c a :=
  fun c hc a => lt_of_lt_of_le (pow_pos (idealNorm_boundaryIdeal_pos hL A hη) _) (hc a).1

theorem continuousOn_idealNorm_radiusBox (hL : CubeTowers.AlgebraicLemmas vk) (hGC : GaussPointsOfCubes vk) (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.variety) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ radiusBox η N, IsGaussExtension i v c η (ζ c)) (J : IdealSheaf vk B.K) (hJ : IsCoherentIdealSheaf B.variety J) :
    ContinuousOn (fun c => B.idealNorm J (ζ c)) (radiusBox η N) := by
  refine continuousOn_idealNorm_of_isGaussExtension hL.base hL.valuation_point B.F.var hJ (isClosed_radiusBox η N) (pos_of_mem_radiusBox hL hη N) hG fun c hc => ?_
  exact ((hGC A B i ι v N hcube).2 η (ζ c) c hη hc (hG c hc)).1.2.2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
