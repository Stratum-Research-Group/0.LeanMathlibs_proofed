import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.GammaRadiusStableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsGammaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {S y : Subalgebra vk.integer K}
    (hc : w.HasCenter S) (hd : Dominates S y) : w.HasCenter y := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

theorem tube_mono {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {V W : ModelSpace vk K} (h : V ⊆ W) :
    F.tube V ⊆ F.tube W := fun _ ⟨h1, h2, R, hR, hc⟩ => ⟨h1, h2, R, h hR, hc⟩

theorem gammaRadius_congr (A : LocalizedFrame vk) {s s' J : IdealSheaf vk A.K} {w : A.Point} (ν : ℕ)
    (hD : ∀ n, maxTaylorCoeffNorm A.F s' J n w = maxTaylorCoeffNorm A.F s J n w) (hB : supNormOnBall A.F s' J 1 w = supNormOnBall A.F s J 1 w) :
    gammaRadius A s' J ν w = gammaRadius A s J ν w := by
  unfold gammaRadius
  simp only [hD, hB]

theorem tube_normalizedBlowup (L : AlgebraicLemmas vk) (A : LocalizedFrame vk) {t : IdealSheaf vk A.K} (ht : A.F.IsAdmissibleIdeal A.variety t) :
    A.F.tube (normalizedBlowup A.variety t) = A.F.tube A.variety :=
  (L.model.var (L.model.isModel_normalizedBlowup (L.model.self A.F).1 ht)).2.2.2.2.1

theorem dominates_top {K : Type u} [Field K] [Algebra k K] : Dominates (⊤ : Subalgebra vk.integer K) ⊤ :=
  ⟨le_rfl, fun _ h => h⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsGammaRadius
