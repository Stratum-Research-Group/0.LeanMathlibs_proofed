import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NumeratorDenominatorPrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace HasPointwisePrincipalizationSuccOfLower
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStableIdeal_pullback_of_isPrincipalAt_idealMul (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    {s V H aG bG cG M e C c₀ c₁} (hcube : IsCubeInOneVariable A B i T N)
    (round : IsBallFamilyRound A B i T N s V H aG bG cG M e C c₀ c₁) (hs : A.IsStableIdeal s) {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a)
    (hb : A.IsStableIdeal b) (prV : ∀ y ∈ V, IsPrincipalAt (pullback A.variety (idealMul a b)) y) :
    c₁.IsStableIdeal C.X (pullback B.variety (pullbackIdeal i A.variety a)) ∧ c₁.IsStableIdeal C.X (pullback B.variety (pullbackIdeal i A.variety b)) := by
  have hCF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  have hRoundProps := h4 A B i T N s V H aG bG cG M e C c₀ c₁ round
  have hPr : ∀ y ∈ V, IsPrincipalAt (pullback A.variety a) y ∧ IsPrincipalAt (pullback A.variety b) y := fun y hy =>
    (Cc.cn.pr_mul hs.1 ha.1 hb.1 (round.rad.op.1 hy)).1 (prV y hy)
  have hPa : ∀ z ∈ C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety a)) z :=
    hRoundProps.2.2.2.2.2.1 a ha.1 (fun y hy => (hPr y hy).1)
  have hPb : ∀ z ∈ C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety b)) z :=
    hRoundProps.2.2.2.2.2.1 b hb.1 (fun y hy => (hPr y hy).2)
  exact ⟨hRoundProps.2.2.2.1 _ (hCF.2.2.2.1 a ha) hPa, hRoundProps.2.2.2.1 _ (hCF.2.2.2.1 b hb) hPb⟩

theorem exp_neg_one_pow_le_of_le (L : AlgebraicLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K} {H aG bG cG : IdealSheaf vk A.K} {M e : ℕ}
    (hbG : A.IsStableIdeal bG) (rad : IsRadiusFunction A s V H aG bG cG M e) (G : A.Point → ℝ)
    (hg : ∀ w ∈ A.F.tube V, 0 < G w ∧ G w ^ M * A.idealNorm bG w = A.idealNorm aG w) {M₀ : ℕ}
    (hM₀ : ∀ w ∈ A.F.normalizedTube, Real.exp (-1) ^ M₀ ≤ A.idealNorm aG w) {N : ℕ} (hN : M₀ ≤ N) :
    ∀ w ∈ A.F.normalizedTube, w ∈ A.F.tube V → Real.exp (-1) ^ N ≤ G w := by
  intro w hw hV
  obtain ⟨hpos, hEq⟩ := hg w hV
  have hle1 := (rad.num w hV _ hpos.le hEq).1
  have hX : w ∈ A.F.tube A.variety := hw.1
  have hM := le_of_le_pow_mul rad.pos hpos.le hle1 (idealNorm_nonneg L A hbG hX) (idealNorm_le_one L A hbG hX) hEq (hM₀ w hw)
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  exact (pow_le_pow_of_le_one (Real.exp_pos _).le he hN).trans hM
end HasPointwisePrincipalizationSuccOfLower
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
