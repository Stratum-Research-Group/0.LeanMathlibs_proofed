import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialFor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem mem_tube_and_hasCenter_of_mem_normalizedBlowup (A : LocalizedFrame vk) {W : IdealSheaf vk A.K} {x : Subalgebra vk.integer A.K} (hx : x ∈ normalizedBlowup A.variety W) {w : A.Point}
    (hw : w ∈ A.F.tube {x}) : w ∈ A.F.tube A.variety ∧ w.HasCenter x := by
  obtain ⟨hwR, hw1, R, hR, hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR
  subst hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hx
  exact ⟨⟨hwR, hw1, R₀, hR₀, center_of_dominates hc hd⟩, hc⟩

theorem forall_coeff_le_idealNorm_iff_supNormOnBall_le (hC : LogTaylorCalculus vk) (A : LocalizedFrame vk) {t W : IdealSheaf vk A.K} (ht : A.F.IsAdmissibleIdeal A.variety t) (hW : A.F.IsAdmissibleIdeal A.variety W)
    {w : A.Point} (hw : w ∈ A.F.tube A.variety) {y : Subalgebra vk.integer A.K} (hy : IsCenterOnModel A.F t w y) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom vk A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformationMap τ) (hT : IsLogTranslation c 1 τ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ((∀ f ∈ pullback A.variety W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
      supNormOnBall A.F t W r w ≤ A.idealNorm W w) := by
  have hTay := (hC.taylor_expansion A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  constructor
  · intro h
    obtain ⟨f, hf, d, hfd⟩ := hTay.2
    rw [← hfd]
    exact h f hf d
  · intro h f hf d
    exact (hTay.1 f hf d).trans h

theorem exists_isLogTranslation (hL : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {y : Subalgebra vk.integer K}
    (hy : IsPoint y) (c : LogCoordinates y (π y)) :
    ∃ τ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformationMap τ ∧ IsLogTranslation c 1 τ := by
  obtain ⟨τ, h0, hT, -⟩ := (hL.taylorPt K π y hy c).1 1
  exact ⟨τ, h0, hT⟩

theorem toFun_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {x : Subalgebra vk.integer K} (hc : w.HasCenter x) {u : K}
    (hu : IsUnitIn x u) : w.v u = 1 := by
  have h1 := (hc.2 u hu.1).1
  by_contra hne
  exact ((hc.2 u hu.1).2.1 (lt_of_le_of_ne h1 hne)) hu

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
