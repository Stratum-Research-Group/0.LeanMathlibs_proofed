import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HenselStep
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.SpectralValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ : σ => (1 : ℝ)) d = 1 := by
  unfold radiusPow; simp [Finsupp.prod]

theorem isBoundedOnPolydisc_one_iff (η : SeminormPoint vk K) (hR : η.R = ⊤) {F : MvPowerSeries σ K} {t : ℝ} :
    IsBoundedOnPolydisc η (fun _ => 1) F t ↔ ∀ d, η.v (coeff d F) ≤ t := by
  constructor
  · intro h d; simpa [radiusPow_one] using h.2 d
  · intro h; exact ⟨fun d => by simp [hR], fun d => by simpa [radiusPow_one] using h d⟩

variable (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤)
include hWeightedBoundProperties hR

def boundedSeries (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ K) where
  algebraMap_mem' c := ⟨_, by
    rw [MvPowerSeries.algebraMap_apply]
    exact (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 _ (by simp [hR])⟩
  carrier := {F | ∃ t, IsBoundedOnPolydisc η (fun _ => 1) F t}
  zero_mem' := ⟨0, (isBoundedOnPolydisc_one_iff η hR).2 fun d => by simp [PointValuation.toFun_zero]⟩
  one_mem' := ⟨1, by simpa [η.one] using (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 1 η.R.one_mem⟩
  add_mem' := by
    rintro F G ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨max s t, (hWeightedBoundProperties.add (fun _ => zero_le_one) (hWeightedBoundProperties.mono hs (fun _ => ⟨zero_le_one, le_rfl⟩) (le_max_left _ _))
      (hWeightedBoundProperties.mono ht (fun _ => ⟨zero_le_one, le_rfl⟩) (le_max_right _ _))).1⟩
  mul_mem' := by
    rintro F G ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, hWeightedBoundProperties.mul (fun _ => zero_le_one) hs ht⟩

omit hWeightedBoundProperties hR in
theorem gaussNorm_nonneg (F : MvPowerSeries σ K) : 0 ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F :=
  Real.iSup_nonneg fun d => η.nonneg _

theorem le_gaussNorm {F : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) (d : σ →₀ ℕ) :
    η.v (coeff d F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F := by
  obtain ⟨t, ht⟩ := hF
  exact le_ciSup (f := fun d => η.v (coeff d F)) ⟨t, by rintro _ ⟨e, rfl⟩; exact (isBoundedOnPolydisc_one_iff η hR).1 ht e⟩ d

theorem isBoundedOnPolydisc_gaussNorm {F : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) : IsBoundedOnPolydisc η (fun _ => 1) F (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F) :=
  (isBoundedOnPolydisc_one_iff η hR).2 (le_gaussNorm hWeightedBoundProperties η hR hF)

theorem gaussNorm_le_of_isBoundedOnPolydisc {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => 1) F t) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F ≤ t :=
  (hWeightedBoundProperties.gauss_iff h).2 h

theorem gaussNorm_mul [Finite σ] {F G : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) (hG : G ∈ boundedSeries hWeightedBoundProperties η hR σ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F * G) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η G := by
  have hFG : F * G ∈ boundedSeries hWeightedBoundProperties η hR σ := (boundedSeries hWeightedBoundProperties η hR σ).mul_mem hF hG
  apply le_antisymm
  · exact gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR (hWeightedBoundProperties.mul (fun _ => zero_le_one) (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hF) (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hG))
  · have hc := hWeightedBoundProperties.cancel (fun _ => zero_le_one) (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hF) (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hG) (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hFG)
    simp only [radiusPow_one, mul_one] at hc
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
    rw [Real.iSup_mul_of_nonneg (Real.iSup_nonneg fun e => η.nonneg _)]
    refine ciSup_le fun d => ?_
    rw [Real.mul_iSup_of_nonneg (η.nonneg _)]
    exact ciSup_le fun e => hc d e

theorem gaussNorm_add_le {F G : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) (hG : G ∈ boundedSeries hWeightedBoundProperties η hR σ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F + G) ≤ max (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η G) :=
  gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR (hWeightedBoundProperties.add (fun _ => zero_le_one)
    (hWeightedBoundProperties.mono (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hF) (fun _ => ⟨zero_le_one, le_rfl⟩) (le_max_left _ _))
    (hWeightedBoundProperties.mono (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR hG) (fun _ => ⟨zero_le_one, le_rfl⟩) (le_max_right _ _))).1

theorem gaussNorm_C (f : K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (C f : MvPowerSeries σ K) = η.v f := by
  apply le_antisymm
  · exact gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR ((hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 f (by simp [hR]))
  · have hb : (C f : MvPowerSeries σ K) ∈ boundedSeries hWeightedBoundProperties η hR σ :=
      ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 f (by simp [hR])⟩
    simpa using le_gaussNorm hWeightedBoundProperties η hR hb 0

theorem eq_zero_of_gaussNorm_eq_zero {F : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F = 0) : F = 0 := by
  ext d
  have h1 : η.v (coeff d F) = 0 := le_antisymm (h ▸ le_gaussNorm hWeightedBoundProperties η hR hF d) (η.nonneg _)
  by_contra hne
  exact ((η.supp _ (by simp [hR])).1 h1) ⟨by simp [hR], hne, by simp [hR]⟩

omit hWeightedBoundProperties hR in
noncomputable def gaussNormNonneg (F : MvPowerSeries σ K) : ℝ≥0 := ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η F, gaussNorm_nonneg η F⟩

noncomputable def gaussValuation [Finite σ] : Valuation (boundedSeries hWeightedBoundProperties η hR σ) ℝ≥0 where
  toFun F := gaussNormNonneg η (F : MvPowerSeries σ K)
  map_zero' := NNReal.eq (by
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (0 : MvPowerSeries σ K) = 0
    simpa using (gaussNorm_C hWeightedBoundProperties η hR (σ := σ) 0).trans (PointValuation.toFun_zero η))
  map_one' := NNReal.eq (by
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (1 : MvPowerSeries σ K) = 1
    simpa [η.one] using gaussNorm_C hWeightedBoundProperties η hR (σ := σ) 1)
  map_mul' F G := NNReal.eq (by
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η ((F : MvPowerSeries σ K) * (G : MvPowerSeries σ K)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F : MvPowerSeries σ K) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (G : MvPowerSeries σ K)
    exact gaussNorm_mul hWeightedBoundProperties η hR F.2 G.2)
  map_add_le_max' F G := by
    show gaussNormNonneg η ((F : MvPowerSeries σ K) + (G : MvPowerSeries σ K)) ≤ max (gaussNormNonneg η (F : MvPowerSeries σ K)) (gaussNormNonneg η (G : MvPowerSeries σ K))
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact gaussNorm_add_le hWeightedBoundProperties η hR F.2 G.2

theorem gaussValuation_apply [Finite σ] (F : boundedSeries hWeightedBoundProperties η hR σ) : (gaussValuation hWeightedBoundProperties η hR F : ℝ) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F : MvPowerSeries σ K) := rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
