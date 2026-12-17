import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorCoeffWeightedBound
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k]

noncomputable def truncationWeight (n : ℕ) : ℕ → ℝ := fun e => if e ≤ n then 1 else 0

theorem truncationWeight_antitone (n : ℕ) : Antitone (truncationWeight n) := by
  intro a b hab
  unfold truncationWeight
  by_cases hb : b ≤ n
  · rw [if_pos hb, if_pos (hab.trans hb)]
  · rw [if_neg hb]
    split_ifs <;> norm_num

theorem truncationWeight_nonneg (n e : ℕ) : 0 ≤ truncationWeight n e := by
  unfold truncationWeight
  split_ifs <;> norm_num

theorem antitone_pow_of_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Antitone (fun e : ℕ => r ^ e) :=
  fun _ _ hab => pow_le_pow_of_le_one h0 h1 hab

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem mem_upperBounds_truncatedTaylorCoeffs_iff (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) {M : ℝ} (hM : 0 ≤ M) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} ↔ TaylorCoeffWeightedBound F s J w (truncationWeight n) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    by_cases hd : Finsupp.degree d ≤ n
    · rw [truncationWeight, if_pos hd, mul_one]
      exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    · rw [truncationWeight, if_neg hd, mul_zero]
      exact hM
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    have h := hB R hR L τ h0 h1 f hf d
    rwa [truncationWeight, if_pos hd, mul_one] at h

theorem mem_upperBounds_powWeightedTaylorCoeffs_iff (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (r : ℝ) (w : GlobalPresentations.SeminormPoint k K) (M : ℝ) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d} ↔ TaylorCoeffWeightedBound F s J w (fun e => r ^ e) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
    exact hB R hR L τ h0 h1 f hf d

theorem zero_mem_pullback (W : BirationalSpace k K) (J : IdealSheaf k K) (R : Subalgebra k K) : (0 : K) ∈ pullback W J R :=
  Submodule.zero_mem (Submodule.span R _)

theorem truncatedTaylorCoeffs_nonempty (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K}
    (hR : IsCenterOnBlowup F s w R) (hg : IsLogRegular (pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_isLogTaylorTranslation hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pullback _ _ _, 0, by simp, rfl⟩

theorem powWeightedTaylorCoeffs_nonempty (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (r : ℝ) (w : GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K}
    (hR : IsCenterOnBlowup F s w R) (hg : IsLogRegular (pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_isLogTaylorTranslation hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pullback _ _ _, 0, rfl⟩

theorem truncatedTaylorCoeffs_nonneg (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
  exact w.nonneg _

theorem powWeightedTaylorCoeffs_nonneg (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) {r : ℝ} (hr : 0 ≤ r) (w : GlobalPresentations.SeminormPoint k K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  exact mul_nonneg (w.nonneg _) (pow_nonneg hr _)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeHasseNormBallSupEq_of_taylorMapExistsUniqueAtPoint (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k)
    (hCubeTubeGoodOfGood : CubeTubeGoodOfGood k) (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hBallTranslationProperties : BallTranslationProperties k) : CubeHasseNormBallSupEq k := by
  intro A B i ι _ v N hc s hs u hu w hr hGd J hJ
  obtain ⟨R, hR, hgood⟩ := hGd
  have hGd : IsLogRegularAtCenter A.F s w := ⟨R, hR, hgood⟩
  have hpR : IsPoint R := isPoint_of_mem_of_isNormalSeparatedVariety hV (hN.var A.F.var hs.1).1 hR.1
  obtain ⟨R', hR', hgood'⟩ := hCubeTubeGoodOfGood A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨-, -, -, -, -, -, hpR', -⟩ := exists_centers_of_isCube hV hN hCubeBlowupLiesOver hQF hQP hc hs hu hr hGd J hJ.1 hR'
  have hiff : ∀ φ : ℕ → ℝ, Antitone φ → (∀ e, 0 ≤ φ e) → ∀ M, 0 ≤ M →
      (TaylorCoeffWeightedBound B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u φ M ↔ TaylorCoeffWeightedBound A.F s J w φ M) := fun φ hφ hφ0 M hM =>
    ⟨taylorCoeffWeightedBound_of_pullbackIdeal hV hN hCubeBlowupLiesOver hQF hQP hCubeTaylorMapsSubstitution hCubeTubeGoodOfGood hT hBallTranslationProperties hc hs hu hr hGd J hJ.1 hφ hφ0 hM,
      taylorCoeffWeightedBound_pullbackIdeal hV hN hCubeBlowupLiesOver hQF hQP hCubeTaylorMapsSubstitution hT hBallTranslationProperties hc hs hu hr hGd J hJ.1 hφ hφ0 hM⟩
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · show sSup _ = sSup _
    refine sSup_eq_of_nonneg_upperBounds_iff (truncatedTaylorCoeffs_nonempty hT B.F _ _ n u hR' hgood' hpR') (truncatedTaylorCoeffs_nonempty hT A.F s J n w hR hgood hpR)
      (truncatedTaylorCoeffs_nonneg B.F _ _ n u) (truncatedTaylorCoeffs_nonneg A.F s J n w) (fun M hM => ?_)
    exact (mem_upperBounds_truncatedTaylorCoeffs_iff B.F _ _ n u hM).trans
      ((hiff _ (truncationWeight_antitone n) (truncationWeight_nonneg n) M hM).trans (mem_upperBounds_truncatedTaylorCoeffs_iff A.F s J n w hM).symm)
  · show sSup _ = sSup _
    refine sSup_eq_of_nonneg_upperBounds_iff (powWeightedTaylorCoeffs_nonempty hT B.F _ _ r u hR' hgood' hpR') (powWeightedTaylorCoeffs_nonempty hT A.F s J r w hR hgood hpR)
      (powWeightedTaylorCoeffs_nonneg B.F _ _ hr0 u) (powWeightedTaylorCoeffs_nonneg A.F s J hr0 w) (fun M hM => ?_)
    exact (mem_upperBounds_powWeightedTaylorCoeffs_iff B.F _ _ r u M).trans
      ((hiff _ (antitone_pow_of_le_one hr0 hr1) (fun e => pow_nonneg hr0 e) M hM).trans (mem_upperBounds_powWeightedTaylorCoeffs_iff A.F s J r w M).symm)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
