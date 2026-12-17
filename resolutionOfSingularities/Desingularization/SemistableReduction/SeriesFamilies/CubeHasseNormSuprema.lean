import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.WeightedTaylorCoeffBound
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k]

noncomputable def truncatedDegreeWeight (n : ℕ) : ℕ → ℝ := fun e => if e ≤ n then 1 else 0

theorem truncatedDegreeWeight_antitone (n : ℕ) : Antitone (truncatedDegreeWeight n) := by
  intro a b hab
  unfold truncatedDegreeWeight
  by_cases hb : b ≤ n
  · rw [if_pos hb, if_pos (hab.trans hb)]
  · rw [if_neg hb]
    split_ifs <;> norm_num

theorem truncatedDegreeWeight_nonneg (n e : ℕ) : 0 ≤ truncatedDegreeWeight n e := by
  unfold truncatedDegreeWeight
  split_ifs <;> norm_num

theorem antitone_pow_of_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Antitone (fun e : ℕ => r ^ e) :=
  fun _ _ hab => pow_le_pow_of_le_one h0 h1 hab

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem mem_upperBounds_truncatedTaylorCoeffs_iff (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (w : Desingularization.LogRegularModels.SeminormPoint k K) {M : ℝ} (hM : 0 ≤ M) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} ↔ IsWeightedTaylorCoeffBound F s J w (truncatedDegreeWeight n) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    by_cases hd : Finsupp.degree d ≤ n
    · rw [truncatedDegreeWeight, if_pos hd, mul_one]
      exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    · rw [truncatedDegreeWeight, if_neg hd, mul_zero]
      exact hM
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    have := hB R hR L τ h0 h1 f hf d
    rwa [truncatedDegreeWeight, if_pos hd, mul_one] at this

theorem mem_upperBounds_powWeightedTaylorCoeffs_iff (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K) (r : ℝ) (w : Desingularization.LogRegularModels.SeminormPoint k K) (M : ℝ) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d} ↔ IsWeightedTaylorCoeffBound F s J w (fun e => r ^ e) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
    exact hB R hR L τ h0 h1 f hf d

theorem zero_mem_pull (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : (0 : K) ∈ Desingularization.LogRegularModels.pullback W J R :=
  Submodule.zero_mem (Submodule.span R _)

theorem nonempty_truncatedTaylorCoeffs (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (w : Desingularization.LogRegularModels.SeminormPoint k K) {R : Subalgebra k K}
    (hR : IsCenterOnNormalizedBlowup F s w R) (hg : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_taylorMap hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pull _ _ _, 0, by simp, rfl⟩

theorem nonempty_powWeightedTaylorCoeffs (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K) (r : ℝ) (w : Desingularization.LogRegularModels.SeminormPoint k K) {R : Subalgebra k K}
    (hR : IsCenterOnNormalizedBlowup F s w R) (hg : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_taylorMap hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pull _ _ _, 0, rfl⟩

theorem nonneg_of_mem_truncatedTaylorCoeffs (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
  exact w.nonneg _

theorem nonneg_of_mem_powWeightedTaylorCoeffs (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K) {r : ℝ} (hr : 0 ≤ r) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  exact mul_nonneg (w.nonneg _) (pow_nonneg hr _)

end
end Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubeHasseNormsBallSupremaEq_of_cubeGoodnessPullback (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hQF : CubeRestrictionOfPoints k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k)
    (hCubeGoodnessPullback : CubeGoodnessPullback k) (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hLogChartBallPresentation : LogChartBallPresentationProperties k) : CubeHasseNormsBallSupremaEq k := by
  intro A B i ι _ v N hc s hs u hu w hr hGd J hJ
  obtain ⟨R, hR, hgood⟩ := hGd
  have hGd : IsLogRegularAtCenterOnBlowup A.F s w := ⟨R, hR, hgood⟩
  have hpR : IsPoint R := isPoint_of_mem_variety hV (hN.var A.F.var hs.1).1 hR.1
  obtain ⟨R', hR', hgood'⟩ := hCubeGoodnessPullback A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨-, -, -, -, -, -, hpR', -⟩ := exists_centers_of_isCube hV hN hCubeBlowupLiesOverBlowup hQF hQP hc hs hu hr hGd J hJ.1 hR'
  have hiff : ∀ φ : ℕ → ℝ, Antitone φ → (∀ e, 0 ≤ φ e) → ∀ M, 0 ≤ M →
      (IsWeightedTaylorCoeffBound B.F (pullAlong i A.space s) (pullAlong i A.space J) u φ M ↔ IsWeightedTaylorCoeffBound A.F s J w φ M) := fun φ hφ hφ0 M hM =>
    ⟨isWeightedTaylorCoeffBound_of_pullAlong hV hN hCubeBlowupLiesOverBlowup hQF hQP hCubeTaylorMapsSubstitution hCubeGoodnessPullback hT hLogChartBallPresentation hc hs hu hr hGd J hJ.1 hφ hφ0 hM,
      isWeightedTaylorCoeffBound_pullAlong hV hN hCubeBlowupLiesOverBlowup hQF hQP hCubeTaylorMapsSubstitution hT hLogChartBallPresentation hc hs hu hr hGd J hJ.1 hφ hφ0 hM⟩
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · show sSup _ = sSup _
    refine sSup_eq_of_nonneg_upperBounds_iff (nonempty_truncatedTaylorCoeffs hT B.F _ _ n u hR' hgood' hpR') (nonempty_truncatedTaylorCoeffs hT A.F s J n w hR hgood hpR)
      (nonneg_of_mem_truncatedTaylorCoeffs B.F _ _ n u) (nonneg_of_mem_truncatedTaylorCoeffs A.F s J n w) (fun M hM => ?_)
    exact (mem_upperBounds_truncatedTaylorCoeffs_iff B.F _ _ n u hM).trans
      ((hiff _ (truncatedDegreeWeight_antitone n) (truncatedDegreeWeight_nonneg n) M hM).trans (mem_upperBounds_truncatedTaylorCoeffs_iff A.F s J n w hM).symm)
  · show sSup _ = sSup _
    refine sSup_eq_of_nonneg_upperBounds_iff (nonempty_powWeightedTaylorCoeffs hT B.F _ _ r u hR' hgood' hpR') (nonempty_powWeightedTaylorCoeffs hT A.F s J r w hR hgood hpR)
      (nonneg_of_mem_powWeightedTaylorCoeffs B.F _ _ hr0 u) (nonneg_of_mem_powWeightedTaylorCoeffs A.F s J hr0 w) (fun M hM => ?_)
    exact (mem_upperBounds_powWeightedTaylorCoeffs_iff B.F _ _ r u M).trans
      ((hiff _ (antitone_pow_of_le_one hr0 hr1) (fun e => pow_nonneg hr0 e) M hM).trans (mem_upperBounds_powWeightedTaylorCoeffs_iff A.F s J r w M).symm)

end Desingularization.SemistableReduction.BallFamilies
