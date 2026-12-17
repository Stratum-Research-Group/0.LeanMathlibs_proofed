import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightedTaylorCoeffBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

noncomputable def truncationWeight (n : ℕ) : ℕ → ℝ := fun e => if e ≤ n then 1 else 0

theorem antitone_degreeWeight (n : ℕ) : Antitone (truncationWeight n) := by
  intro a b hab
  unfold truncationWeight
  by_cases hb : b ≤ n
  · rw [if_pos hb, if_pos (hab.trans hb)]
  · rw [if_neg hb]; split_ifs <;> norm_num

theorem degreeWeight_nonneg (n e : ℕ) : 0 ≤ truncationWeight n e := by
  unfold truncationWeight; split_ifs <;> norm_num

theorem antitone_pow_of_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Antitone (fun e : ℕ => r ^ e) :=
  fun _ _ hab => pow_le_pow_of_le_one h0 h1 hab

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem mem_upperBounds_boundedDegreeCoeffNorms_iff (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) (n : ℕ) (w : GlobalPrincipalization.SeminormPoint vk K) {M : ℝ} (hM : 0 ≤ M) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} ↔ WeightedTaylorCoeffBound F s J w (truncationWeight n) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    by_cases hd : Finsupp.degree d ≤ n
    · rw [truncationWeight, if_pos hd, mul_one]
      exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    · rw [truncationWeight, if_neg hd, mul_zero]; exact hM
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    have := hB R hR L τ h0 h1 f hf d
    rwa [truncationWeight, if_pos hd, mul_one] at this

theorem mem_upperBounds_weightedCoeffNorms_iff (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) (r : ℝ) (w : GlobalPrincipalization.SeminormPoint vk K) (M : ℝ) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d} ↔ WeightedTaylorCoeffBound F s J w (fun e => r ^ e) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
    exact hB R hR L τ h0 h1 f hf d

theorem zero_mem_pull (W : ModelSpace vk K) (J : IdealSheaf vk K) (R : Subalgebra vk.integer K) : (0 : K) ∈ pullback W J R :=
  Submodule.zero_mem (Submodule.span R _)

theorem boundedDegreeCoeffNorms_nonempty (hT : LogCharts.TaylorMapExistsUnique vk) (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) (n : ℕ) (w : GlobalPrincipalization.SeminormPoint vk K) {R : Subalgebra vk.integer K}
    (hR : IsCenterOnModel F s w R) (hg : HasLogCoordinates (pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_taylor_expansion hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pull _ _ _, 0, by simp, rfl⟩

theorem weightedCoeffNorms_nonempty (hT : LogCharts.TaylorMapExistsUnique vk) (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) (r : ℝ) (w : GlobalPrincipalization.SeminormPoint vk K) {R : Subalgebra vk.integer K}
    (hR : IsCenterOnModel F s w R) (hg : HasLogCoordinates (pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_taylor_expansion hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pull _ _ _, 0, rfl⟩

theorem boundedDegreeCoeffNorms_nonneg (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) (n : ℕ) (w : GlobalPrincipalization.SeminormPoint vk K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
  exact w.nonneg _

theorem weightedCoeffNorms_nonneg (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) {r : ℝ} (hr : 0 ≤ r) (w : GlobalPrincipalization.SeminormPoint vk K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  exact mul_nonneg (w.nonneg _) (pow_nonneg hr _)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubePreservesHasseNormsAndBallSuprema (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup vk) (hQF : CubeRestrictionOfPoints vk) (hQP : CubePullbackIdeals vk) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution vk)
    (hCubePreservesGood : CubePreservesGood vk) (hT : LogCharts.TaylorMapExistsUnique vk) (hBallPresentationProperties : BallPresentationProperties vk) : CubePreservesHasseNormsAndBallSuprema vk := by
  intro A B i ι _ v N hc s hs u hu w hr hGd J hJ
  obtain ⟨R, hR, hgood⟩ := hGd
  have hGd : HasLogCoordinatesAtCenter A.F s w := ⟨R, hR, hgood⟩
  have hpR : IsPoint R := isPoint_of_mem hV (hN.var A.F.var hs.1).1 hR.1
  obtain ⟨R', hR', hgood'⟩ := hCubePreservesGood A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨-, -, -, -, -, -, hpR', -⟩ := exists_isCenterOnModel_pullback_eq_span hV hN hCubeBlowupLiesOverBlowup hQF hQP hc hs hu hr hGd J hJ.1 hR'
  have hiff : ∀ φ : ℕ → ℝ, Antitone φ → (∀ e, 0 ≤ φ e) → ∀ M, 0 ≤ M →
      (WeightedTaylorCoeffBound B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u φ M ↔ WeightedTaylorCoeffBound A.F s J w φ M) := fun φ hφ hφ0 M hM =>
    ⟨bound_of_bound_pullbackIdeal hV hN hCubeBlowupLiesOverBlowup hQF hQP hCubeTaylorMapsSubstitution hCubePreservesGood hT hBallPresentationProperties hc hs hu hr hGd J hJ.1 hφ hφ0 hM,
      bound_pullbackIdeal_of_bound hV hN hCubeBlowupLiesOverBlowup hQF hQP hCubeTaylorMapsSubstitution hT hBallPresentationProperties hc hs hu hr hGd J hJ.1 hφ hφ0 hM⟩
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · show sSup _ = sSup _
    refine sSup_eq_of_upperBounds_nonneg_iff (boundedDegreeCoeffNorms_nonempty hT B.F _ _ n u hR' hgood' hpR') (boundedDegreeCoeffNorms_nonempty hT A.F s J n w hR hgood hpR)
      (boundedDegreeCoeffNorms_nonneg B.F _ _ n u) (boundedDegreeCoeffNorms_nonneg A.F s J n w) (fun M hM => ?_)
    exact (mem_upperBounds_boundedDegreeCoeffNorms_iff B.F _ _ n u hM).trans ((hiff _ (antitone_degreeWeight n) (degreeWeight_nonneg n) M hM).trans (mem_upperBounds_boundedDegreeCoeffNorms_iff A.F s J n w hM).symm)
  · show sSup _ = sSup _
    refine sSup_eq_of_upperBounds_nonneg_iff (weightedCoeffNorms_nonempty hT B.F _ _ r u hR' hgood' hpR') (weightedCoeffNorms_nonempty hT A.F s J r w hR hgood hpR)
      (weightedCoeffNorms_nonneg B.F _ _ hr0 u) (weightedCoeffNorms_nonneg A.F s J hr0 w) (fun M hM => ?_)
    exact (mem_upperBounds_weightedCoeffNorms_iff B.F _ _ r u M).trans ((hiff _ (antitone_pow_of_le_one hr0 hr1) (fun e => pow_nonneg hr0 e) M hM).trans
      (mem_upperBounds_weightedCoeffNorms_iff A.F s J r w M).symm)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
