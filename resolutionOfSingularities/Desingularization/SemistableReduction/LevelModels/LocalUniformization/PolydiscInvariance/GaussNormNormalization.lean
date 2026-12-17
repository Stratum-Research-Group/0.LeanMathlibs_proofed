import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.VariableTorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_normalization_iff {A : Subalgebra vk.integer K} {x : K} : x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap vk.integer A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem normalization_le_of_isNormal (hb : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) (hB : IsNormal B) :
    GlobalPrincipalization.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization_iff.1 hy) O hO (h.trans hBO))

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem mem_span_singleton {R : Subalgebra vk.integer K} {f g : K} : g ∈ span R {f} ↔ ∃ r ∈ R, g = r * f := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem isMonomial_of_dvd_pow (hR : SemistableChartLogCoordinates vk) {w : SeminormPoint vk K} (Cr : FramedSemistableRing w) {f m r : K} (hf : Cr.IsMonomial f) (hfR : f ∈ Cr.R)
    (hm : m ∈ Cr.R) (hm0 : m ≠ 0) (hr : r ∈ Cr.R) {n : ℕ} (he : f ^ n = r * m) : Cr.IsMonomial m := by
  have hmon := (hR.mon Cr).2.1
  have h1 := ((hmon f hfR).1 hf).2.2
  obtain ⟨hx, k1, hk1⟩ := h1 (Submodule.subset_span rfl)
  obtain ⟨s, hs, hse⟩ := mem_span_singleton.1 hk1
  refine (hmon m hm).2 ⟨hm, hm0, fun g hg => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_span_singleton.1 hg
  refine ⟨Cr.R.mul_mem ht hx, k1 * n, mem_span_singleton.2 ⟨t ^ (k1 * n) * s ^ n * r, ?_, ?_⟩⟩
  · exact Cr.R.mul_mem (Cr.R.mul_mem (Cr.R.pow_mem ht _) (Cr.R.pow_mem hs _)) hr
  · rw [mul_pow, pow_mul (algebraMap k K Cr.ϖ * ∏ j, Cr.x' j), hse, mul_pow, he]
    ring

theorem gaussNorm_le_one {σ : Type} (w : SeminormPoint vk K) {F : MvPowerSeries σ K} (h : ∀ d, w.v (coeff d F) ≤ 1) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F ≤ 1 := ciSup_le h

theorem apply_coeff_le_gaussNorm {σ : Type} (w : SeminormPoint vk K) {F : MvPowerSeries σ K} (h : ∀ d, w.v (coeff d F) ≤ 1) (d : σ →₀ ℕ) :
    w.v (coeff d F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F :=
  le_ciSup (f := fun d => w.v (coeff d F)) ⟨1, by rintro _ ⟨d, rfl⟩; exact h d⟩ d

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
