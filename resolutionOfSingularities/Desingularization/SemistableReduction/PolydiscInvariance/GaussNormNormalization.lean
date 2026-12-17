import Desingularization.SemistableReduction.PolydiscInvariance.VariableTorusPresentation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem normalization_le_of_isNormal (hb : SubalgebraSpectrumProperties k) {A B : Subalgebra k K} (h : A ≤ B) (hB : IsNormal B) :
    Desingularization.LogRegularModels.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization_iff.1 hy) O hO (h.trans hBO))

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem mem_spanIn_singleton {R : Subalgebra k K} {f g : K} : g ∈ Desingularization.LogRegularModels.spanIn R {f} ↔ ∃ r ∈ R, g = r * f := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem isMonomial_of_pow_eq_mul (hR : RegularChartLogCoordCorrespondence k) {w : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem w) {f m r : K} (hf : Cr.IsMonomial f) (hfR : f ∈ Cr.R)
    (hm : m ∈ Cr.R) (hm0 : m ≠ 0) (hr : r ∈ Cr.R) {n : ℕ} (he : f ^ n = r * m) : Cr.IsMonomial m := by
  have hmon := (hR.mon Cr).2.1
  have h1 := ((hmon f hfR).1 hf).2.2
  obtain ⟨-, k1, hk1⟩ := h1 (Submodule.subset_span rfl)
  obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton.1 hk1
  refine (hmon m hm).2 ⟨hm, hm0, fun g hg => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_spanIn_singleton.1 hg
  have hx : (∏ i, Cr.x i) ∈ Cr.R := Cr.R.prod_mem fun i _ => DirectionConclusionOfNotInvariantBall.monomialCoord_mem hR Cr i
  refine ⟨Cr.R.mul_mem ht hx, k1 * n, mem_spanIn_singleton.2 ⟨t ^ (k1 * n) * s ^ n * r, ?_, ?_⟩⟩
  · exact Cr.R.mul_mem (Cr.R.mul_mem (Cr.R.pow_mem ht _) (Cr.R.pow_mem hs _)) hr
  · rw [mul_pow, pow_mul (∏ i, Cr.x i), hse, mul_pow, he]
    ring

theorem gaussNorm_le_one {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) {F : MvPowerSeries σ K} (h : ∀ d, w.v (coeff d F) ≤ 1) :
    Desingularization.SemistableReduction.BallPresentations.gaussNorm w F ≤ 1 := ciSup_le h

theorem le_gaussNorm {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) {F : MvPowerSeries σ K} (h : ∀ d, w.v (coeff d F) ≤ 1) (d : σ →₀ ℕ) :
    w.v (coeff d F) ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm w F :=
  le_ciSup (f := fun d => w.v (coeff d F)) ⟨1, by rintro _ ⟨d, rfl⟩; exact h d⟩ d

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
