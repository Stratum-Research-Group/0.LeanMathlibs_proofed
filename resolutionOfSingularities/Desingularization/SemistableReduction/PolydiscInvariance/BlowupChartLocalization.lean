import Desingularization.SemistableReduction.PolydiscInvariance.BlowupChartCenters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem gaussNorm_point_eq_gaussNorm_seminorm {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) (F : MvPowerSeries σ K) : Desingularization.SemistableReduction.BallPresentations.gaussNorm w F = Desingularization.SemistableReduction.BallFamilies.gaussNorm w.v F := rfl

theorem apply_eq_gaussNorm_expand_of_le (hB : SubalgebraSpectrumProperties k) (hG : GaussNormProperties k) {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ z : Subalgebra k K} {φ : LocalPresentation k K}
    (hR₀ : IsPoint R₀) (hR₀z : R₀ ≤ z) (hzN : IsNoetherianRing z) (hcz : η.HasCenter z) (hη₁ : η₁.R = ⊤)
    (hkeep : PreservesCoeffs φ.τ (z : Set K)) (hform : ∀ f ∈ R₀, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ f)) :
    ∀ f ∈ z, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ f) := by
  intro f hf
  have hSN := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hcz
  obtain ⟨a, ha, c, hc, hc0, rfl⟩ := (hB.pt hR₀).2.2.1 f
  have hmul := (hG.gs_mul (σ := Fin φ.N) hzN hSN (hkeep _ hf) (hkeep c (hR₀z hc))).1
  rw [← map_mul, div_mul_cancel₀ _ hc0] at hmul
  have h1 : η₁.v a = η₁.v (a / c) * η₁.v c := by
    rw [← apply_mul_of_ring_eq_top hη₁, div_mul_cancel₀ _ hc0]
  have h2 := hform a ha
  have h3 := hform c hc
  rw [gaussNorm_point_eq_gaussNorm_seminorm] at h2 h3 ⊢
  have hne : η₁.v c ≠ 0 := apply_ne_zero_of_ring_eq_top hη₁ hc0
  rw [h2, hmul, ← h3] at h1
  exact (mul_right_cancel₀ hne h1).symm

theorem normalizedBlowupChart_le_ring (hB : SubalgebraSpectrumProperties k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {R₀ : Subalgebra k K} {T : Set K} {b j : K}
    (hR₀C : R₀ ≤ C.R) (hTb : ∀ t ∈ T, t / b ∈ C.R) (hjb : Desingularization.LogRegularModels.IsUnitIn C.R (j / b)) (hb0 : b ≠ 0) :
    normalizedBlowupChart R₀ T j ≤ C.R := by
  have hj0 : j ≠ 0 := fun h => hjb.2.1 (by rw [h, zero_div])
  refine normalization_le (Algebra.adjoin_le ?_) (hB.pt C.pt).2.1
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact hR₀C hx
  · have : t / j = t / b * (j / b)⁻¹ := by field_simp
    show t / j ∈ C.R
    rw [this]; exact C.R.mul_mem (hTb t ht) hjb.2.2

theorem le_ring_of_isLocalizationOf_of_gaussNorm (hG : GaussNormProperties k) {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {s z : Subalgebra k K} {φ : LocalPresentation k K}
    (hsz : IsLocalizationOf s z) (hsC : s ≤ C.R) (hcz : η.HasCenter z) (hkeep : PreservesCoeffs φ.τ (z : Set K))
    (hformz : ∀ f ∈ z, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ f)) : z ≤ C.R := by
  intro f hf
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hsz.2 f hf
  have hSN := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hcz
  have hv1 : η.v c = 1 := by
    have h1 := (hcz.2 c hcu.1).1
    have h2 := (hcz.2 c hcu.1).2
    by_contra hne
    exact (h2.1 (lt_of_le_of_ne h1 hne)) hcu
  have hge : η.v c ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ c) := by
    have := (hG.le_gaussNorm hSN (hkeep c hcu.1)).1 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, φ.id0] at this
    exact this
  have hcC : c ∈ C.R := hsC hc
  have hle := (C.cen.2 c hcC).1
  have heq : η₁.v c = 1 := by rw [hformz c hcu.1] at hle ⊢; linarith
  have hu : Desingularization.LogRegularModels.IsUnitIn C.R c := by
    by_contra hn
    have := (C.cen.2 c hcC).2.2 hn
    linarith
  rw [div_eq_mul_inv]
  exact C.R.mul_mem (hsC ha) hu.2.2

theorem isLocalizationOf_ring_of_adjoin_mul_mem (hB : SubalgebraSpectrumProperties k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {A : Subalgebra k K} {G : Finset K}
    {s : Subalgebra k K} {u : K} (hCA : C.R ∈ Desingularization.LogRegularModels.spec A) (hGA : Algebra.adjoin k (G : Set K) = A)
    (hgen : ∀ g ∈ G, g * u ∈ s) (hus : u ∈ s) (huu : Desingularization.LogRegularModels.IsUnitIn C.R u) (hsC : s ≤ C.R) : IsLocalizationOf s C.R := by
  have hclaim : ∀ y ∈ A, ∃ m : ℕ, u ^ m * y ∈ s := by
    intro y hy
    rw [← hGA] at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, by rw [pow_one, mul_comm]; exact hgen x (Finset.mem_coe.1 hx)⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact s.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨m₁, h1⟩ := hx
      obtain ⟨m₂, h2⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : u ^ (m₁ + m₂) * (x + y) = u ^ m₂ * (u ^ m₁ * x) + u ^ m₁ * (u ^ m₂ * y) := by ring
      rw [this]
      exact s.add_mem (s.mul_mem (s.pow_mem hus _) h1) (s.mul_mem (s.pow_mem hus _) h2)
    | mul x y _ _ hx hy =>
      obtain ⟨m₁, h1⟩ := hx
      obtain ⟨m₂, h2⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : u ^ (m₁ + m₂) * (x * y) = (u ^ m₁ * x) * (u ^ m₂ * y) := by ring
      rw [this]
      exact s.mul_mem h1 h2
  refine ⟨hsC, fun f hf => ?_⟩
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := ((hB.spec_iff).1 hCA).2.2 f hf
  obtain ⟨m₁, h1⟩ := hclaim a ha
  obtain ⟨m₂, h2⟩ := hclaim c hc
  have hu0 : u ≠ 0 := huu.2.1
  refine ⟨u ^ m₂ * (u ^ m₁ * a), s.mul_mem (s.pow_mem hus _) h1, u ^ m₁ * (u ^ m₂ * c),
    s.mul_mem (s.pow_mem hus _) h2, ?_, ?_⟩
  · rw [← mul_assoc, ← pow_add]; exact isUnitIn_mul (isUnitIn_pow huu _) hcu
  · have hc0 := hcu.2.1
    field_simp

theorem ring_mem_spec_of_isLocalizationOf (hB : SubalgebraSpectrumProperties k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {s z : Subalgebra k K} (hsz : s ≤ z)
    (hzC : z ≤ C.R) (hsC : IsLocalizationOf s C.R) : C.R ∈ Desingularization.LogRegularModels.spec z := by
  refine (hB.spec_iff).2 ⟨(hB.pt C.pt).1, hzC, fun f hf => ?_⟩
  obtain ⟨a, ha, c, hc, hu, e⟩ := hsC.2 f hf
  exact ⟨a, hsz ha, c, hsz hc, hu, e⟩

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
