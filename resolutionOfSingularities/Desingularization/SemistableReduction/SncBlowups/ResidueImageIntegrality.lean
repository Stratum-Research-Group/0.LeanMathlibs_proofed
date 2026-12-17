import Desingularization.SemistableReduction.SncBlowups.IsUnitInRadical
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_residueImage {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {z : K'} :
    z ∈ residueImage ρ R ↔ ∃ w : ξ, (w : K) ∈ R ∧ ρ w = z := by
  unfold residueImage; simp [Subalgebra.mem_map, Subalgebra.mem_comap]

theorem residueImage_mono {ξ R R' : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (h : R ≤ R') : residueImage ρ R ≤ residueImage ρ R' := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_residueImage.1 hz
  exact mem_residueImage.2 ⟨w, h hw, rfl⟩

theorem isIntegral_of_mem_normalization (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K'} {x : K'} (hx : x ∈ Desingularization.LogRegularModels.normalization A) :
    IsIntegral A x := by
  rw [hB.normal_val]
  intro V hV hAV
  have : Desingularization.LogRegularModels.normalization A ≤ V := Algebra.adjoin_le (fun y hy => (hB.normal_val.1 hy) V hV hAV)
  exact this hx

theorem isIntegral_of_le (hB : SubalgebraSpectrumProperties k) {A A' : Subalgebra k K'} (h : A ≤ A') {x : K'} (hx : IsIntegral A x) :
    IsIntegral A' x := by
  rw [hB.normal_val] at hx ⊢
  exact fun V hV hA'V => hx V hV (h.trans hA'V)

theorem residueImage_eq_range {ξ O : Subalgebra k K} (ρ : ξ →ₐ[k] K') (h : O ≤ ξ) :
    residueImage ρ O = (ρ.comp (Subalgebra.inclusion h)).range := by
  ext z
  rw [mem_residueImage, AlgHom.mem_range]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨o, rfl⟩; exact ⟨Subalgebra.inclusion h o, o.2, rfl⟩

theorem residueImage_fg {ξ O : Subalgebra k K} (ρ : ξ →ₐ[k] K') (h : O ≤ ξ) (hO : O.FG) : (residueImage ρ O).FG := by
  rw [residueImage_eq_range ρ h, ← Algebra.map_top]
  exact ((Subalgebra.fg_top O).2 hO).map _

theorem map_ne_zero_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {b : ξ} (hb : Desingularization.LogRegularModels.IsUnitIn ξ (b : K)) :
    ρ b ≠ 0 := fun h => ((hρ.2 b).1 h) hb

theorem map_eq_zero_of_not_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {b : ξ} (hb : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (b : K)) :
    ρ b = 0 := (hρ.2 b).2 hb

theorem map_div_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {a b w : ξ} (hb : Desingularization.LogRegularModels.IsUnitIn ξ (b : K))
    (h : (w : K) = a / b) : ρ w = ρ a / ρ b := by
  have hb0 := map_ne_zero_of_isUnitIn hρ hb
  have e : a = w * b := Subtype.ext (by simp [h, hb.2.1])
  rw [e, map_mul, mul_div_cancel_right₀ _ hb0]

theorem spansFractionField_residueImage (hB : SubalgebraSpectrumProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) (hρ : IsResidueMap ξ ρ) :
    SpansFractionField (residueImage ρ O) := by
  intro z
  obtain ⟨w, rfl⟩ := hρ.1 z
  have hOξ := le_of_mem_spec hξ
  obtain ⟨a, haO, b, hbO, hbU, hw⟩ := (hB.spec_iff.1 hξ).2.2 w w.2
  refine ⟨ρ ⟨a, hOξ haO⟩, mem_residueImage.2 ⟨_, haO, rfl⟩, ρ ⟨b, hOξ hbO⟩, mem_residueImage.2 ⟨_, hbO, rfl⟩,
    map_ne_zero_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbU, map_div_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbU hw⟩

theorem exists_mul_mem_residueImage_of_mem_spanIn {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hOξ : O ≤ ξ) (τ : K') :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn O {a | ∃ h : a ∈ ξ, a ∈ O ∧ ρ ⟨a, h⟩ * τ ∈ residueImage ρ O},
      ∃ h : f ∈ ξ, ρ ⟨f, h⟩ * τ ∈ residueImage ρ O := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨h, _, h2⟩ := hx; exact ⟨h, h2⟩
  | zero => exact ⟨ξ.zero_mem, by
      have : ρ ⟨0, ξ.zero_mem⟩ = 0 := map_zero ρ
      rw [this, zero_mul]; exact Subalgebra.zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨hx, ax⟩ := a
    obtain ⟨hy, ay⟩ := b
    refine ⟨ξ.add_mem hx hy, ?_⟩
    have : ρ ⟨x + y, ξ.add_mem hx hy⟩ = ρ ⟨x, hx⟩ + ρ ⟨y, hy⟩ := by rw [← map_add]; rfl
    rw [this, add_mul]; exact Subalgebra.add_mem _ ax ay
  | smul r x _ hx =>
    obtain ⟨h, a⟩ := hx
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hr : (r : K) ∈ ξ := hOξ r.2
    refine ⟨ξ.mul_mem hr h, ?_⟩
    have : ρ ⟨r * x, ξ.mul_mem hr h⟩ = ρ ⟨r, hr⟩ * ρ ⟨x, h⟩ := by rw [← map_mul]; rfl
    rw [this, mul_assoc]
    exact Subalgebra.mul_mem _ (mem_residueImage.2 ⟨_, r.2, rfl⟩) a

theorem exists_pow_mul_mem_residueImage_of_mem_normalization (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hO : Desingularization.LogRegularModels.IsAffineChart O) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) (hρ : IsResidueMap ξ ρ) (φ : ξ) (hφO : (φ : K) ∈ O)
    (hφ : Desingularization.LogRegularModels.IsUnitIn ξ (φ : K)) (hnorm : ∀ R ∈ Desingularization.LogRegularModels.spec O, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R (φ : K) → IsNormal (residueImage ρ R)) :
    ∃ t : ℕ, ∀ z ∈ Desingularization.LogRegularModels.normalization (residueImage ρ O), ρ φ ^ t * z ∈ residueImage ρ O := by
  have hOξ := le_of_mem_spec hξ
  obtain ⟨_, T, hTf, hT⟩ := hNF (residueImage_fg ρ hOξ hO.1) (spansFractionField_residueImage hB hξ hρ)
  have hφbar : ρ φ ∈ residueImage ρ O := mem_residueImage.2 ⟨φ, hφO, rfl⟩
  have key : ∀ τ ∈ T, ∃ n : ℕ, ρ φ ^ n * τ ∈ residueImage ρ O := by
    intro τ hτ
    have hτN : τ ∈ Desingularization.LogRegularModels.normalization (residueImage ρ O) := by
      rw [← SetLike.mem_coe, hT]; exact Submodule.subset_span hτ
    have hint := isIntegral_of_mem_normalization hB hτN
    obtain ⟨n, hn⟩ := exists_pow_mem_spanIn_of_forall_isUnitIn hB hO (φ := (φ : K)) hφO hφ.2.1
      (S := {a | ∃ h : a ∈ ξ, a ∈ O ∧ ρ ⟨a, h⟩ * τ ∈ residueImage ρ O}) (by
      intro R hR hRφ
      by_cases hc : ∃ i ∈ O, ¬ Desingularization.LogRegularModels.IsUnitIn ξ i ∧ Desingularization.LogRegularModels.IsUnitIn R i
      · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
        refine ⟨i, ⟨hOξ hiO, hiO, ?_⟩, hiR⟩
        rw [map_eq_zero_of_not_isUnitIn hρ (b := ⟨i, hOξ hiO⟩) hiξ, zero_mul]; exact Subalgebra.zero_mem _
      · push_neg at hc
        have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
        have hτR : τ ∈ residueImage ρ R :=
          hnorm R hR hRξ hRφ τ (isIntegral_of_le hB (residueImage_mono (le_of_mem_spec hR)) hint)
        obtain ⟨w, hwR, hwτ⟩ := mem_residueImage.1 hτR
        obtain ⟨a, haO, b, hbO, hbU, hwab⟩ := (hB.spec_iff.1 hR).2.2 w hwR
        refine ⟨b, ⟨hOξ hbO, hbO, ?_⟩, hbU⟩
        have hbξ : Desingularization.LogRegularModels.IsUnitIn ξ b := isUnitIn_of_le hRξ hbU
        have e := map_div_of_isUnitIn hρ (a := ⟨a, hOξ haO⟩) (b := ⟨b, hOξ hbO⟩) hbξ hwab
        rw [← hwτ, e, mul_div_cancel₀ _ (map_ne_zero_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbξ)]
        exact mem_residueImage.2 ⟨_, haO, rfl⟩)
    obtain ⟨h, hρn⟩ := exists_mul_mem_residueImage_of_mem_spanIn hOξ τ _ hn
    refine ⟨n, ?_⟩
    have : ρ ⟨(φ : K) ^ n, h⟩ = ρ φ ^ n := by rw [← map_pow]; rfl
    rwa [this] at hρn
  choose! nf hnf using key
  refine ⟨hTf.toFinset.sup nf, fun z hz => ?_⟩
  rw [← SetLike.mem_coe, hT] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have hle : nf x ≤ hTf.toFinset.sup nf := Finset.le_sup (hTf.mem_toFinset.2 hx)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hφbar _) (hnf x hx)
  | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ a b => rw [mul_add]; exact Subalgebra.add_mem _ a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact Subalgebra.mul_mem _ r.2 hx
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
