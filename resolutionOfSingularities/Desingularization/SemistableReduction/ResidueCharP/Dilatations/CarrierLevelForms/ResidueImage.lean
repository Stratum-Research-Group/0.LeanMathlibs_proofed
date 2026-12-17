import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_residueImage_iff {ξ R : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {z : K'} :
    z ∈ residueImage ρ R ↔ ∃ w : ξ, (w : K) ∈ R ∧ ρ w = z := by
  unfold residueImage; simp [Subalgebra.mem_map, Subalgebra.mem_comap]

theorem residueImage_mono {ξ R R' : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (h : R ≤ R') : residueImage ρ R ≤ residueImage ρ R' := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_residueImage_iff.1 hz
  exact mem_residueImage_iff.2 ⟨w, h hw, rfl⟩

theorem isIntegral_of_mem_normalization (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K'} {x : K'} (hx : x ∈ GlobalPrincipalization.normalization A) :
    IsIntegral A x := by
  rw [hB.normal_val]
  intro V hV hAV
  have : GlobalPrincipalization.normalization A ≤ V := Algebra.adjoin_le (fun y hy => (hB.normal_val.1 hy) V hV hAV)
  exact this hx

theorem isIntegral_of_le (hB : SpecLocalizationProperties vk) {A A' : Subalgebra vk.integer K'} (h : A ≤ A') {x : K'} (hx : IsIntegral A x) :
    IsIntegral A' x := by
  rw [hB.normal_val] at hx ⊢
  exact fun V hV hA'V => hx V hV (h.trans hA'V)

theorem residueImage_eq_range {ξ O : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (h : O ≤ ξ) :
    residueImage ρ O = (ρ.comp (Subalgebra.inclusion h)).range := by
  ext z
  rw [mem_residueImage_iff, AlgHom.mem_range]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨o, rfl⟩; exact ⟨Subalgebra.inclusion h o, o.2, rfl⟩

theorem residueImage_fg {ξ O : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (h : O ≤ ξ) (hO : O.FG) : (residueImage ρ O).FG := by
  rw [residueImage_eq_range ρ h, ← Algebra.map_top]
  exact ((Subalgebra.fg_top O).2 hO).map _

theorem residueMap_ne_zero_of_isUnitIn {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {b : ξ} (hb : IsUnitIn ξ (b : K)) :
    ρ b ≠ 0 := fun h => ((hρ.2 b).1 h) hb

theorem residueMap_eq_zero_of_not_isUnitIn {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {b : ξ} (hb : ¬ IsUnitIn ξ (b : K)) :
    ρ b = 0 := (hρ.2 b).2 hb

theorem residueMap_div {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {a b w : ξ} (hb : IsUnitIn ξ (b : K))
    (h : (w : K) = a / b) : ρ w = ρ a / ρ b := by
  have hb0 := residueMap_ne_zero_of_isUnitIn hρ hb
  have e : a = w * b := Subtype.ext (by simp [h, hb.2.1])
  rw [e, map_mul, mul_div_cancel_right₀ _ hb0]

theorem isFractionSubalgebra_residueImage (hB : SpecLocalizationProperties vk) {ξ O : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hξ : ξ ∈ spec O) (hρ : IsResidueMap ξ ρ) :
    IsFractionSubalgebra (residueImage ρ O) := by
  intro z
  obtain ⟨w, rfl⟩ := hρ.1 z
  have hOξ := le_of_mem_spec hξ
  obtain ⟨a, haO, b, hbO, hbU, hw⟩ := (hB.spec_iff.1 hξ).2.2 w w.2
  refine ⟨ρ ⟨a, hOξ haO⟩, mem_residueImage_iff.2 ⟨_, haO, rfl⟩, ρ ⟨b, hOξ hbO⟩, mem_residueImage_iff.2 ⟨_, hbO, rfl⟩,
    residueMap_ne_zero_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbU, residueMap_div hρ (b := ⟨b, hOξ hbO⟩) hbU hw⟩

theorem forall_mem_span_mul_mem_residueImage {ξ O : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hOξ : O ≤ ξ) (τ : K') :
    ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {a | ∃ h : a ∈ ξ, a ∈ O ∧ ρ ⟨a, h⟩ * τ ∈ residueImage ρ O},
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
    exact Subalgebra.mul_mem _ (mem_residueImage_iff.2 ⟨_, r.2, rfl⟩) a

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
