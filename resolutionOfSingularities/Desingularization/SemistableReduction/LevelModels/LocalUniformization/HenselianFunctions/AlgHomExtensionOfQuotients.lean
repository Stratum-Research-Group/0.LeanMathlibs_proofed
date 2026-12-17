import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_algHom_ext_of_forall_eq_div {w : Valuation Ω ℝ≥0} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {F : IntermediateField k Ω} (hBSubsetF : ∀ z ∈ B, z ∈ F)
    (hfrac : ∀ x ∈ F, ∃ y ∈ B, ∃ z ∈ B, z ≠ 0 ∧ x = y / z) (ρ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω) (hρ : ∀ z : B, ρ z = 0 → z = 0) :
    ∃ σ : F →ₐ[k] Ω, ∀ z : B, σ ⟨z, hBSubsetF z z.2⟩ = ρ z := by
  classical
  have hρ' : ∀ z : B, (z : Ω) ≠ 0 → ρ z ≠ 0 := fun z hz h => hz (by rw [hρ z h]; rfl)
  have wd : ∀ (y z y' z' : B), (z : Ω) ≠ 0 → (z' : Ω) ≠ 0 → (y : Ω) / z = y' / z' →
      ρ y / ρ z = ρ y' / ρ z' := by
    intro y z y' z' hz hz' h
    have e : y * z' = y' * z := Subtype.ext (by
      push_cast; rw [div_eq_div_iff hz hz'] at h; exact h)
    have e' := congrArg ρ e
    rw [map_mul, map_mul] at e'
    rw [div_eq_div_iff (hρ' z hz) (hρ' z' hz')]; exact e'
  choose y hy z hz hz0 hyz using hfrac
  let f : F → Ω := fun x => ρ ⟨y x x.2, hy x x.2⟩ / ρ ⟨z x x.2, hz x x.2⟩
  have hf : ∀ (x : F) (y' z' : B), (z' : Ω) ≠ 0 → (x : Ω) = y' / z' → f x = ρ y' / ρ z' := by
    intro x y' z' hz' hx
    exact wd _ _ _ _ (hz0 x x.2) hz' ((hyz x x.2).symm.trans hx)
  have hB : ∀ b : B, f ⟨b, hBSubsetF b b.2⟩ = ρ b := by
    intro b
    rw [hf _ b 1 (by simp) (by simp)]; simp
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, hB⟩
  · have := hB 1; rw [map_one] at this; exact this
  · intro x x'
    have h0 := hz0 x x.2
    have h0' := hz0 x' x'.2
    have e1 : ((x * x' : F) : Ω) = ((⟨y x x.2, hy x x.2⟩ * ⟨y x' x'.2, hy x' x'.2⟩ : B) : Ω) /
        ((⟨z x x.2, hz x x.2⟩ * ⟨z x' x'.2, hz x' x'.2⟩ : B) : Ω) := by
      push_cast
      conv_lhs => rw [hyz x x.2, hyz x' x'.2]
      field_simp
    rw [hf x ⟨y x x.2, hy x x.2⟩ ⟨z x x.2, hz x x.2⟩ h0 (hyz x x.2),
      hf x' ⟨y x' x'.2, hy x' x'.2⟩ ⟨z x' x'.2, hz x' x'.2⟩ h0' (hyz x' x'.2),
      hf (x * x') _ _ (by push_cast; exact mul_ne_zero h0 h0') e1]
    have r0 := hρ' ⟨z x x.2, hz x x.2⟩ h0
    have r0' := hρ' ⟨z x' x'.2, hz x' x'.2⟩ h0'
    rw [map_mul, map_mul]; field_simp
  · have := hB 0; rw [map_zero] at this; exact this
  · intro x x'
    have h0 := hz0 x x.2
    have h0' := hz0 x' x'.2
    have e1 : ((x + x' : F) : Ω) = ((⟨y x x.2, hy x x.2⟩ * ⟨z x' x'.2, hz x' x'.2⟩ +
        ⟨z x x.2, hz x x.2⟩ * ⟨y x' x'.2, hy x' x'.2⟩ : B) : Ω) /
        ((⟨z x x.2, hz x x.2⟩ * ⟨z x' x'.2, hz x' x'.2⟩ : B) : Ω) := by
      push_cast
      conv_lhs => rw [hyz x x.2, hyz x' x'.2]
      field_simp
    rw [hf x ⟨y x x.2, hy x x.2⟩ ⟨z x x.2, hz x x.2⟩ h0 (hyz x x.2),
      hf x' ⟨y x' x'.2, hy x' x'.2⟩ ⟨z x' x'.2, hz x' x'.2⟩ h0' (hyz x' x'.2),
      hf (x + x') _ _ (by push_cast; exact mul_ne_zero h0 h0') e1]
    have r0 := hρ' ⟨z x x.2, hz x x.2⟩ h0
    have r0' := hρ' ⟨z x' x'.2, hz x' x'.2⟩ h0'
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  · intro c
    show f (algebraMap k F c) = algebraMap k Ω c
    by_cases hc : w (algebraMap k Ω c) ≤ 1
    · have := hB (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) B ⟨c, hc⟩)
      rw [AlgHom.commutes] at this
      exact this
    · have hc' : w (algebraMap k Ω c⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
      have hc0 : algebraMap k Ω c⁻¹ ≠ 0 := by
        intro h0; apply hc; rw [map_inv₀, inv_eq_zero] at h0; rw [h0, map_zero]; exact zero_le_one
      rw [hf (algebraMap k F c) 1 (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) B ⟨c⁻¹, hc'⟩) hc0 (by
        show algebraMap k Ω c = 1 / algebraMap k Ω c⁻¹
        rw [map_inv₀, one_div, inv_inv]), map_one, AlgHom.commutes]
      show 1 / algebraMap k Ω c⁻¹ = algebraMap k Ω c
      rw [map_inv₀, one_div, inv_inv]

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
