import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem exists_eq_div_of_mem_centerSubalgebra {y : Ω} (hy : y ∈ localizationAtCenterSubalgebra (normValuation Ω) B) :
    ∃ g h : B, ‖(h : Ω)‖ = 1 ∧ y = (g : Ω) / (h : Ω) := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hy
  exact ⟨⟨g, hg⟩, ⟨h, hh⟩, normValuation_eq_one_iff.1 h1, rfl⟩

theorem ne_zero_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : x ≠ 0 := fun e => by
  rw [e, norm_zero] at h
  exact zero_ne_one h

theorem norm_apply_inclusion_eq_one (π₁ : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1) {h : B} (hh : ‖(h : Ω)‖ = 1) :
    ‖π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h)‖ = 1 := by
  let hi : localizationAtCenterSubalgebra (normValuation Ω) B := ⟨(h : Ω)⁻¹, inv_mem_centerSubalgebra h.2 (normValuation_eq_one_iff.2 hh)⟩
  have e : Subalgebra.inclusion (le_centerSubalgebra B) h * hi = 1 :=
    Subtype.ext (mul_inv_cancel₀ (ne_zero_of_norm_eq_one hh))
  have e2 : ‖π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h)‖ * ‖π₁ hi‖ = 1 := by
    rw [← norm_mul, ← map_mul, e, map_one, norm_one]
  refine le_antisymm (hπ₁ _) ?_
  calc (1 : ℝ) = ‖π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h)‖ * ‖π₁ hi‖ := e2.symm
    _ ≤ ‖π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hπ₁ _) (norm_nonneg _)
    _ = _ := mul_one _

theorem norm_apply_eq_one_of_norm_sub_lt_one (π₁ : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hφ : ∀ f : B, ‖φ f - π₁ (Subalgebra.inclusion (le_centerSubalgebra B) f)‖ < 1) {h : B}
    (hh : ‖(h : Ω)‖ = 1) : ‖φ h‖ = 1 := by
  have hp := norm_apply_inclusion_eq_one π₁ hπ₁ hh
  have hd := hφ h
  have e : φ h = (φ h - π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h)) +
      π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hp]; exact hd.ne), hp]
  exact max_eq_right hd.le

theorem apply_mul_apply_inclusion_eq_of_eq_div (π₁ : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {f : localizationAtCenterSubalgebra (normValuation Ω) B} {g h : B} (hh : ‖(h : Ω)‖ = 1)
    (hf : (f : Ω) = (g : Ω) / (h : Ω)) :
    π₁ f * π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h) = π₁ (Subalgebra.inclusion (le_centerSubalgebra B) g) := by
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  show (f : Ω) * (h : Ω) = (g : Ω)
  rw [hf, div_mul_cancel₀ _ (ne_zero_of_norm_eq_one hh)]

theorem div_apply_eq_div_apply_of_div_eq (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {g h g' h' : B} (hh : ‖(h : Ω)‖ = 1) (hh' : ‖(h' : Ω)‖ = 1)
    (q : ‖φ h‖ = 1) (q' : ‖φ h'‖ = 1) (he : (g : Ω) / (h : Ω) = (g' : Ω) / (h' : Ω)) :
    φ g / φ h = φ g' / φ h' := by
  rw [div_eq_div_iff (ne_zero_of_norm_eq_one hh) (ne_zero_of_norm_eq_one hh')] at he
  rw [div_eq_div_iff (ne_zero_of_norm_eq_one q) (ne_zero_of_norm_eq_one q'), ← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext he

end

theorem exists_extension_to_centerSubalgebra {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π₁ : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1)
    (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ f : B, ‖φ f - π₁ (Subalgebra.inclusion (le_centerSubalgebra B) f)‖ < 1) :
    ∃ φ' : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f : B, φ' (Subalgebra.inclusion (le_centerSubalgebra B) f) = φ f) ∧
      ∀ f, ‖φ' f - π₁ f‖ < 1 := by
  classical
  have qn : ∀ {h : B}, ‖(h : Ω)‖ = 1 → ‖φ h‖ = 1 := fun hh => norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφ hh
  let V : localizationAtCenterSubalgebra (normValuation Ω) B → Ω := fun f =>
    φ (Classical.choose (exists_eq_div_of_mem_centerSubalgebra f.2)) / φ (Classical.choose (Classical.choose_spec (exists_eq_div_of_mem_centerSubalgebra f.2)))
  have hV : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) B) (g h : B), ‖(h : Ω)‖ = 1 → (f : Ω) = (g : Ω) / (h : Ω) →
      V f = φ g / φ h := by
    intro f g h hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_div_of_mem_centerSubalgebra f.2))
    exact div_apply_eq_div_apply_of_div_eq φ hs.1 hh (qn hs.1) (qn hh) (hs.2.symm.trans hf)
  have n1 : ‖((1 : B) : Ω)‖ = 1 := by simp
  have nmul : ∀ {p q : B}, ‖(p : Ω)‖ = 1 → ‖(q : Ω)‖ = 1 → ‖((p * q : B) : Ω)‖ = 1 :=
    fun hp hq => by rw [Subalgebra.coe_mul, norm_mul, hp, hq, one_mul]
  let P : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 n1 (by simp), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_of_mem_centerSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_of_mem_centerSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f * g) (pf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, Subalgebra.coe_mul, Subalgebra.coe_mul,
            div_mul_div_comm]), map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        rw [hV 0 0 1 n1 (by simp), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_of_mem_centerSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_of_mem_centerSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f + g) (pf * qg + qf * pg) (qf * qg)
          (nmul hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne_zero_of_norm_eq_one hqf) (ne_zero_of_norm_eq_one hqg)]
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]),
          div_add_div _ _ (ne_zero_of_norm_eq_one (qn hqf)) (ne_zero_of_norm_eq_one (qn hqg)), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV _ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B c) 1 n1 (by simp), map_one, div_one, AlgHom.commutes] }
  refine ⟨P, fun f => ?_, fun f => ?_⟩
  · show V _ = φ f
    rw [hV _ f 1 n1 (by simp), map_one, div_one]
  obtain ⟨g, h, hh, hf⟩ := exists_eq_div_of_mem_centerSubalgebra f.2
  show ‖V f - π₁ f‖ < 1
  have hq := qn hh
  have hp := norm_apply_inclusion_eq_one π₁ hπ₁ hh
  have hpf := apply_mul_apply_inclusion_eq_of_eq_div π₁ hh hf
  set ig := π₁ (Subalgebra.inclusion (le_centerSubalgebra B) g) with hig
  set ih := π₁ (Subalgebra.inclusion (le_centerSubalgebra B) h) with hih
  have hfe : π₁ f = ig / ih := by rw [← hpf, mul_div_cancel_right₀ _ (ne_zero_of_norm_eq_one hp)]
  rw [hV f g h hh hf, hfe, div_sub_div _ _ (ne_zero_of_norm_eq_one hq) (ne_zero_of_norm_eq_one hp), norm_div, norm_mul, hq, hp,
    mul_one, div_one]
  have e : φ g * ih - φ h * ig = (φ g - ig) * ih + ig * (ih - φ h) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, hp, mul_one]
    exact hφ g
  · rw [norm_mul, norm_sub_rev]
    calc ‖ig‖ * ‖φ h - ih‖ ≤ 1 * ‖φ h - ih‖ :=
          mul_le_mul_of_nonneg_right (hπ₁ _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hφ h

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
