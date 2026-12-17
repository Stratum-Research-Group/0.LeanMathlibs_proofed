import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.GroundMaximalIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ChartExtension
namespace FieldRangeTransport
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def equivFieldRange (Qb : L →ₐ[k] Ω) : L ≃ₐ[k] Qb.fieldRange := AlgEquiv.ofInjectiveField Qb

def compFieldRangeSymm (Qb ϑ : L →ₐ[k] Ω) : Qb.fieldRange →ₐ[k] Ω := ϑ.comp (equivFieldRange Qb).symm.toAlgHom

theorem compFieldRangeSymm_apply (Qb ϑ : L →ₐ[k] Ω) (x : Qb.fieldRange) (y : L) (h : (x : Ω) = Qb y) : compFieldRangeSymm Qb ϑ x = ϑ y := by
  have e : x = equivFieldRange Qb y := Subtype.ext (by rw [h]; rfl)
  show ϑ ((equivFieldRange Qb).symm x) = ϑ y
  rw [e, AlgEquiv.symm_apply_apply]

theorem mem_adjoin_image_iff (φ : L →ₐ[k] Ω) (s : Set L) {x : Ω} :
    x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' s) ↔ ∃ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s, φ y = x := by
  have e : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' s) =
      (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s).map (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :=
    (AlgHom.map_adjoin (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) s).symm
  rw [e]
  exact Subalgebra.mem_map

theorem mem_localizationAtCenter_of_mem {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {x : Ω} (hx : x ∈ B) : x ∈ localizationAtCenter (normValuation Ω) B :=
  ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩

theorem compFieldRangeSymm_mem_fieldRange (Qb ϑ : L →ₐ[k] Ω) (x : Qb.fieldRange) : compFieldRangeSymm Qb ϑ x ∈ ϑ.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem exists_compFieldRangeSymm_eq (Qb ϑ : L →ₐ[k] Ω) (y : Ω) (hy : y ∈ ϑ.fieldRange) : ∃ x, compFieldRangeSymm Qb ϑ x = y := by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  exact ⟨⟨Qb f, AlgHom.mem_fieldRange.2 ⟨f, rfl⟩⟩, compFieldRangeSymm_apply Qb ϑ _ f rfl⟩

variable (Qb ϑ : L →ₐ[k] Ω) (H₀ H : Finset L)
  (B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hB₀ : B₀ = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Qb f) '' (H₀ : Set L)))
  (hB1 : ∀ x ∈ B₀, ‖x‖ ≤ 1) (hH0 : H₀ ⊆ H) (hH : ∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖)
  (hlt : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
  (F : IntermediateField k Ω) (C' : ValuationChart (normValuation Ω) F)
  (hC' : (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L))))

include hB₀ in
theorem mem_fieldRange_of_mem (x : Ω) (hx : x ∈ B₀) : x ∈ Qb.fieldRange := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact AlgHom.mem_fieldRange.2 ⟨y, rfl⟩

include hB₀ hB1 hH0 hH hlt in
theorem norm_compFieldRangeSymm_le_one_of_mem (x : Qb.fieldRange) (hx : (x : Ω) ∈ B₀) :
    ‖compFieldRangeSymm Qb ϑ x‖ ≤ 1 ∧ (‖(x : Ω)‖ < 1 → ‖compFieldRangeSymm Qb ϑ x‖ < 1) := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [compFieldRangeSymm_apply Qb ϑ x y hyx.symm]
  refine ⟨norm_le_one_of_mem_adjoin ϑ _ (fun h hh => ?_) y hy, fun h1 => hlt y hy (by rw [hyx]; exact h1)⟩
  rw [hH h (hH0 hh)]
  exact hB1 _ (by rw [hB₀]; exact Algebra.subset_adjoin ⟨h, hh, rfl⟩)

include hB₀ hC' in
theorem compFieldRangeSymm_mem_ring_of_mem (x : Qb.fieldRange) (hx : (x : Ω) ∈ B₀) : compFieldRangeSymm Qb ϑ x ∈ C'.R := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [compFieldRangeSymm_apply Qb ϑ x y hyx.symm]
  have : ϑ y ∈ (C'.R : Set Ω) := by rw [hC']; exact mem_localizationAtCenter_of_mem ((mem_adjoin_image_iff ϑ _).2 ⟨y, hy, rfl⟩)
  exact this

include hB₀ hC' in
theorem exists_eq_div_compFieldRangeSymm_of_mem_ring (y : Ω) (hy : y ∈ C'.R) : ∃ g h : Qb.fieldRange, (g : Ω) ∈ B₀ ∧ (h : Ω) ∈ B₀ ∧
    ‖compFieldRangeSymm Qb ϑ h‖ = 1 ∧ y = compFieldRangeSymm Qb ϑ g / compFieldRangeSymm Qb ϑ h := by
  have hy' : y ∈ (C'.R : Set Ω) := hy
  rw [hC'] at hy'
  obtain ⟨g', hg', h', hh', hw, rfl⟩ := hy'
  obtain ⟨g0, hg0, rfl⟩ := (mem_adjoin_image_iff ϑ _).1 hg'
  obtain ⟨h0, hh0, rfl⟩ := (mem_adjoin_image_iff ϑ _).1 hh'
  refine ⟨⟨Qb g0, AlgHom.mem_fieldRange.2 ⟨g0, rfl⟩⟩, ⟨Qb h0, AlgHom.mem_fieldRange.2 ⟨h0, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hB₀]; exact (mem_adjoin_image_iff Qb _).2 ⟨g0, hg0, rfl⟩
  · rw [hB₀]; exact (mem_adjoin_image_iff Qb _).2 ⟨h0, hh0, rfl⟩
  · rw [compFieldRangeSymm_apply Qb ϑ _ h0 rfl]; exact norm_eq_one_of_normValuation_eq_one hw
  · exact (congrArg₂ (· / ·) (compFieldRangeSymm_apply Qb ϑ _ g0 rfl) (compFieldRangeSymm_apply Qb ϑ _ h0 rfl)).symm

end
end FieldRangeTransport
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
