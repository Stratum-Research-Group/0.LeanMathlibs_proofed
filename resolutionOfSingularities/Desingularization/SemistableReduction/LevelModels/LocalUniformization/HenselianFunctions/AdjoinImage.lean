import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExistsGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem adjoin_image_eq_map {L : IntermediateField k Ω} (H₀ : Finset L) (φ : L →ₐ[k] Ω) :
    Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' (H₀ : Set L)) = (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L)).map (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :=
  (AlgHom.map_adjoin (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) _).symm

theorem exists_mem_adjoin_of_mem_adjoin_image {L : IntermediateField k Ω} {H₀ : Finset L} {φ : L →ₐ[k] Ω} {z : Ω}
    (hz : z ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' (H₀ : Set L))) : ∃ z' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L), φ z' = z := by
  rw [adjoin_image_eq_map] at hz
  exact Subalgebra.mem_map.1 hz

theorem map_mem_adjoin_image {L : IntermediateField k Ω} {H₀ : Finset L} (φ : L →ₐ[k] Ω) {z' : L}
    (hz : z' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L)) : φ z' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' (H₀ : Set L)) := by
  rw [adjoin_image_eq_map]
  exact Subalgebra.mem_map.2 ⟨z', hz, rfl⟩

theorem mem_ring_of_mem_adjoin_image (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) {f : Ω}
    (hf : f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) : f ∈ Z.R₁.R := by
  have h : f ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) :=
    mem_localizationAtCenter_of_mem hf
  rw [← hG] at h
  exact h

theorem isAffineModelImageGenerators : IsAffineModelImageGenerators (X := X) (Y := Y) := by
  intro Z H₀ hG ϑ hK
  refine ⟨⟨H₀.image (fun f => ϑ f), by simp⟩, ?_, ?_⟩
  · intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      have h1 : normValuation Ω (ϑ h) = normValuation Ω (Z.Qb h) := by
        rw [normValuation_apply, normValuation_apply]
        exact NNReal.eq (by simpa using hK h hh)
      rw [h1]
      exact normValuation_le_one_of_mem_ring _ (mem_ring_of_mem_adjoin_image Z hG (Algebra.subset_adjoin ⟨h, hh, rfl⟩))
    | algebraMap c => exact normValuation_le_one_of_mem_ring _ (Z.R₁.R.algebraMap_mem c)
    | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_le_one' hx hy
  · intro f
    constructor
    · intro hf
      obtain ⟨a0, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      obtain ⟨B, ⟨-, -, hfrac⟩, hR⟩ := Z.R₁.aff
      obtain ⟨g, hg, h, hh, hgh⟩ := (hfrac (Z.Qb a0)).1 (AlgHom.mem_fieldRange.2 ⟨a0, rfl⟩)
      have hgR : g ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
        rw [← hG]
        show g ∈ (Z.R₁.R : Set Ω)
        rw [hR]
        exact mem_localizationAtCenter_of_mem hg
      have hhR : h ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
        rw [← hG]
        show h ∈ (Z.R₁.R : Set Ω)
        rw [hR]
        exact mem_localizationAtCenter_of_mem hh
      obtain ⟨g1, hg1, h1, hh1, hw1, rfl⟩ := hgR
      obtain ⟨g2, hg2, h2, hh2, hw2, rfl⟩ := hhR
      obtain ⟨g1', hg1', rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hg1
      obtain ⟨h1', hh1', rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hh1
      obtain ⟨g2', hg2', rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hg2
      obtain ⟨h2', hh2', rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hh2
      have hh1n : h1' ≠ 0 := by
        rintro rfl
        simp at hw1
      have hh2n : h2' ≠ 0 := by
        rintro rfl
        simp at hw2
      by_cases hg2n : g2' = 0
      · subst hg2n
        have ha : a0 = 0 := by
          have hz : Z.Qb a0 = 0 := by rw [hgh]; simp
          exact (map_eq_zero_iff _ Z.Qb.toRingHom.injective).1 hz
        subst ha
        exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
      have heq : a0 = (g1' * h2') / (h1' * g2') := by
        apply Z.Qb.toRingHom.injective
        change Z.Qb a0 = Z.Qb ((g1' * h2') / (h1' * g2'))
        rw [hgh, map_div₀, map_mul, map_mul]
        rw [div_div_div_eq]
      refine ⟨ϑ (g1' * h2'), map_mem_adjoin_image ϑ (mul_mem hg1' hh2'), ϑ (h1' * g2'),
        map_mem_adjoin_image ϑ (mul_mem hh1' hg2'), ?_⟩
      rw [heq, map_div₀]
    · rintro ⟨g, hg, h, hh, rfl⟩
      have hle : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)) ≤ ϑ.fieldRange.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
        apply Algebra.adjoin_le
        rintro _ ⟨h, -, rfl⟩
        exact AlgHom.mem_fieldRange.2 ⟨h, rfl⟩
      exact div_mem (hle hg) (hle hh)

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
