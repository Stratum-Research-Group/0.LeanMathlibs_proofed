import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.PullbackChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {L : IntermediateField k Ω}

theorem mem_of_isAffineModel {B : Subalgebra k Ω} (hB : IsAffineModel w L B) : ∀ f ∈ B, f ∈ L := by
  intro f hf
  exact (hB.2.2 f).2 ⟨f, hf, 1, B.one_mem, by simp⟩

theorem mem_of_mem_localRing (C : MonomialChart w L) : ∀ f ∈ C.R, f ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  intro f hf
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  exact div_mem (mem_of_isAffineModel hB g hg) (mem_of_isAffineModel hB h hh)

theorem le_one_of_mem_localRing (C : MonomialChart w L) : ∀ f ∈ C.R, w f ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  intro f hf
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := this
  rw [map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem inv_mem_localRing_of_eq_one (C : MonomialChart w L) : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := by
  obtain ⟨B, hB, hR⟩ := C.aff
  intro f hf hf1
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := this
  have hg1 : w g = 1 := by
    rw [map_div₀, h1, div_one] at hf1
    exact hf1
  have : (g / h)⁻¹ ∈ (C.R : Set Ω) := by
    rw [hR, inv_div]
    exact ⟨h, hh, g, hg, hg1, rfl⟩
  exact this

theorem eq_one_of_mem_localRing_of_inv_mem (C : MonomialChart w L) {f : Ω} (hf : f ∈ C.R) (hf' : f⁻¹ ∈ C.R) (h0 : f ≠ 0) : w f = 1 := by
  have h1 := le_one_of_mem_localRing C f hf
  have h2 := le_one_of_mem_localRing C _ hf'
  have : w f * w f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  rw [map_inv₀] at h2 this
  have hw0 : w f ≠ 0 := by simpa using h0
  have : 1 ≤ w f := by
    by_contra hlt
    push Not at hlt
    have : 1 < (w f)⁻¹ := one_lt_inv_iff₀.2 ⟨pos_iff_ne_zero.2 hw0, hlt⟩
    exact absurd h2 (not_le.2 this)
  exact le_antisymm h1 this

theorem mem_localRing_of_mem (C : MonomialChart w L) {B : Subalgebra k Ω} (hR : (C.R : Set Ω) = localizationSetAtCenter w B) : ∀ f ∈ B, f ∈ C.R := by
  intro f hf
  have : f ∈ (C.R : Set Ω) := by
    rw [hR]
    exact ⟨f, hf, 1, B.one_mem, by simp, by simp⟩
  exact this
end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (z : Ω) : ((normValuation Ω z : ℝ≥0) : ℝ) = ‖z‖ := rfl

noncomputable def partialInv (P : K →ₐ[k] Ω) (z : Ω) : K := Function.invFun P z

theorem map_partialInv_of_exists (P : K →ₐ[k] Ω) {z : Ω} (hz : ∃ f, P f = z) : P (partialInv P z) = z :=
  Function.invFun_eq hz

theorem toFun_eq_normValuation_map {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (f : K) : η.v f = ((normValuation Ω (P f) : ℝ≥0) : ℝ) := by
  rw [normValuation_apply, hP.2]
end
end Desingularization.SemistableReduction.CubeTranslations.PullbackChart
