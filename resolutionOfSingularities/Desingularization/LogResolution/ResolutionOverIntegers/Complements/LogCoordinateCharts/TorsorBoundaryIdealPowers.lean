import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isLocalRing_comapBase {R' : Subalgebra k K'} (hR : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases hR _ hx with h | h
  · exact Or.inl (RadiusTorsor.isUnitIn_comapBase_iff.2 h)
  · right
    apply RadiusTorsor.isUnitIn_comapBase_iff.2
    rw [map_sub, map_one]
    exact h

variable [FaithfulSMul k K] [FaithfulSMul k K']

theorem boundaryIdeal_generated_by_pow_of_isTorsorOf (hb : ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {F' : EquivariantBoundaryVariety k K' (j + 1)}
    {r : ℕ} {T : K'} (ht : IsRadiusTorsorFrame F F.X F.π unitIdeal r T F') {R' : Subalgebra k K'} (hR' : R' ∈ F'.X) :
    (∀ f ∈ F'.π R', ∃ c ∈ R', f = c * T ^ r) ∧ T ^ r ∈ F'.π R' := by
  obtain ⟨-, -, hX', hπ', -, -, -, hu⟩ := ht
  have hR'2 := hR'
  rw [hX'] at hR'2
  obtain ⟨A, m₁, m₂, hD, hRs⟩ := hR'2
  have hU := hu A m₁ m₂ hD R' hRs
  have hRl : IsLocalSubalgebra R' := (hb.spec_iff.1 hRs).1
  have hdl : IsLocalSubalgebra (comapBase (K := K) R') := isLocalRing_comapBase hRl
  have hAd : A ≤ comapBase (K := K) R' := fun a ha =>
    RadiusTorsor.le_of_mem_spec hRs (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩)
  obtain ⟨R₃, ⟨hR₃A, hd₃⟩, -⟩ := hb.centre hdl hAd
  have hR₃X := hD.2.2.1 hR₃A
  obtain ⟨hN3, hD3⟩ := hD.2.2.2.2.2.2.2 R₃ hR₃A
  have hm₂R : m₂ ∈ R₃ := RadiusTorsor.le_of_mem_spec hR₃A hD.2.2.2.2.1
  have hm₂U : IsUnitIn R₃ m₂ := RadiusTorsor.isUnitIn_of_one_mem_spanIn hm₂R (by rw [← hD3]; exact R₃.one_mem)
  have hdR : ∀ {c : K}, c ∈ R₃ → algebraMap K K' c ∈ R' := fun hc => hd₃.1 hc
  set u := algebraMap K K' (m₂ / m₁) * T ^ r with hu_def
  have hu0 : u ≠ 0 := hU.2.1
  have hm₁ : m₁ ≠ 0 := by
    intro h; apply hu0; rw [hu_def, h, div_zero, map_zero, zero_mul]
  have hA₁ : algebraMap K K' m₁ ≠ 0 := (map_ne_zero _).2 hm₁
  have hA₂ : algebraMap K K' m₂ ≠ 0 := (map_ne_zero _).2 hm₂U.2.1
  have hTr : T ^ r ≠ 0 := by
    intro h; apply hu0; rw [hu_def, h, mul_zero]
  have key : algebraMap K K' m₁ = (algebraMap K K' m₂ * u⁻¹) * T ^ r := by
    rw [hu_def, map_div₀]; field_simp
  have key2 : T ^ r = (u * algebraMap K K' m₂⁻¹) * algebraMap K K' m₁ := by
    rw [hu_def, map_div₀, map_inv₀]; field_simp
  have hm₁π : algebraMap K K' m₁ ∈ F'.π R' := by
    rw [hπ' R' hR']
    refine Submodule.subset_span ⟨m₁, ⟨R₃, hR₃X, hd₃, Submodule.subset_span ⟨R₃, hR₃X, RadiusTorsor.dominates_refl _, ?_⟩⟩, rfl⟩
    rw [hN3]; exact RadiusTorsor.mem_spanIn_self _ _
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [hπ' R' hR'] at hf
    have hsub : Submodule.span R' (algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R ∧
        f ∈ pullback F.X F.π R}) ≤ Submodule.span R' {T ^ r} := by
      apply Submodule.span_le.2
      rintro _ ⟨g, ⟨R₀, hR₀X, hd₀, hg⟩, rfl⟩
      have h03 : R₀ = R₃ := hv.dom_eq F.var hR₀X hR₃X hdl hd₀ hd₃
      subst h03
      rw [hI.pull_self F.var F.idl hR₀X, hN3] at hg
      obtain ⟨c, hc, rfl⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn hg
      have hcoef : algebraMap K K' c * (algebraMap K K' m₂ * u⁻¹) ∈ R' :=
        R'.mul_mem (hdR hc) (R'.mul_mem (hdR hm₂R) hU.2.2)
      have he : algebraMap K K' (c * m₁) = (⟨_, hcoef⟩ : R') • T ^ r := by
        show _ = algebraMap K K' c * (algebraMap K K' m₂ * u⁻¹) * T ^ r
        rw [map_mul, key]; ring
      rw [he]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact RadiusTorsor.exists_eq_mul_of_mem_spanIn (hsub hf)
  · have hcoef : u * algebraMap K K' m₂⁻¹ ∈ R' := R'.mul_mem hU.1 (hdR hm₂U.2.2)
    rw [key2]
    have hsp : F'.π R' = spanIn R' (F'.π R') := by
      rw [hπ' R' hR']; simp only [pullToExtension, spanIn, Submodule.span_eq]
    rw [hsp]
    exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R') (Submodule.subset_span hm₁π)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
