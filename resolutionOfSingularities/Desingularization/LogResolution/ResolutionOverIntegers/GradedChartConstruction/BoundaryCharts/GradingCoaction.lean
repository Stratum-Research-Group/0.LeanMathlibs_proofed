import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedTensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.CounitCoaction

open AddMonoidAlgebra

section
variable {Λ D : Type*} [CommRing Λ] [CommRing D] {j : ℕ} (𝒜 : (Fin j → ℤ) → AddSubgroup Λ) [GradedRing 𝒜]

noncomputable def coaction (g : Λ →+* D) : Λ →+* AddMonoidAlgebra D (Fin j → ℤ) :=
  (DirectSum.toSemiring (fun γ => (singleAddHom γ).comp (g.toAddMonoidHom.comp (𝒜 γ).subtype))
    (by simp [one_def]) (fun {i i'} ai aj => by
      simp [single_mul_single])).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem coaction_of_mem (g : Λ →+* D) {γ : Fin j → ℤ} {x : Λ} (hx : x ∈ 𝒜 γ) :
    coaction 𝒜 g x = single γ (g x) := by
  simp only [coaction, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have h : (DirectSum.decomposeRingEquiv 𝒜) x = DirectSum.decompose 𝒜 x := rfl
  rw [h, DirectSum.decompose_of_mem 𝒜 hx, DirectSum.toSemiring_of]
  rfl

noncomputable def quotientCoaction (FF : Λ) (hFF : FF ∈ 𝒜 0) :
    Λ ⧸ Ideal.span {FF} →+* AddMonoidAlgebra (Λ ⧸ Ideal.span {FF}) (Fin j → ℤ) :=
  Ideal.Quotient.lift _ (coaction 𝒜 (Ideal.Quotient.mk _)) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, coaction_of_mem 𝒜 _ hFF, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self FF),
      single_zero, mul_zero])

theorem quotientCoaction_mk (FF : Λ) (hFF : FF ∈ 𝒜 0) (x : Λ) :
    quotientCoaction 𝒜 FF hFF (Ideal.Quotient.mk _ x) = coaction 𝒜 (Ideal.Quotient.mk _) x := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.CounitCoaction
