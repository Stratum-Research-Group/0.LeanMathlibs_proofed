import Foliation.Curves.GaloisCharts.ResolutionDerivationStability
import Foliation.Curves.GaloisCharts.ResolutionLiftOfAutomorphism

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] (hF : HasFractionField k Dd)
  (V : (ruleResolutionSeq R k Dd hD).top.Opens) (h : genericPoint (ruleResolutionSeq R k Dd hD).top ∈ V)

theorem base_le_modelOpenRing : Dd ≤ AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h := by
  intro d hd
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  have hle : V ≤ (ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens) := fun _ _ => trivial
  exact ⟨_, sectionsToField_appLE_base R hR k Dd hD hF V hle ⟨d, hd⟩⟩

theorem modelOpenRing_smooth (hV : IsAffineOpen V) : Algebra.Smooth k (AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h) := by
  set M := resolutionTopModel R hR k Dd hD hF
  have hs : Smooth M.s := (ruleResolutionSeq_isResolution R k Dd hD hR).1
  have H := HasRingHomProperty.appLE (P := @Smooth) M.s hs ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  have hsm : (AffineCharts.baseFieldToSections M V).Smooth := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)) H
  let _ : Algebra k Γ((ruleResolutionSeq R k Dd hD).top, V) := (AffineCharts.baseFieldToSections M V).toAlgebra
  have : Algebra.Smooth k Γ((ruleResolutionSeq R k Dd hD).top, V) := hsm
  let ψk : Γ((ruleResolutionSeq R k Dd hD).top, V) →ₐ[k] L := { AffineCharts.sectionsToField M V h with commutes' := AffineCharts.sectionsToField_baseFieldToSections M V h }
  have hA : AffineCharts.chartSubalgebra M V h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective ψk (AffineCharts.sectionsToField_injective M V h))

theorem modelOpenRing_derivation_stable (hG : IsFunctorialEquivariantResolutionRule R) (hI : IsIntegrallyClosed Dd) (hV : IsAffineOpen V)
    (δ : Derivation k L L) (hδ : ∀ a ∈ Dd, δ a ∈ Dd) :
    ∀ a ∈ AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h, δ a ∈ AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h := by
  obtain ⟨θ, hθ⟩ := exists_schemeDerivation_spec_of_derivation k Dd δ hδ
  obtain ⟨θt, hθt⟩ := exists_schemeDerivation_lift_resolutionTop R k Dd hD hG hI θ
  haveI : Nonempty (⟨V, hV⟩ : (ruleResolutionSeq R k Dd hD).top.affineOpens).1 := ⟨⟨_, h⟩⟩
  rintro _ ⟨s, rfl⟩
  exact ⟨θt.der ⟨V, hV⟩ s, (sectionsToField_lift_derivation_eq R hR k Dd hD hF δ hδ θ hθ θt hθt ⟨V, hV⟩ s).symm⟩

theorem mem_modelOpenRing_of_eq (W : (ruleResolutionSeq R k Dd hD).top.Opens) (hW : W = V) (h' : genericPoint (ruleResolutionSeq R k Dd hD).top ∈ W)
    (t : Γ((ruleResolutionSeq R k Dd hD).top, W)) :
    AffineCharts.sectionsToField (resolutionTopModel R hR k Dd hD hF) W h' t ∈ AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h := by
  subst hW
  exact ⟨t, rfl⟩

theorem modelOpenRing_map_le_of_lift (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd)
    (τ : (ruleResolutionSeq R k Dd hD).top ≅ (ruleResolutionSeq R k Dd hD).top)
    (hτ : τ.hom ≫ (ruleResolutionSeq R k Dd hD).topMap = (ruleResolutionSeq R k Dd hD).topMap ≫ specRestrictAlgEquiv Dd σ hσ)
    (hVτ : τ.hom ⁻¹ᵁ V = V) :
    (AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h).map σ.toAlgHom ≤ AffineCharts.chartSubalgebra (resolutionTopModel R hR k Dd hD hF) V h := by
  rintro _ ⟨z, ⟨s, rfl⟩, rfl⟩
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  have h' : genericPoint (ruleResolutionSeq R k Dd hD).top ∈ τ.hom ⁻¹ᵁ V := by rw [hVτ]; exact h
  haveI : Nonempty (τ.hom ⁻¹ᵁ V) := ⟨⟨_, h'⟩⟩
  have hE := congrArg (fun g => g ((ruleResolutionSeq R k Dd hD).top.germToFunctionField V s))
    (functionFieldTopToField_comp_functionFieldMapOfGenericPoint R hR k Dd hD hF σ hσ τ hτ)
  simp only [RingHom.comp_apply] at hE
  rw [functionFieldMapOfGenericPoint_germ τ.hom (resolutionTop_iso_genericPoint R k Dd hD τ) V s] at hE
  have key : σ.toAlgHom (AffineCharts.sectionsToField (resolutionTopModel R hR k Dd hD hF) V h s) =
      AffineCharts.sectionsToField (resolutionTopModel R hR k Dd hD hF) (τ.hom ⁻¹ᵁ V) h' (τ.hom.app V s) := hE.symm
  convert mem_modelOpenRing_of_eq R hR k Dd hD hF V h _ hVτ h' (τ.hom.app V s) using 1
  exact key

end

end Foliation.Curves.GaloisCharts
