import Foliation.AllRanks.Global.Assembly.BoundaryPrimeOnChart

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

theorem principalizedSpecSectionsEmbedding_blowupLift_eq_aut (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    [Nonempty V] [Nonempty (τ.hom ⁻¹ᵁ V)] (s : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)) :
    σ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V s) = principalizedSpecSectionsEmbedding R hR P k D hD f hf hP (τ.hom ⁻¹ᵁ V) (τ.hom.app V s) := by
  have hE := congrArg (fun g => g ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField V s))
    (principalizedSpecFunctionFieldEmbedding_comp_functionFieldMapOfGenericPoint R hR P k D hD f hf hP σ hσ τ hτ)
  simp only [RingHom.comp_apply] at hE
  rw [Curves.GaloisCharts.functionFieldMapOfGenericPoint_germ τ.hom (principalizationOfResolvedSpec_iso_genericPoint R hR P k D hD f hf hP τ) V s] at hE
  exact hE.symm

theorem principalizedSpecSectionsEmbedding_res (V W : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) [Nonempty V] [Nonempty W] (hWV : W ≤ V)
    (t : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)) :
    principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hWV).op).hom t) =
                                      principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V t := by
  show principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField W).hom
      (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hWV).op).hom t)) =
    principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField V).hom t)
  congr 1
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

end

theorem liftPreservesBoundaryOnChart : LiftPreservesBoundaryOnChart.{u} := by
  intro R hR P k _ _ E _ _ D hD f hf _ hP _ σ hσ τ hτ hdiv V hV h hVτ s hs l
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  set W := τ.hom ⁻¹ᵁ V with hWdef
  have hW : IsAffineOpen W := hV.preimage τ.hom
  have hgW : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ W := by rw [hVτ]; exact h
  haveI : Nonempty W := ⟨⟨_, hgW⟩⟩
  have hWV : W ≤ V := hVτ.le
  have hle1 : τ.hom ''ᵁ W ≤ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hI : IsAffineOpen (τ.hom ''ᵁ W) := hW.image_of_isOpenImmersion τ.hom
  set Dv := (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l with hDvdef
  have hDv : Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors := List.mem_iff_get.2 ⟨l, rfl⟩
  have hcm : ∀ b, b ∈ Dv.ideal ⟨W, hW⟩ ↔ (τ.hom.appIso W).inv.hom b ∈ Dv.ideal ⟨τ.hom ''ᵁ W, hI⟩ := by
    intro b
    have e := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion Dv τ.hom ⟨W, hW⟩
    rw [hdiv Dv hDv] at e
    rw [e]
    rfl
  have hgI : Dv.ideal ⟨τ.hom ''ᵁ W, hI⟩ =
      Ideal.span {((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hle1).op).hom (s l)} := by
    rw [← Scheme.IdealSheafData.map_ideal Dv (U := ⟨τ.hom ''ᵁ W, hI⟩) (V := ⟨V, hV⟩) hle1, hs l, Ideal.map_span,
      Set.image_singleton]
    rfl
  have hgW' : Dv.ideal ⟨W, hW⟩ =
      Ideal.span {((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hWV).op).hom (s l)} := by
    rw [← Scheme.IdealSheafData.map_ideal Dv (U := ⟨W, hW⟩) (V := ⟨V, hV⟩) hWV, hs l, Ideal.map_span,
      Set.image_singleton]
    rfl
  have hai : (τ.hom.appIso W).inv.hom (τ.hom.app V (s l)) =
      ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hle1).op).hom (s l) := by
    have := congrArg (fun φ => φ.hom (s l)) (Scheme.Hom.app_appIso_inv τ.hom V)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    exact this
  have h1 : τ.hom.app V (s l) ∈ Dv.ideal ⟨W, hW⟩ := by
    rw [hcm, hai, hgI]
    exact Ideal.subset_span rfl
  rw [hgW', Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hWV).op).hom (s l) ∈ Dv.ideal ⟨W, hW⟩ := by
    rw [hgW']
    exact Ideal.subset_span rfl
  rw [hcm, hgI, Ideal.mem_span_singleton'] at h2
  obtain ⟨c2, hc2⟩ := h2
  have hbij := ConcreteCategory.bijective_of_isIso (τ.hom.appIso W).inv
  obtain ⟨d, hd⟩ := hbij.2 c2
  have h3 : ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hWV).op).hom (s l) = d * τ.hom.app V (s l) := by
    apply hbij.1
    show (τ.hom.appIso W).inv.hom _ = (τ.hom.appIso W).inv.hom (d * τ.hom.app V (s l))
    rw [map_mul, hai]
    rw [show (τ.hom.appIso W).inv.hom d = c2 from hd]
    exact hc2.symm
  have hσx : σ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l)) =
      principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W c * principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l) := by
    rw [principalizedSpecSectionsEmbedding_blowupLift_eq_aut R hR P k D hD f hf hP V σ hσ τ hτ (s l), ← hc, map_mul,
      principalizedSpecSectionsEmbedding_res R hR P k D hD f hf hP V W hWV]
  have hx : principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l) =
      principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W d * σ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l)) := by
    rw [principalizedSpecSectionsEmbedding_blowupLift_eq_aut R hR P k D hD f hf hP V σ hσ τ hτ (s l), ← map_mul, ← h3,
      principalizedSpecSectionsEmbedding_res R hR P k D hD f hf hP V W hWV]
  show ∃ w : openSectionsSubalgebra R hR P k D hD f hf hP V h, IsUnit w ∧
    σ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l)) = (w : E) * principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l)
  by_cases hx0 : principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l) = 0
  · refine ⟨1, isUnit_one, ?_⟩
    rw [hx0, map_zero, mul_zero]
  · have ha := mem_openSectionsSubalgebra_of_eq R hR P k D hD f hf hP V W h hVτ c
    have hb := mem_openSectionsSubalgebra_of_eq R hR P k D hD f hf hP V W h hVτ d
    have hba : principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W d * principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W c = 1 := by
      have e1 : principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l) =
          (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W d * principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W c) *
            principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l) := by
        rw [mul_assoc, ← hσx]
        exact hx
      exact mul_right_cancel₀ hx0 (e1.symm.trans (one_mul _).symm)
    refine ⟨⟨_, ha⟩, ⟨⟨⟨_, ha⟩, ⟨_, hb⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩, hσx⟩
    · show principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W c * principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W d = 1
      rw [mul_comm]
      exact hba
    · exact hba

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsSmoothStableCover_of_principal_snc (h1 : PrincipalAffineNeighbourhoodExists.{u}) (h4 : GeneratorsSncOnChart.{u}) : ResolvedLocalRingsSmoothStableCover.{u} :=
  resolvedLocalRingsSmoothStableCover_of_chartStatements h1 boundaryPrimeCriterionOnChart liftPreservesBoundaryOnChart h4

end Foliation.AllRanks.Global.Assembly
