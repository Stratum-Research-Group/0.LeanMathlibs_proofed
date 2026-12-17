import Foliation.Curves.GaloisCharts.ResolutionAsModelOfField

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts Desingularization.SemistableReduction.SchemeModels Compat.Regularity

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L)

theorem algEquiv_apply_mem_of_map_eq (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) (d : Dd) : σ d ∈ Dd := by
  have h : σ.toAlgHom (d : L) ∈ Dd.map σ.toAlgHom := Subalgebra.mem_map.2 ⟨d, d.2, rfl⟩
  rw [hσ] at h
  exact h

theorem subalgebra_map_symm_eq_of_map_eq (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) : Dd.map σ.symm.toAlgHom = Dd := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    rw [← hσ] at hy
    obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
    simpa using hz
  · intro hx
    refine Subalgebra.mem_map.2 ⟨σ x, ?_, by simp⟩
    exact algEquiv_apply_mem_of_map_eq Dd σ hσ ⟨x, hx⟩

def restrictAlgEquivOfMapEq (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) : Dd ≃+* Dd where
  toFun d := ⟨σ d, algEquiv_apply_mem_of_map_eq Dd σ hσ d⟩
  invFun d := ⟨σ.symm d, algEquiv_apply_mem_of_map_eq Dd σ.symm (subalgebra_map_symm_eq_of_map_eq Dd σ hσ) d⟩
  left_inv d := Subtype.ext (by simp)
  right_inv d := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem restrictAlgEquivOfMapEq_apply (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) (d : Dd) :
    ((restrictAlgEquivOfMapEq Dd σ hσ d : Dd) : L) = σ d := rfl

noncomputable abbrev specRestrictAlgEquiv (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) : Spec (.of Dd) ⟶ Spec (.of Dd) :=
  Spec.map (restrictAlgEquivOfMapEq Dd σ hσ).toCommRingCatIso.hom

theorem specRestrictAlgEquiv_comp_specStructureMap (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) :
    specRestrictAlgEquiv Dd σ hσ ≫ specStructureMap k Dd = specStructureMap k Dd := by
  unfold specRestrictAlgEquiv specStructureMap
  rw [← Spec.map_comp]
  congr 1
  ext c
  exact σ.commutes c

theorem specRestrictAlgEquiv_appTop (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) (d : Dd) :
    (specRestrictAlgEquiv Dd σ hσ).appTop ((Scheme.ΓSpecIso (.of Dd)).inv d) =
      (Scheme.ΓSpecIso (.of Dd)).inv (restrictAlgEquivOfMapEq Dd σ hσ d) := by
  have := congrArg (fun g => g.hom d) (Scheme.ΓSpecIso_inv_naturality (restrictAlgEquivOfMapEq Dd σ hσ).toCommRingCatIso.hom)
  exact this.symm

end

theorem blowupSeq_exists_topIso_of_pullbackIso {X : Scheme.{u}} (s : Hironaka.BlowupSeq X) (φ : X ⟶ X) [IsIso φ] (m : ℕ) (hm : m = s.length)
    (E : s.top ≅ pullback φ (s.structMap m)) (hE : E.hom ≫ pullback.fst φ (s.structMap m) = s.topMap) :
    ∃ τ : s.top ≅ s.top, τ.hom ≫ s.topMap = s.topMap ≫ φ := by
  subst hm
  refine ⟨E ≪≫ asIso (pullback.snd φ (s.structMap s.length)), ?_⟩
  change E.hom ≫ pullback.snd φ (s.structMap s.length) ≫ s.structMap s.length = s.topMap ≫ φ
  rw [← pullback.condition, ← Category.assoc, hE]

section
variable (R : Hironaka.ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k] {L : Type u} [Field L] [Algebra k L]
  (Dd : Subalgebra k L) (hD : Dd.FG)

theorem exists_resolutionTop_lift_of_algEquiv (hSm : Hironaka.IsSmoothOfRelDimFunctorial R) (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) :
    ∃ τ : (ruleResolutionSeq R k Dd hD).top ≅ (ruleResolutionSeq R k Dd hD).top,
      τ.hom ≫ (ruleResolutionSeq R k Dd hD).topMap = (ruleResolutionSeq R k Dd hD).topMap ≫ specRestrictAlgEquiv Dd σ hσ := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  have h := hSm k (Spec (.of Dd)) (Spec (.of Dd)) (specStructureMap k Dd) (specStructureMap k Dd) (specRestrictAlgEquiv Dd σ hσ) 0
    (specRestrictAlgEquiv_comp_specStructureMap Dd σ hσ)
  obtain ⟨r, e, -, -, hlen, -, hfst, -, -⟩ := h
  exact blowupSeq_exists_topIso_of_pullbackIso (ruleResolutionSeq R k Dd hD) (specRestrictAlgEquiv Dd σ hσ) _ hlen (e _ le_rfl) (hfst _ le_rfl)

end

theorem stalkToFunctionField_comp_functionFieldMapOfGenericPoint_eq_stalkMap {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (π : Y ⟶ X)
    (hη : π (genericPoint Y) = genericPoint X) (y : Y) :
    stalkToFunctionField (π y) ≫ functionFieldMapOfGenericPoint π hη = π.stalkMap y ≫ stalkToFunctionField y := by
  unfold functionFieldMapOfGenericPoint stalkToFunctionField
  rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
  exact Scheme.Hom.stalkSpecializes_stalkMap π _ _ _

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] (hF : HasFractionField k Dd)
  (σ : L ≃ₐ[k] L) (hσ : Dd.map σ.toAlgHom = Dd) (τ : (ruleResolutionSeq R k Dd hD).top ≅ (ruleResolutionSeq R k Dd hD).top)
  (hτ : τ.hom ≫ (ruleResolutionSeq R k Dd hD).topMap = (ruleResolutionSeq R k Dd hD).topMap ≫ specRestrictAlgEquiv Dd σ hσ)

theorem resolutionTop_iso_genericPoint (τ : (ruleResolutionSeq R k Dd hD).top ≅ (ruleResolutionSeq R k Dd hD).top) :
    τ.hom (genericPoint (ruleResolutionSeq R k Dd hD).top) = genericPoint (ruleResolutionSeq R k Dd hD).top :=
  map_genericPoint_of_isIso_restrict τ.hom ⊤ ⟨genericPoint _, trivial⟩ inferInstance

include hτ in

theorem functionFieldTopToField_comp_functionFieldMapOfGenericPoint :
    (functionFieldTopToField R hR k Dd hD hF).comp (functionFieldMapOfGenericPoint τ.hom (resolutionTop_iso_genericPoint R k Dd hD τ)).hom =
      (σ : L →+* L).comp (functionFieldTopToField R hR k Dd hD hF) := by
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (τ.hom ⁻¹ᵁ (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  have h := functionFieldTopToField_unique R hR k Dd hD hF
    ((σ.symm : L →+* L).comp ((functionFieldTopToField R hR k Dd hD hF).comp (functionFieldMapOfGenericPoint τ.hom (resolutionTop_iso_genericPoint R k Dd hD τ)).hom)) ?_
  · ext x
    have := congrArg (fun g => σ (g x)) h
    simpa using this
  · intro d
    simp only [RingHom.comp_apply]
    rw [functionFieldMapOfGenericPoint_germ τ.hom (resolutionTop_iso_genericPoint R k Dd hD τ) ⊤]
    have h1 : τ.hom.app ⊤ ((ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d)) =
        (ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv (restrictAlgEquivOfMapEq Dd σ hσ d)) := by
      have := congrArg (fun g => g.appTop.hom ((Scheme.ΓSpecIso (.of Dd)).inv d)) hτ
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at this
      rw [specRestrictAlgEquiv_appTop] at this
      exact this
    change (σ.symm : L →+* L) (functionFieldTopToField R hR k Dd hD hF ((ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤
      (τ.hom.app ⊤ ((ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d))))) = d
    rw [h1, functionFieldTopToField_germ]
    simp

theorem stalkImage_resolutionTop_eq_range (y : (ruleResolutionSeq R k Dd hD).top) : stalkImage y = Set.range (stalkToFunctionField y).hom := rfl

include hτ in

theorem resolutionTopModel_pt_lift_map (y : (ruleResolutionSeq R k Dd hD).top) :
    ((resolutionTopModel R hR k Dd hD hF).stalkSubalgebra (τ.hom y)).map σ.toAlgHom = (resolutionTopModel R hR k Dd hD hF).stalkSubalgebra y := by
  apply SetLike.coe_injective
  rw [Subalgebra.coe_map, resolutionTopModel_pt_coe, resolutionTopModel_pt_coe, stalkImage_resolutionTop_eq_range, stalkImage_resolutionTop_eq_range]
  have hsurj : Function.Surjective (τ.hom.stalkMap y).hom :=
    ((ConcreteCategory.isIso_iff_bijective (τ.hom.stalkMap y)).mp inferInstance).2
  have hE := functionFieldTopToField_comp_functionFieldMapOfGenericPoint R hR k Dd hD hF σ hσ τ hτ
  have hT := stalkToFunctionField_comp_functionFieldMapOfGenericPoint_eq_stalkMap τ.hom (resolutionTop_iso_genericPoint R k Dd hD τ) y
  have key : ∀ a, σ (functionFieldTopToField R hR k Dd hD hF ((stalkToFunctionField (τ.hom y)).hom a)) =
      functionFieldTopToField R hR k Dd hD hF ((stalkToFunctionField y).hom ((τ.hom.stalkMap y).hom a)) := by
    intro a
    have h2 := congrArg (fun g => (functionFieldTopToField R hR k Dd hD hF) (g.hom a)) hT
    have h3 := congrArg (fun g => g ((stalkToFunctionField (τ.hom y)).hom a)) hE
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2 h3
    rw [← h2, h3]
    rfl
  ext z
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨w, ⟨b, ⟨a, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (key a).symm⟩
  · rintro ⟨b, ⟨c, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := hsurj c
    exact ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, key a⟩

end

end Foliation.Curves.GaloisCharts
