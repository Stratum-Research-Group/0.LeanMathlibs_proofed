import Foliation.AllRanks.Global.Assembly.PrincipalizedSpec
import Foliation.AllRanks.Global.Assembly.PrincipalizationClauses

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

theorem mem_principalizedResolutionLocalRings_iff_stalkImage (O : Subalgebra k E) :
    O ∈ principalizedResolutionLocalRings R P k D hD f ↔
      ∃ y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, (O : Set E) = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y := by
  unfold principalizedResolutionLocalRings
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, _, hI, _, e, he, y, hy⟩
    have := principalizedSpecFunctionFieldEmbedding_unique R hR P k D hD f hf hP e he
    subst this
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
    haveI := specResolutionSeq_smooth R hR k D hD
    haveI := specResolutionSeq_isProper R hR k D hD
    have lftS : LocallyOfFiniteType ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) := inferInstance
    have qcS : QuasiCompact ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) := inferInstance
    exact ⟨specResolutionSeq_smooth R hR k D hD, lftS, qcS, specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf, ‹_›,
      principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP, principalizedSpecFunctionFieldEmbedding_germ R hR P k D hD f hf hP, y, hy⟩

theorem base_le_of_mem_principalizedResolutionLocalRings (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f) : D ≤ O := by
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O).1 hO
  intro d hd
  show d ∈ (O : Set E)
  rw [hy]
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  refine ⟨(principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤
    (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop
      ((Scheme.ΓSpecIso (.of D)).inv ⟨d, hd⟩)), ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField
      (X := (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) (U := ⊤) (Set.mem_univ y) _⟩, ?_⟩
  exact principalizedSpecFunctionFieldEmbedding_germ R hR P k D hD f hf hP ⟨d, hd⟩

theorem exists_div_of_mem_principalizedResolutionLocalRings (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f) (z : E) (hz : z ∈ O) :
    ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b := by
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O).1 hO
  have h : z ∈ (O : Set E) := hz
  rw [hy] at h
  obtain ⟨w, -, rfl⟩ := h
  exact principalizedSpecFunctionFieldEmbedding_exists_div R hR P k D hD f hf hP w

theorem isRegularLocalRing_of_mem_principalizedResolutionLocalRings (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f) : IsRegularLocalRing O := by
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O).1 hO
  have hsm := (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).smooth
  haveI := Hironaka.isRegularLocalRing_stalk_of_smooth' _ hsm y
  let φ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.stalk y →+* E :=
    (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).comp
      (algebraMap ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.stalk y) (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField)
  have hinj : Function.Injective φ := (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).injective.comp
    (IsFractionRing.injective ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.stalk y)
      (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField)
  have hrange : ∀ a, φ a ∈ O := fun a => by
    show φ a ∈ (O : Set E)
    rw [hy]
    exact ⟨_, ⟨a, rfl⟩, rfl⟩
  let ψ := φ.codRestrict O hrange
  have hbij : Function.Bijective ψ := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    have h : z ∈ (O : Set E) := hz
    rw [hy] at h
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := h
    exact ⟨a, rfl⟩
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective ψ hbij)

noncomputable abbrev principalizedSpecStructureMap : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ⟶ Spec (.of k) :=
  (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D)

theorem principalizedSpecFunctionFieldEmbedding_algebraMap (c : k) :
    haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤
                                           ((principalizedSpecStructureMap R hR P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = algebraMap k E c := by
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have e1 : (principalizedSpecStructureMap R hR P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of k)).inv c) =
      ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop
        ((Scheme.ΓSpecIso (.of D)).inv (algebraMap k D c)) := by
    rw [← Curves.GaloisCharts.specStructureMap_appTop_algebraMap k D c]
    rfl
  rw [e1, principalizedSpecFunctionFieldEmbedding_germ]
  rfl

noncomputable def principalizedSpecModel :
    @FunctionFieldModel (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top _ k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField _ _
      (functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)) :=
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).smooth
  haveI := (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).proper
  haveI := specResolutionSeq_isProper R hR k D hD
  { s := principalizedSpecStructureMap R hR P k D hD f hf
    ft := inferInstance
    qc := inferInstance
    sep := inferInstance
    φ := RingHom.id _
    bij := Function.bijective_id
    kcomp := fun _ => rfl }

theorem principalizedSpecModel_pt (x : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
    ((principalizedSpecModel R hR P k D hD f hf hP).stalkSubalgebra x : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) =
      Curves.GaloisCharts.stalkImage x := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range]
  rfl

theorem eq_of_mem_principalizedResolutionLocalRings_of_dominates (V : ValuationSubring E) (hV : ∀ c : k, algebraMap k E c ∈ V)
    (O₁ : Subalgebra k E) (h₁ : O₁ ∈ principalizedResolutionLocalRings R P k D hD f)
    (O₂ : Subalgebra k E) (h₂ : O₂ ∈ principalizedResolutionLocalRings R P k D hD f)
    (d₁ : RingDominates (O₁ : Set E) (V : Set E)) (d₂ : RingDominates (O₂ : Set E) (V : Set E)) : O₁ = O₂ := by
  obtain ⟨x, hx⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O₁).1 h₁
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O₂).1 h₂
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  let V' : ValuationSubring (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField := V.comap (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP)
  have hV' : IsValuationRingOver k V' := fun c => by
    show principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP (algebraMap k _ c) ∈ V
    have := principalizedSpecFunctionFieldEmbedding_algebraMap R hR P k D hD f hf hP c
    exact this ▸ hV c
  have d₁' : RingDominates (((principalizedSpecModel R hR P k D hD f hf hP).stalkSubalgebra x : Subalgebra k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) ((Curves.GlobalStep.subalgebraOfValuationSubring V' hV' : Subalgebra k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) := by
    rw [principalizedSpecModel_pt]
    rw [hx] at d₁
    exact (ringDominates_ringHom_image_iff (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) _ _).1 d₁
  have d₂' : RingDominates (((principalizedSpecModel R hR P k D hD f hf hP).stalkSubalgebra y : Subalgebra k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) ((Curves.GlobalStep.subalgebraOfValuationSubring V' hV' : Subalgebra k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) := by
    rw [principalizedSpecModel_pt]
    rw [hy] at d₂
    exact (ringDominates_ringHom_image_iff (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) _ _).1 d₂
  have e := eq_of_dominated_by_valuationRing k _ _ (principalizedSpecModel R hR P k D hD f hf hP) x y (Curves.GlobalStep.subalgebraOfValuationSubring V' hV')
    (Curves.GlobalStep.mem_or_inv_mem_subalgebraOfValuationSubring V' hV')
    ((Curves.GlobalStep.ringDominates_iff_dominates (S := Curves.GlobalStep.subalgebraOfValuationSubring V' hV')).1 d₁')
    ((Curves.GlobalStep.ringDominates_iff_dominates (S := Curves.GlobalStep.subalgebraOfValuationSubring V' hV')).1 d₂')
  apply SetLike.coe_injective
  rw [hx, hy, e]

noncomputable def baseToPrincipalizedSpecFunctionField : D →+* (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField :=
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤).hom.comp
    ((((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop).hom.comp
      (Scheme.ΓSpecIso (.of D)).inv.hom)

theorem principalizedSpecFunctionFieldEmbedding_baseToPrincipalizedSpecFunctionField (d : D) : principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP (baseToPrincipalizedSpecFunctionField R hR P k D hD f hf d) = d :=
  principalizedSpecFunctionFieldEmbedding_germ R hR P k D hD f hf hP d

theorem exists_mem_principalizedResolutionLocalRings_dominates (V : ValuationSubring E) (hV : ∀ c : k, algebraMap k E c ∈ V) (hDV : (D : Set E) ⊆ V) :
    ∃ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (O : Set E) (V : Set E) := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  set Y := (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top
  set g : Y ⟶ Spec (.of D) := (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap with hg
  set M := principalizedSpecModel R hR P k D hD f hf hP with hM
  let V' : ValuationSubring Y.functionField := V.comap (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP)
  have hmem : ∀ d : D, baseToPrincipalizedSpecFunctionField R hR P k D hD f hf d ∈ V' := fun d => by
    show principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP (baseToPrincipalizedSpecFunctionField R hR P k D hD f hf d) ∈ V
    rw [principalizedSpecFunctionFieldEmbedding_baseToPrincipalizedSpecFunctionField]
    exact hDV d.2
  let DV : D →+* V' := (baseToPrincipalizedSpecFunctionField R hR P k D hD f hf).codRestrict V' hmem
  haveI := (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).proper
  haveI := specResolutionSeq_isProper R hR k D hD
  have hE : ValuativeCriterion.Existence g := by
    have h1 : @UniversallyClosed _ _ g := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h1
    exact h1.1
  have commD : (Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ Y.fromSpecStalk (genericPoint Y)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap V' Y.functionField)) ≫ Spec.map (CommRingCat.ofHom DV) := by
    rw [← cancel_mono (Spec (.of D)).toSpecΓ, Category.assoc, Category.assoc,
      Scheme.toSpecΓ_naturality, Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom]
    simp only [← Spec.map_comp]
    congr 1
    ext c
    obtain ⟨d, rfl⟩ : ∃ d, (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom d = c :=
      ⟨(Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom c, by simp⟩
    simp only [SeparatedModels.functionFieldToFieldHom, DV, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      Iso.inv_hom_id_apply]
    rfl
  let sq : ValuativeCommSq g :=
    { R := V', K := Y.functionField,
      i₁ := Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ Y.fromSpecStalk (genericPoint Y),
      i₂ := Spec.map (CommRingCat.ofHom DV),
      commSq := ⟨commD⟩ }
  obtain ⟨⟨l, hl, -⟩⟩ := (hE sq).exists_lift
  have hl2 : Spec.map (CommRingCat.ofHom (algebraMap V' Y.functionField)) ≫ l =
      Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ Y.fromSpecStalk (genericPoint Y) := hl
  set x := l (IsLocalRing.closedPoint (CommRingCat.of V')) with hx
  let ψ := Scheme.stalkClosedPointTo l
  have hl' : Spec.map ψ ≫ Y.fromSpecStalk x = l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  have key : ψ ≫ CommRingCat.ofHom (algebraMap V' Y.functionField) = stalkToFunctionField x ≫ SeparatedModels.functionFieldToFieldHom M := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk x), Spec.map_comp, Category.assoc, hl', hl2, Spec.map_comp,
      Category.assoc, stalkToFunctionField, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hpt : ∀ t, ((ψ.hom t : V') : Y.functionField) = SeparatedModels.stalkToField M x t := fun t => congrArg (fun h => h.hom t) key
  have hdom : RingDominates (M.stalkSubalgebra x : Set Y.functionField) (V' : Set Y.functionField) := by
    rw [SeparatedModels.coe_stalkSubalgebra_eq_range M x]
    have hVr : (V' : Set Y.functionField) = Set.range V'.subtype := Subtype.range_coe.symm
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      rw [← hpt]
      exact (ψ.hom t).2
    · rintro _ ⟨t, rfl⟩
      rw [Curves.GaloisCharts.isNonunitIn_range_of_injective_iff_not_isUnit _ (SeparatedModels.stalkToField_injective M x), ← hpt, hVr]
      rw [show ((ψ.hom t : V') : Y.functionField) = V'.subtype (ψ.hom t) from rfl,
        Curves.GaloisCharts.isNonunitIn_range_of_injective_iff_not_isUnit _ Subtype.val_injective, isUnit_map_iff]
  let eYk : Y.functionField →ₐ[k] E :=
    { principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP with commutes' := fun c => principalizedSpecFunctionFieldEmbedding_algebraMap R hR P k D hD f hf hP c }
  have hcoe : (((M.stalkSubalgebra x).map eYk : Subalgebra k E) : Set E) =
      principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage x := by
    rw [Subalgebra.coe_map, hM, principalizedSpecModel_pt]
    rfl
  refine ⟨(M.stalkSubalgebra x).map eYk, (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP _).2 ⟨x, hcoe⟩, ?_⟩
  rw [hcoe, ringDominates_ringHom_image_iff, ← principalizedSpecModel_pt R hR P k D hD f hf hP x]
  exact hdom

end

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsContainBase : ResolvedLocalRingsContainBase.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ O hO
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k D hD f hf hP O hO

theorem resolvedLocalRingsInFractionField : ResolvedLocalRingsInFractionField.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ O hO z hz
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact exists_div_of_mem_principalizedResolutionLocalRings R hR.1 P k D hD f hf hP O hO z hz

theorem resolvedLocalRingsSeparated : ResolvedLocalRingsSeparated.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ V hV O₁ h₁ O₂ h₂ d₁ d₂
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact eq_of_mem_principalizedResolutionLocalRings_of_dominates R hR.1 P k D hD f hf hP V hV O₁ h₁ O₂ h₂ d₁ d₂

theorem resolvedLocalRingsComplete : ResolvedLocalRingsComplete.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ V hV hDV
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact exists_mem_principalizedResolutionLocalRings_dominates R hR.1 P k D hD f hf hP V hV hDV

theorem resolvedLocalRingsRegular : ResolvedLocalRingsRegular.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ O hO
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k D hD f hf hP O hO

end Foliation.AllRanks.Global.Assembly
