import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (S : Scheme.{u}) [IsIntegral S]

theorem stalkSpecializes_stalkSpecializes_apply {x y z : S} (h : x ⤳ y) (h' : y ⤳ z) (a : S.presheaf.stalk z) :
    (S.presheaf.stalkSpecializes h).hom ((S.presheaf.stalkSpecializes h').hom a) =
      (S.presheaf.stalkSpecializes (h.trans h')).hom a :=
  TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf h h' a

theorem stalkSpecializes_bijective_of_eq {x y : S} (h : x ⤳ y) (e : x = y) : Function.Bijective (S.presheaf.stalkSpecializes h).hom := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact Function.bijective_id

theorem stalkSpecializes_self_apply {x : S} (h : x ⤳ x) (a : S.presheaf.stalk x) : (S.presheaf.stalkSpecializes h).hom a = a := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

noncomputable def fromSpecFunctionField : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)

variable [QuasiSeparatedSpace S]

noncomputable abbrev normalization : Scheme.{u} := (fromSpecFunctionField S).normalization

noncomputable abbrev fromNormalization : normalization S ⟶ S := (fromSpecFunctionField S).fromNormalization

noncomputable abbrev toNormalization : Spec S.functionField ⟶ normalization S := (fromSpecFunctionField S).toNormalization

instance instIsIntegralNormalization : IsIntegral (normalization S) := inferInstance

noncomputable def genericImage : normalization S := toNormalization S (IsLocalRing.closedPoint S.functionField)

theorem fromNormalization_genericImage : fromNormalization S (genericImage S) = genericPoint S := by
  have h : (toNormalization S ≫ fromNormalization S) (IsLocalRing.closedPoint S.functionField) = genericPoint S := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  exact h

theorem genericImage_eq_genericPoint : genericImage S = genericPoint (normalization S) := by
  have hr : Set.range (toNormalization S) = {genericImage S} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [Set.mem_singleton_iff, genericImage, Subsingleton.elim (α := PrimeSpectrum S.functionField) p
        (IsLocalRing.closedPoint S.functionField)]
    · rintro rfl
      exact ⟨_, rfl⟩
  have hd : closure ({genericImage S} : Set (normalization S)) = Set.univ := by
    rw [← hr]
    exact (toNormalization S).denseRange.closure_range
  exact IsGenericPoint.eq (S := Set.univ) hd (genericPoint_spec (normalization S))

theorem genericImage_specializes_genericPoint : genericImage S ⤳ genericPoint (normalization S) := by rw [genericImage_eq_genericPoint]

noncomputable def normalizationStalkToFunctionField : (normalization S).presheaf.stalk (genericImage S) ⟶ S.functionField := Scheme.stalkClosedPointTo (toNormalization S)

theorem stalkClosedPointTo_congr {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}} (g1 g2 : Spec R ⟶ Y)
    (e : g1 = g2) : Scheme.stalkClosedPointTo g1 =
      (Y.presheaf.stalkCongr (Inseparable.of_eq (by rw [e]))).hom ≫ Scheme.stalkClosedPointTo g2 := by
  subst e
  simp

theorem stalkMap_genericImage_comp_eq_stalkSpecializes (h0 : genericPoint S ⤳ fromNormalization S (genericImage S)) :
    (fromNormalization S).stalkMap (genericImage S) ≫ normalizationStalkToFunctionField S = S.presheaf.stalkSpecializes h0 := by
  have h1 := (Scheme.stalkClosedPointTo_comp (toNormalization S) (fromNormalization S)).symm
  have h2 := stalkClosedPointTo_congr (toNormalization S ≫ fromNormalization S) (fromSpecFunctionField S) (Scheme.Hom.toNormalization_fromNormalization (fromSpecFunctionField S))
  have h3 := Scheme.stalkClosedPointTo_fromSpecStalk (genericPoint S)
  refine h1.trans (h2.trans ?_)
  unfold fromSpecFunctionField
  rw [h3]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

theorem stalkMap_comp_stalkSpecializes_comp_eq_stalkToFunctionField (x' : normalization S) (h : genericImage S ⤳ x') :
    (fromNormalization S).stalkMap x' ≫ (normalization S).presheaf.stalkSpecializes h ≫ normalizationStalkToFunctionField S = stalkToFunctionField (fromNormalization S x') := by
  rw [← Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap, Category.assoc,
    stalkMap_genericImage_comp_eq_stalkSpecializes S ((genericPoint_spec S).specializes (Set.mem_univ _))]
  simp only [stalkToFunctionField]
  erw [TopCat.Presheaf.stalkSpecializes_comp]

theorem normalizationStalkToFunctionField_stalkSpecializes (x' : normalization S) (h : genericImage S ⤳ x') (a : S.presheaf.stalk (fromNormalization S x')) :
    (normalizationStalkToFunctionField S).hom (((normalization S).presheaf.stalkSpecializes h).hom ((fromNormalization S).stalkMap x' a)) = (stalkToFunctionField (fromNormalization S x')).hom a := by
  rw [← stalkMap_comp_stalkSpecializes_comp_eq_stalkToFunctionField S x' h]
  rfl

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K)

noncomputable def normalizationFunctionFieldHom : (normalization S).functionField →+* K :=
  M.φ.comp ((normalizationStalkToFunctionField S).hom.comp ((normalization S).presheaf.stalkSpecializes (genericImage_specializes_genericPoint S)).hom)

theorem normalizationFunctionFieldHom_stalkMap (x' : normalization S) (a : S.presheaf.stalk (fromNormalization S x')) :
    normalizationFunctionFieldHom M ((stalkToFunctionField x').hom ((fromNormalization S).stalkMap x' a)) = M.φ ((stalkToFunctionField (fromNormalization S x')).hom a) := by
  have := normalizationStalkToFunctionField_stalkSpecializes S x' ((genericImage_specializes_genericPoint S).trans ((genericPoint_spec (normalization S)).specializes (Set.mem_univ x'))) a
  rw [← stalkSpecializes_stalkSpecializes_apply (normalization S) (genericImage_specializes_genericPoint S) ((genericPoint_spec (normalization S)).specializes (Set.mem_univ x'))] at this
  exact congrArg M.φ this

theorem stalkToFunctionField_bijective_of_eq_genericPoint {x : S} (e : x = genericPoint S) : Function.Bijective (stalkToFunctionField x).hom :=
  stalkSpecializes_bijective_of_eq S _ e.symm

theorem normalizationFunctionFieldHom_bijective : Function.Bijective (normalizationFunctionFieldHom M) := by
  refine ⟨M.bij.1.comp (RingHom.injective _), fun z => ?_⟩
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, rfl⟩ := (stalkToFunctionField_bijective_of_eq_genericPoint (fromNormalization_genericImage S)).2 w
  obtain ⟨c, hc⟩ := (stalkSpecializes_bijective_of_eq (normalization S) (genericImage_specializes_genericPoint S) (genericImage_eq_genericPoint S)).2 ((fromNormalization S).stalkMap (genericImage S) a)
  refine ⟨c, ?_⟩
  have := normalizationStalkToFunctionField_stalkSpecializes S (genericImage S) (specializes_refl _) a
  rw [stalkSpecializes_self_apply] at this
  simp only [normalizationFunctionFieldHom, RingHom.comp_apply]
  rw [hc, this]

theorem normalizationFunctionFieldHom_germ_eq_algebraMap (c : k) : normalizationFunctionFieldHom M (((normalization S).presheaf.germ ⊤ (genericPoint (normalization S)) trivial).hom
    ((fromNormalization S ≫ M.s).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = algebraMap k K c := by
  rw [← M.kcomp c]
  set w := M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
  have e1 : ((normalization S).presheaf.germ ⊤ (genericPoint (normalization S)) trivial).hom ((fromNormalization S ≫ M.s).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      (stalkToFunctionField (genericPoint (normalization S))).hom ((fromNormalization S).stalkMap _
        ((S.presheaf.germ ⊤ (fromNormalization S (genericPoint (normalization S))) trivial).hom w)) := by
    have e2 := Scheme.Hom.germ_stalkMap_apply (fromNormalization S) ⊤ (genericPoint (normalization S)) trivial w
    unfold stalkToFunctionField
    rw [stalkSpecializes_self_apply]
    erw [e2]
    rfl
  rw [e1, normalizationFunctionFieldHom_stalkMap]
  exact congrArg M.φ (stalkToFunctionField_germ (show fromNormalization S (genericPoint (normalization S)) ∈ (⊤ : S.Opens) from trivial) w)

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel
