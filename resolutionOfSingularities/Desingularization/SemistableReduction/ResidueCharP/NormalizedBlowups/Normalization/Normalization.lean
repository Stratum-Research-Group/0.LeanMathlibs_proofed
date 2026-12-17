import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.StalkSubalgebra
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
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

noncomputable def normalizationGenericPoint : normalization S := toNormalization S (IsLocalRing.closedPoint S.functionField)

theorem fromNormalization_normalizationGenericPoint : fromNormalization S (normalizationGenericPoint S) = genericPoint S := by
  have h : (toNormalization S ≫ fromNormalization S) (IsLocalRing.closedPoint S.functionField) = genericPoint S := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  exact h

theorem normalizationGenericPoint_eq_genericPoint : normalizationGenericPoint S = genericPoint (normalization S) := by
  have hr : Set.range (toNormalization S) = {normalizationGenericPoint S} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [Set.mem_singleton_iff, normalizationGenericPoint, Subsingleton.elim (α := PrimeSpectrum S.functionField) p
        (IsLocalRing.closedPoint S.functionField)]
    · rintro rfl
      exact ⟨_, rfl⟩
  have hd : closure ({normalizationGenericPoint S} : Set (normalization S)) = Set.univ := by
    rw [← hr]
    exact (toNormalization S).denseRange.closure_range
  exact IsGenericPoint.eq (S := Set.univ) hd (genericPoint_spec (normalization S))

theorem normalizationGenericPoint_specializes_genericPoint : normalizationGenericPoint S ⤳ genericPoint (normalization S) := by rw [normalizationGenericPoint_eq_genericPoint]

noncomputable def normalizationStalkToFunctionField : (normalization S).presheaf.stalk (normalizationGenericPoint S) ⟶ S.functionField := Scheme.stalkClosedPointTo (toNormalization S)

theorem stalkClosedPointTo_eq_of_eq {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}} (g1 g2 : Spec R ⟶ Y)
    (e : g1 = g2) : Scheme.stalkClosedPointTo g1 =
      (Y.presheaf.stalkCongr (Inseparable.of_eq (by rw [e]))).hom ≫ Scheme.stalkClosedPointTo g2 := by
  subst e
  simp

theorem stalkMap_comp_normalizationStalkToFunctionField (h0 : genericPoint S ⤳ fromNormalization S (normalizationGenericPoint S)) :
    (fromNormalization S).stalkMap (normalizationGenericPoint S) ≫ normalizationStalkToFunctionField S = S.presheaf.stalkSpecializes h0 := by
  have h1 := (Scheme.stalkClosedPointTo_comp (toNormalization S) (fromNormalization S)).symm
  have h2 := stalkClosedPointTo_eq_of_eq (toNormalization S ≫ fromNormalization S) (fromSpecFunctionField S) (Scheme.Hom.toNormalization_fromNormalization (fromSpecFunctionField S))
  have h3 := Scheme.stalkClosedPointTo_fromSpecStalk (genericPoint S)
  refine h1.trans (h2.trans ?_)
  unfold fromSpecFunctionField
  rw [h3]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

theorem stalkMap_stalkSpecializes_comp_eq_stalkToFunctionField (x' : normalization S) (h : normalizationGenericPoint S ⤳ x') :
    (fromNormalization S).stalkMap x' ≫ (normalization S).presheaf.stalkSpecializes h ≫ normalizationStalkToFunctionField S = stalkToFunctionField (fromNormalization S x') := by
  rw [← Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap, Category.assoc,
    stalkMap_comp_normalizationStalkToFunctionField S ((genericPoint_spec S).specializes (Set.mem_univ _))]
  simp only [stalkToFunctionField]
  erw [TopCat.Presheaf.stalkSpecializes_comp]

theorem normalizationStalkToFunctionField_stalkSpecializes_apply (x' : normalization S) (h : normalizationGenericPoint S ⤳ x') (a : S.presheaf.stalk (fromNormalization S x')) :
    (normalizationStalkToFunctionField S).hom (((normalization S).presheaf.stalkSpecializes h).hom ((fromNormalization S).stalkMap x' a)) = (stalkToFunctionField (fromNormalization S x')).hom a := by
  rw [← stalkMap_stalkSpecializes_comp_eq_stalkToFunctionField S x' h]
  rfl

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : ValuedFunctionFieldModel S vk K)

noncomputable def normalizationFunctionFieldToField : (normalization S).functionField →+* K :=
  M.φ.comp ((normalizationStalkToFunctionField S).hom.comp ((normalization S).presheaf.stalkSpecializes (normalizationGenericPoint_specializes_genericPoint S)).hom)

theorem normalizationFunctionFieldToField_stalkMap (x' : normalization S) (a : S.presheaf.stalk (fromNormalization S x')) :
    normalizationFunctionFieldToField M ((stalkToFunctionField x').hom ((fromNormalization S).stalkMap x' a)) = M.φ ((stalkToFunctionField (fromNormalization S x')).hom a) := by
  have := normalizationStalkToFunctionField_stalkSpecializes_apply S x' ((normalizationGenericPoint_specializes_genericPoint S).trans ((genericPoint_spec (normalization S)).specializes (Set.mem_univ x'))) a
  rw [← stalkSpecializes_stalkSpecializes_apply (normalization S) (normalizationGenericPoint_specializes_genericPoint S) ((genericPoint_spec (normalization S)).specializes (Set.mem_univ x'))] at this
  exact congrArg M.φ this

theorem stalkToFunctionField_bijective_of_eq_genericPoint {x : S} (e : x = genericPoint S) : Function.Bijective (stalkToFunctionField x).hom :=
  stalkSpecializes_bijective_of_eq S _ e.symm

theorem normalizationFunctionFieldToField_bijective : Function.Bijective (normalizationFunctionFieldToField M) := by
  refine ⟨M.bij.1.comp (RingHom.injective _), fun z => ?_⟩
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, rfl⟩ := (stalkToFunctionField_bijective_of_eq_genericPoint (fromNormalization_normalizationGenericPoint S)).2 w
  obtain ⟨c, hc⟩ := (stalkSpecializes_bijective_of_eq (normalization S) (normalizationGenericPoint_specializes_genericPoint S) (normalizationGenericPoint_eq_genericPoint S)).2 ((fromNormalization S).stalkMap (normalizationGenericPoint S) a)
  refine ⟨c, ?_⟩
  have := normalizationStalkToFunctionField_stalkSpecializes_apply S (normalizationGenericPoint S) (specializes_refl _) a
  rw [stalkSpecializes_self_apply] at this
  simp only [normalizationFunctionFieldToField, RingHom.comp_apply]
  rw [hc, this]

theorem exists_stalk_normalization_map_eq_algebraMap (x' : normalization S) (c : vk.integer) : ∃ a : (normalization S).presheaf.stalk x', normalizationFunctionFieldToField M ((stalkToFunctionField x').hom a) = algebraMap k K c := by
  obtain ⟨a, ha⟩ := M.kin (fromNormalization S x') c
  exact ⟨(fromNormalization S).stalkMap x' a, by rw [normalizationFunctionFieldToField_stalkMap]; exact ha⟩

end

end Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
