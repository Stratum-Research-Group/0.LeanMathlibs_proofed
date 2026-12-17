import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.NormalStalks
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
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
  rw [TopCat.Presheaf.stalkSpecializes_refl]; rfl

noncomputable def fromSpecFunctionField : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)

variable [QuasiSeparatedSpace S]

noncomputable abbrev normalization : Scheme.{u} := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalization

noncomputable abbrev fromNormalization : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S ⟶ S := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).fromNormalization

noncomputable abbrev toNormalization : Spec S.functionField ⟶ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).toNormalization

instance instIsIntegralNormalization : IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) := inferInstance

noncomputable def normalizationGenericPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S (IsLocalRing.closedPoint S.functionField)

theorem fromNormalization_normalizationGenericPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) = genericPoint S := by
  have h : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S) (IsLocalRing.closedPoint S.functionField) = genericPoint S := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  exact h

theorem normalizationGenericPoint_eq_genericPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S = genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) := by
  have hr : Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S) = {Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [Set.mem_singleton_iff, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint, Subsingleton.elim (α := PrimeSpectrum S.functionField) p
        (IsLocalRing.closedPoint S.functionField)]
    · rintro rfl; exact ⟨_, rfl⟩
  have hd : closure ({Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S} : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)) = Set.univ := by
    rw [← hr]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S).denseRange.closure_range
  exact IsGenericPoint.eq (S := Set.univ) hd (genericPoint_spec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S))

theorem normalizationGenericPoint_specializes_genericPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S ⤳ genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_eq_genericPoint]

noncomputable def normalizationStalkToFunctionField : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) ⟶ S.functionField := Scheme.stalkClosedPointTo (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S)

theorem stalkClosedPointTo_eq_stalkCongr_comp {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}} (g1 g2 : Spec R ⟶ Y)
    (e : g1 = g2) : Scheme.stalkClosedPointTo g1 =
      (Y.presheaf.stalkCongr (Inseparable.of_eq (by rw [e]))).hom ≫ Scheme.stalkClosedPointTo g2 := by
  subst e
  simp

theorem stalkMap_comp_normalizationStalkToFunctionField (h0 : genericPoint S ⤳ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S)) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField S = S.presheaf.stalkSpecializes h0 := by
  have h1 := (Scheme.stalkClosedPointTo_comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S)).symm
  have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkClosedPointTo_eq_stalkCongr_comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S) (Scheme.Hom.toNormalization_fromNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S))
  have h3 := Scheme.stalkClosedPointTo_fromSpecStalk (genericPoint S)
  refine h1.trans (h2.trans ?_)
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField
  rw [h3]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

theorem stalkMap_comp_stalkSpecializes_comp_eq_stalkToFunctionField (x' : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S ⤳ x') :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap x' ≫ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalkSpecializes h ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField S = Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x') := by
  rw [← Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap, Category.assoc,
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkMap_comp_normalizationStalkToFunctionField S ((genericPoint_spec S).specializes (Set.mem_univ _))]
  simp only [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField]
  erw [TopCat.Presheaf.stalkSpecializes_comp]

theorem normalizationStalkToFunctionField_stalkSpecializes_apply (x' : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S ⤳ x') (a : S.presheaf.stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x')) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField S).hom (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalkSpecializes h).hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap x' a)) = (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x')).hom a := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkMap_comp_stalkSpecializes_comp_eq_stalkToFunctionField S x' h]; rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K)

noncomputable def normalizationFunctionFieldHom : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).functionField →+* K :=
  M.φ.comp ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField S).hom.comp ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalkSpecializes (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_specializes_genericPoint S)).hom)

theorem normalizationFunctionFieldHom_stalkToFunctionField_stalkMap (x' : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (a : S.presheaf.stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x')) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom M ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x').hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap x' a)) = M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x')).hom a) := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField_stalkSpecializes_apply S x' ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_specializes_genericPoint S).trans ((genericPoint_spec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)).specializes (Set.mem_univ x'))) a
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSpecializes_stalkSpecializes_apply (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_specializes_genericPoint S) ((genericPoint_spec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)).specializes (Set.mem_univ x'))] at this
  exact congrArg M.φ this

theorem stalkToFunctionField_bijective_of_eq_genericPoint {x : S} (e : x = genericPoint S) : Function.Bijective (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSpecializes_bijective_of_eq S _ e.symm

theorem normalizationFunctionFieldHom_bijective : Function.Bijective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom M) := by
  refine ⟨M.bij.1.comp (RingHom.injective _), fun z => ?_⟩
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkToFunctionField_bijective_of_eq_genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization_normalizationGenericPoint S)).2 w
  obtain ⟨c, hc⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSpecializes_bijective_of_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_specializes_genericPoint S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_eq_genericPoint S)).2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) a)
  refine ⟨c, ?_⟩
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField_stalkSpecializes_apply S (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) (specializes_refl _) a
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSpecializes_self_apply] at this
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom, RingHom.comp_apply]
  rw [hc, this]

theorem exists_normalizationFunctionFieldHom_eq_algebraMap (x' : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (c : k) : ∃ a : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalk x', Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom M ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x').hom a) = algebraMap k K c := by
  obtain ⟨a, ha⟩ := M.kin (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x') c
  exact ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap x' a, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom_stalkToFunctionField_stalkMap]; exact ha⟩

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
