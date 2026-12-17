import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalk
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphism
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations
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

variable [QuasiSeparatedSpace S]

theorem imageOfClosedPoint_eq_genericPoint : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S = genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) := by
  have hr : Set.range (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.toNormalization S) = {_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [Set.mem_singleton_iff, _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint, Subsingleton.elim (α := PrimeSpectrum S.functionField) p
        (IsLocalRing.closedPoint S.functionField)]
    · rintro rfl; exact ⟨_, rfl⟩
  have hd : closure ({_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S} : Set (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)) = Set.univ := by
    rw [← hr]; exact (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.toNormalization S).denseRange.closure_range
  exact IsGenericPoint.eq (S := Set.univ) hd (genericPoint_spec (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S))

theorem imageOfClosedPoint_specializes_genericPoint : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S ⤳ genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) := by rw [imageOfClosedPoint_eq_genericPoint]

theorem stalkClosedPointTo_eq_of_eq {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}} (g1 g2 : Spec R ⟶ Y)
    (e : g1 = g2) : Scheme.stalkClosedPointTo g1 =
      (Y.presheaf.stalkCongr (Inseparable.of_eq (by rw [e]))).hom ≫ Scheme.stalkClosedPointTo g2 := by
  subst e
  simp

theorem stalkMap_imageOfClosedPoint_comp (h0 : genericPoint S ⤳ _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S)) :
    (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S) ≫ _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkNormalizationToFunctionField S = S.presheaf.stalkSpecializes h0 := by
  have h1 := (Scheme.stalkClosedPointTo_comp (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.toNormalization S) (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S)).symm
  have h2 := stalkClosedPointTo_eq_of_eq (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.toNormalization S ≫ _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S) (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromSpecFunctionField S) (Scheme.Hom.toNormalization_fromNormalization (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromSpecFunctionField S))
  have h3 := Scheme.stalkClosedPointTo_fromSpecStalk (genericPoint S)
  refine h1.trans (h2.trans ?_)
  unfold _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromSpecFunctionField
  rw [h3]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

theorem stalkMap_comp_stalkSpecializes_comp_eq (x' : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) (h : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S ⤳ x') :
    (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap x' ≫ (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).presheaf.stalkSpecializes h ≫ _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkNormalizationToFunctionField S = stalkToFunctionField (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x') := by
  rw [← Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap, Category.assoc,
    stalkMap_imageOfClosedPoint_comp S ((genericPoint_spec S).specializes (Set.mem_univ _))]
  simp only [stalkToFunctionField]
  erw [TopCat.Presheaf.stalkSpecializes_comp]

theorem stalkMap_comp_stalkSpecializes_comp_apply (x' : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) (h : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S ⤳ x') (a : S.presheaf.stalk (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) :
    (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkNormalizationToFunctionField S).hom (((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).presheaf.stalkSpecializes h).hom ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap x' a)) = (stalkToFunctionField (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')).hom a := by
  rw [← stalkMap_comp_stalkSpecializes_comp_eq S x' h]; rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K)

noncomputable def normalizationFunctionFieldToField : (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).functionField →+* K :=
  M.φ.comp ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkNormalizationToFunctionField S).hom.comp ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).presheaf.stalkSpecializes (imageOfClosedPoint_specializes_genericPoint S)).hom)

theorem normalizationFunctionFieldToField_stalkMap (x' : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) (a : S.presheaf.stalk (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) :
    normalizationFunctionFieldToField M ((stalkToFunctionField x').hom ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap x' a)) = M.φ ((stalkToFunctionField (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')).hom a) := by
  have := stalkMap_comp_stalkSpecializes_comp_apply S x' ((imageOfClosedPoint_specializes_genericPoint S).trans ((genericPoint_spec (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)).specializes (Set.mem_univ x'))) a
  rw [← stalkSpecializes_stalkSpecializes_apply (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) (imageOfClosedPoint_specializes_genericPoint S) ((genericPoint_spec (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)).specializes (Set.mem_univ x'))] at this
  exact congrArg M.φ this

theorem stalkToFunctionField_bijective_of_eq_genericPoint {x : S} (e : x = genericPoint S) : Function.Bijective (stalkToFunctionField x).hom :=
  stalkSpecializes_bijective_of_eq S _ e.symm

theorem normalizationFunctionFieldToField_bijective : Function.Bijective (normalizationFunctionFieldToField M) := by
  refine ⟨M.bij.1.comp (RingHom.injective _), fun z => ?_⟩
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, rfl⟩ := (stalkToFunctionField_bijective_of_eq_genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization_imageOfClosedPoint S)).2 w
  obtain ⟨c, hc⟩ := (stalkSpecializes_bijective_of_eq (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) (imageOfClosedPoint_specializes_genericPoint S) (imageOfClosedPoint_eq_genericPoint S)).2 ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S) a)
  refine ⟨c, ?_⟩
  have := stalkMap_comp_stalkSpecializes_comp_apply S (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.imageOfClosedPoint S) (specializes_refl _) a
  rw [stalkSpecializes_self_apply] at this
  simp only [normalizationFunctionFieldToField, RingHom.comp_apply]
  rw [hc, this]

theorem normalizationFunctionFieldToField_algebraMap (c : k) : normalizationFunctionFieldToField M (((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).presheaf.germ ⊤ (genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)) trivial).hom
    ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ≫ M.s).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = algebraMap k K c := by
  rw [← M.kcomp c]
  set w := M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
  have e1 : ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).presheaf.germ ⊤ (genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)) trivial).hom ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ≫ M.s).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      (stalkToFunctionField (genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S))).hom ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap _
        ((S.presheaf.germ ⊤ (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S (genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S))) trivial).hom w)) := by
    have e2 := Scheme.Hom.germ_stalkMap_apply (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S) ⊤ (genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)) trivial w
    unfold stalkToFunctionField
    rw [stalkSpecializes_self_apply]
    erw [e2]
    rfl
  rw [e1, normalizationFunctionFieldToField_stalkMap]
  exact congrArg M.φ (stalkToFunctionField_germ (show _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S (genericPoint (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S)) ∈ (⊤ : S.Opens) from trivial) w)

end

end Desingularization.SemistableReduction.SchemeModels.Normalization

