import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SpecSubalgebraViaStalk
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace DominatingModel

theorem germ_stalkClosedPointTo_congr {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R] {φ ψ : Spec R ⟶ X} (e : φ = ψ)
    (W : X.Opens) (h1 : φ.base (IsLocalRing.closedPoint R) ∈ W) (h2 : ψ.base (IsLocalRing.closedPoint R) ∈ W) :
    X.presheaf.germ W _ h1 ≫ Scheme.stalkClosedPointTo φ = X.presheaf.germ W _ h2 ≫ Scheme.stalkClosedPointTo ψ := by
  subst e; rfl

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

set_option backward.isDefEq.respectTransparency false in
theorem coe_stalkClosedPointTo_stalkMap_apply (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x))
    (h : Spec (CommRingCat.of L) ⟶ S') (hh : h ≫ f = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.fromSpecSubalgebraViaStalk M x L hd)
    (hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x)
    (c : S.presheaf.stalk (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))) :
    ((Scheme.stalkClosedPointTo h).hom ((f.stalkMap _).hom c) : K) =
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) c := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.isLocalHom_stalkToSubalgebra M hd
  obtain ⟨W, hW, a, hc⟩ := S.presheaf.exists_germ_eq c
  rw [← hc]
  have hxW : x ∈ W := hfy ▸ hW
  have hg : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.fromSpecSubalgebraViaStalk M x L hd).base (IsLocalRing.closedPoint (CommRingCat.of L)) ∈ W := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.fromSpecSubalgebraViaStalk_base_closedPoint]; exact hxW
  have e1 := Scheme.stalkClosedPointTo_comp h f
  have e2 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.germ_stalkClosedPointTo_congr hh W hW hg
  have e3 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.stalkToSubalgebra M x L hd.1)) W hg
  rw [e1] at e2
  have e4 := e2.trans e3
  have e5 := ConcreteCategory.congr_hom e4 a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e5
  refine (congrArg Subtype.val e5).trans ?_
  show ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.stalkToSubalgebra M x L hd.1) ((S.presheaf.germ W x hxW).hom a) : K) = _
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.coe_stalkToSubalgebra_apply]
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField, RingHom.comp_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToFunctionField_germ]

set_option backward.isDefEq.respectTransparency false in
theorem coe_stalkClosedPointTo_apply (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x))
    (h : Spec (CommRingCat.of L) ⟶ S') (hh : h ≫ f = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.fromSpecSubalgebraViaStalk M x L hd)
    (hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x)
    (b : S'.presheaf.stalk (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) :
    ((Scheme.stalkClosedPointTo h).hom b : K) =
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) b := by
  obtain ⟨c1, c2, hc2, ht⟩ := IsFractionRing.div_surjective
    (A := S.presheaf.stalk (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))))
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldEquiv f U0 hU0).symm ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b))
  have hc2' : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2
  have hT2 : (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom c2 ≠ 0 :=
    fun h0 => hc2' (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToFunctionField_injective _ (h0.trans (map_zero _).symm))
  have ht' : (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom c1 /
      (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom c2 =
      (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldEquiv f U0 hU0).symm ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b) := ht
  have hrel : b * (f.stalkMap _).hom c2 = (f.stalkMap _).hom c1 := by
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToFunctionField_injective
    rw [map_mul, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldMap_stalkToFunctionField_apply f U0 hU0, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldMap_stalkToFunctionField_apply f U0 hU0, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldEquiv_apply, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldEquiv_apply]
    have e : (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b =
        Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.functionFieldEquiv f U0 hU0 ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField _).hom c1 / (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField _).hom c2) := by
      rw [ht', RingEquiv.apply_symm_apply]
    rw [e, ← map_mul, div_mul_cancel₀ _ hT2]
  have k1 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.coe_stalkClosedPointTo_stalkMap_apply M f x L hd h hh hfy c1
  have k2 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.coe_stalkClosedPointTo_stalkMap_apply M f x L hd h hh hfy c2
  have hβ := congrArg (fun z => ((Scheme.stalkClosedPointTo h).hom z : K)) hrel
  simp only [map_mul, Subalgebra.coe_mul] at hβ
  rw [k1, k2] at hβ
  have hg2 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M _ c2 ≠ 0 := fun h0 => hc2' (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField_injective M _ (h0.trans (map_zero _).symm))
  have hg : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) b =
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M _ c1 / Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M _ c2 := by
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField, RingHom.comp_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense_functionFieldMap]
    rw [← ht', map_div₀]
  rw [hg, eq_div_iff hg2, hβ]

set_option backward.isDefEq.respectTransparency false in
theorem exists_dominates_of_map_ideal_eq_span_singleton (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x : S) (L : Subalgebra k K) [IsLocalRing L]
    (hd : Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x)) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L) (hj : (j : K) ≠ 0)
    (hspan : Ideal.map ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    ∃ y' : S', f.base y' = x ∧ Desingularization.LogRegularModels.Dominates L ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra y') := by
  obtain ⟨h, hh⟩ := hf.exists_lift (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.fromSpecSubalgebraViaStalk M x L hd) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.isLocallyGeneratedByNonZeroDivisor_comap_of_map_eq_span M x L hd I V hV j hj hspan)
  have hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x := by
    have e := congrArg (fun φ : Spec (CommRingCat.of L) ⟶ S => φ.base (IsLocalRing.closedPoint (CommRingCat.of L))) hh
    simp only at e
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.fromSpecSubalgebraViaStalk_base_closedPoint M x L hd, ← e, Scheme.Hom.comp_apply]
  refine ⟨_, hfy, ?_⟩
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.dominates_of_isLocalHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) (Scheme.stalkClosedPointTo h).hom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.coe_stalkClosedPointTo_apply M f U0 hU0 x L hd h hh hfy)
end
end DominatingModel
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
