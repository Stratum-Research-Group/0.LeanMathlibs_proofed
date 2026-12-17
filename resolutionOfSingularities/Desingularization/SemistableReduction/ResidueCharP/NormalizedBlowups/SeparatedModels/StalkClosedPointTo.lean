import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.FromSpecSubalgebra
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace DominatingModel

theorem germ_stalkClosedPointTo_congr {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R] {φ ψ : Spec R ⟶ X} (e : φ = ψ)
    (W : X.Opens) (h1 : φ.base (IsLocalRing.closedPoint R) ∈ W) (h2 : ψ.base (IsLocalRing.closedPoint R) ∈ W) :
    X.presheaf.germ W _ h1 ≫ Scheme.stalkClosedPointTo φ = X.presheaf.germ W _ h2 ≫ Scheme.stalkClosedPointTo ψ := by
  subst e; rfl

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : SeparatedModel S vk K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

set_option backward.isDefEq.respectTransparency false in
theorem stalkClosedPointTo_stalkMap_apply (x : S) (L : Subalgebra vk.integer K) [IsLocalRing L] (hd : Dominates L (M.stalkSubalgebra x))
    (h : Spec (CommRingCat.of L) ⟶ S') (hh : h ≫ f = fromSpecSubalgebra M x L hd)
    (hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x)
    (c : S.presheaf.stalk (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))) :
    ((Scheme.stalkClosedPointTo h).hom ((f.stalkMap _).hom c) : K) =
      StalkFunctionField.stalkToField M (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) c := by
  have := isLocalHom_stalkToSubalgebra M hd
  obtain ⟨W, hW, a, hc⟩ := S.presheaf.exists_germ_eq c
  rw [← hc]
  have hxW : x ∈ W := hfy ▸ hW
  have hg : (fromSpecSubalgebra M x L hd).base (IsLocalRing.closedPoint (CommRingCat.of L)) ∈ W := by
    rw [fromSpecSubalgebra_base_closedPoint]; exact hxW
  have e1 := Scheme.stalkClosedPointTo_comp h f
  have e2 := germ_stalkClosedPointTo_congr hh W hW hg
  have e3 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) W hg
  rw [e1] at e2
  have e4 := e2.trans e3
  have e5 := ConcreteCategory.congr_hom e4 a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e5
  refine (congrArg Subtype.val e5).trans ?_
  show ((stalkToSubalgebra M x L hd.1) ((S.presheaf.germ W x hxW).hom a) : K) = _
  rw [coe_stalkToSubalgebra_apply]
  simp only [StalkFunctionField.stalkToField, RingHom.comp_apply, StalkFunctionField.stalkToFunctionField_germ]

set_option backward.isDefEq.respectTransparency false in
theorem coe_stalkClosedPointTo_apply (x : S) (L : Subalgebra vk.integer K) [IsLocalRing L] (hd : Dominates L (M.stalkSubalgebra x))
    (h : Spec (CommRingCat.of L) ⟶ S') (hh : h ≫ f = fromSpecSubalgebra M x L hd)
    (hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x)
    (b : S'.presheaf.stalk (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) :
    ((Scheme.stalkClosedPointTo h).hom b : K) =
      StalkFunctionField.stalkToField (birationalModel M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) b := by
  obtain ⟨c1, c2, hc2, ht⟩ := IsFractionRing.div_surjective
    (A := S.presheaf.stalk (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))))
    ((functionFieldEquiv f U0 hU0).symm ((stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b))
  have hc2' : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2
  have hT2 : (stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom c2 ≠ 0 :=
    fun h0 => hc2' (StalkFunctionField.stalkToFunctionField_injective _ (h0.trans (map_zero _).symm))
  have ht' : (stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom c1 /
      (stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom c2 =
      (functionFieldEquiv f U0 hU0).symm ((stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b) := ht
  have hrel : b * (f.stalkMap _).hom c2 = (f.stalkMap _).hom c1 := by
    apply StalkFunctionField.stalkToFunctionField_injective
    rw [map_mul, ← functionFieldMap_stalkToFunctionField_apply f U0 hU0, ← functionFieldMap_stalkToFunctionField_apply f U0 hU0, ← functionFieldEquiv_apply, ← functionFieldEquiv_apply]
    have e : (stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b =
        functionFieldEquiv f U0 hU0 ((stalkToFunctionField _).hom c1 / (stalkToFunctionField _).hom c2) := by
      rw [ht', RingEquiv.apply_symm_apply]
    rw [e, ← map_mul, div_mul_cancel₀ _ hT2]
  have k1 := stalkClosedPointTo_stalkMap_apply M f x L hd h hh hfy c1
  have k2 := stalkClosedPointTo_stalkMap_apply M f x L hd h hh hfy c2
  have hβ := congrArg (fun z => ((Scheme.stalkClosedPointTo h).hom z : K)) hrel
  simp only [map_mul, Subalgebra.coe_mul] at hβ
  rw [k1, k2] at hβ
  have hg2 : StalkFunctionField.stalkToField M _ c2 ≠ 0 := fun h0 => hc2' (StalkFunctionField.stalkToField_injective M _ (h0.trans (map_zero _).symm))
  have hg : StalkFunctionField.stalkToField (birationalModel M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) b =
      StalkFunctionField.stalkToField M _ c1 / StalkFunctionField.stalkToField M _ c2 := by
    simp only [StalkFunctionField.stalkToField, RingHom.comp_apply, birationalModel_functionFieldMap]
    rw [← ht', map_div₀]
  rw [hg, eq_div_iff hg2, hβ]

set_option backward.isDefEq.respectTransparency false in
theorem exists_dominated_point_of_ideal_map_eq_span (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x : S) (L : Subalgebra vk.integer K) [IsLocalRing L]
    (hd : Dominates L (M.stalkSubalgebra x)) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L) (hj : (j : K) ≠ 0)
    (hspan : Ideal.map ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    ∃ y' : S', f.base y' = x ∧ Dominates L ((birationalModel M f U0 hU0).stalkSubalgebra y') := by
  obtain ⟨h, hh⟩ := hf.exists_lift (fromSpecSubalgebra M x L hd) (isLocallyGeneratedByNonZeroDivisor_comap_fromSpec M x L hd I V hV j hj hspan)
  have hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x := by
    have e := congrArg (fun φ : Spec (CommRingCat.of L) ⟶ S => φ.base (IsLocalRing.closedPoint (CommRingCat.of L))) hh
    simp only at e
    rw [← fromSpecSubalgebra_base_closedPoint M x L hd, ← e, Scheme.Hom.comp_apply]
  refine ⟨_, hfy, ?_⟩
  exact dominates_of_isLocalHom (birationalModel M f U0 hU0) (Scheme.stalkClosedPointTo h).hom (coe_stalkClosedPointTo_apply M f U0 hU0 x L hd h hh hfy)
end
end DominatingModel
end Desingularization.SemistableReduction.BlowupModels
