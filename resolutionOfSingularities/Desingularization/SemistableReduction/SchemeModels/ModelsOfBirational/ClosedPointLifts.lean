import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace ModelsOfBirational

theorem germ_stalkClosedPointTo_congr {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R] {φ ψ : Spec R ⟶ X} (e : φ = ψ)
    (W : X.Opens) (h1 : φ.base (IsLocalRing.closedPoint R) ∈ W) (h2 : ψ.base (IsLocalRing.closedPoint R) ∈ W) :
    X.presheaf.germ W _ h1 ≫ Scheme.stalkClosedPointTo φ = X.presheaf.germ W _ h2 ≫ Scheme.stalkClosedPointTo ψ := by
  subst e
  rfl

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

set_option backward.isDefEq.respectTransparency false in
theorem stalkClosedPointTo_stalkMap_apply_eq_stalkToField (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : _root_.Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x))
    (h : Spec (CommRingCat.of L) ⟶ S') (hh : h ≫ f = Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra M x L hd)
    (hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x)
    (c : S.presheaf.stalk (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))) :
    ((Scheme.stalkClosedPointTo h).hom ((f.stalkMap _).hom c) : K) =
      Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) c := by
  obtain ⟨W, hW, s, rfl⟩ := S.presheaf.exists_germ_eq c
  have hx : x ∈ W := hfy ▸ hW
  have h2 : (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra M x L hd).base
      (IsLocalRing.closedPoint (CommRingCat.of L)) ∈ W := by
    rw [Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra_closedPoint]
    exact hx
  have e1 := congrArg (fun φ => φ.hom s) (germ_stalkClosedPointTo_congr hh W hW h2)
  simp only [Scheme.stalkClosedPointTo_comp] at e1
  have key : S.presheaf.germ W _ h2 ≫ Scheme.stalkClosedPointTo
      (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra M x L hd) =
      S.presheaf.germ W x hx ≫ CommRingCat.ofHom
        (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.stalkToSubalgebra M x L hd.1) := by
    rw [Scheme.germ_stalkClosedPointTo,
      ← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra_appLE M x L hd W hx]
    simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rfl
  have e2 := congrArg (fun φ => φ.hom s) key
  have e3 : (((Scheme.stalkClosedPointTo h).hom ((f.stalkMap _).hom ((S.presheaf.germ W _ hW).hom s)) : L) : K) =
      ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.stalkToSubalgebra M x L hd.1
        ((S.presheaf.germ W x hx).hom s) : L) : K) :=
    congrArg (fun t : L => (t : K)) (e1.trans e2)
  refine e3.trans ?_
  rw [Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.stalkToSubalgebra_apply_coe]
  simp only [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField, RingHom.coe_comp,
    Function.comp_apply]
  erw [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ,
    Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ]

set_option backward.isDefEq.respectTransparency false in
theorem stalkClosedPointTo_apply_eq_stalkToField (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : _root_.Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x))
    (h : Spec (CommRingCat.of L) ⟶ S') (hh : h ≫ f = Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra M x L hd)
    (hfy : f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x)
    (b : S'.presheaf.stalk (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) :
    ((Scheme.stalkClosedPointTo h).hom b : K) =
      Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) b := by
  have hA : ∀ c : S.presheaf.stalk (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))),
      (((Scheme.stalkClosedPointTo h).hom ((f.stalkMap (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom c) : L) : K) =
        Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) ((f.stalkMap (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom c) := by
    intro c
    rw [stalkClosedPointTo_stalkMap_apply_eq_stalkToField M f x L hd h hh hfy c]
    simp only [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField, RingHom.coe_comp,
      Function.comp_apply]
    rw [← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap_stalkToFunctionField
        f U0 hU0 (h.base (IsLocalRing.closedPoint (CommRingCat.of L))) c,
      Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational_functionFieldMap,
      ← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldEquiv_apply f U0 hU0,
      RingEquiv.symm_apply_apply]
  
  obtain ⟨V, hVa, hyV, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (x := f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) (U := ⊤) trivial
  have : Nonempty V := ⟨⟨f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))), hyV⟩⟩
  have := AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen S V hVa
  obtain ⟨⟨a, t⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Γ(S, V))
    ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldEquiv f U0 hU0).symm
      ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom b))
  simp only at hz
  have hgen : ∀ r : Γ(S, V), (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).hom
      ((S.presheaf.germ V (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) hyV).hom r) = algebraMap Γ(S, V) S.functionField r := by
    intro r
    rw [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ]
    rfl
  have hrel : b * (f.stalkMap (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom ((S.presheaf.germ V (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) hyV).hom t) =
      (f.stalkMap (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom ((S.presheaf.germ V (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) hyV).hom a) := by
    apply Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_injective (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))
    rw [map_mul,
      ← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap_stalkToFunctionField f U0 hU0,
      ← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap_stalkToFunctionField f U0 hU0,
      hgen, hgen, ← hz, map_mul, ← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldEquiv_apply f U0 hU0
        ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldEquiv f U0 hU0).symm _),
      RingEquiv.apply_symm_apply]
  have hne : (f.stalkMap (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom ((S.presheaf.germ V (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) hyV).hom t) ≠ 0 := by
    intro h0
    have h1 := congrArg (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom h0
    rw [map_zero,
      ← Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap_stalkToFunctionField f U0 hU0,
      hgen, map_eq_zero_iff _ (RingHom.injective _)] at h1
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2 h1
  have hne' : Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))
      ((f.stalkMap (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))).hom ((S.presheaf.germ V (f.base (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) hyV).hom t)) ≠ 0 :=
    (map_ne_zero_iff _ (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField_injective (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L))))).mpr hne
  have key := congrArg (fun r => (((Scheme.stalkClosedPointTo h).hom r : L) : K)) hrel
  have key' := congrArg (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0) (h.base (IsLocalRing.closedPoint (CommRingCat.of L)))) hrel
  simp only [map_mul, Subalgebra.coe_mul] at key key'
  rw [← hA] at hne'
  apply mul_right_cancel₀ hne'
  rw [key, hA, ← key', hA]

set_option backward.isDefEq.respectTransparency false in
theorem exists_dominated_of_ideal_map_eq_span_singleton (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x : S) (L : Subalgebra k K) [IsLocalRing L]
    (hd : _root_.Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x)) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L) (hj : (j : K) ≠ 0)
    (hspan : Ideal.map ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    ∃ y' : S', f.base y' = x ∧ _root_.Desingularization.LogRegularModels.Dominates L ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).stalkSubalgebra y') := by
  obtain ⟨g, hg, -⟩ := hf.2 _ (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra M x L hd)
    (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.isLocallyGeneratedByNonZeroDivisor_comap_fromSpecSubalgebra
      M x L hd I V hV j hj hspan)
  have hgx : f.base (g.base (IsLocalRing.closedPoint (CommRingCat.of L))) = x := by
    change (g ≫ f).base _ = x
    rw [hg, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.fromSpecSubalgebra_closedPoint]
  refine ⟨g.base (IsLocalRing.closedPoint (CommRingCat.of L)), hgx, ?_⟩
  exact Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.dominates_stalkSubalgebra_of_isLocalHom _
    (Scheme.stalkClosedPointTo g).hom
    (fun b => stalkClosedPointTo_apply_eq_stalkToField M f U0 hU0 x L hd g hg hgx b)
end
end ModelsOfBirational
end Desingularization.SemistableReduction.SchemeModels
