import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem stalkToField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M x) := by
  exact Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField_injective M x

theorem isUnitIn_stalkToField_iff (x : S) (s : S.presheaf.stalk x) : _root_.Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M x s) ↔ IsUnit s := by
  show (_ ∈ M.stalkSubalgebra x ∧ _ ≠ 0 ∧ _ ∈ M.stalkSubalgebra x) ↔ IsUnit s
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨t, ht⟩ := (mem_stalkSubalgebra M).1 hinv
    refine isUnit_iff_exists_inv.2 ⟨t, stalkToField_injective M x ?_⟩
    rw [map_mul, ht, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(mem_stalkSubalgebra M).2 ⟨_, rfl⟩, ?_, (mem_stalkSubalgebra M).2 ⟨((u⁻¹ : Units _) : S.presheaf.stalk x), map_units_inv _ u⟩⟩
    intro h
    have h1 := congrArg (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M x) u.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : _root_.Desingularization.LogRegularModels.spanIn R T ⊆ _root_.Desingularization.LogRegularModels.spanIn R' T := by
  intro y hy
  change y ∈ Submodule.span R' T
  change y ∈ Submodule.span R T at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r z _ hz => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : R') hz

theorem dominates_trans {O R R' : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates O R) (h2 : _root_.Desingularization.LogRegularModels.Dominates R R') : _root_.Desingularization.LogRegularModels.Dominates O R' := by
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K)
  (f : S' ⟶ S)

theorem stalkToField_stalkMap_of_isCompatible (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f) (x' : S') (a : S.presheaf.stalk (f.base x')) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M' x' ((f.stalkMap x').hom a) = Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M (f.base x') a := by
  exact hC x' a

theorem dominates_of_isCompatible (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f) (x' : S') : _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra M).1 hy
    exact (mem_stalkSubalgebra M').2 ⟨_, stalkToField_stalkMap_of_isCompatible M M' f hC x' a⟩
  · obtain ⟨hyR, hyU⟩ := hy
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra M).1 hyR
    rw [isUnitIn_stalkToField_iff] at hyU
    rw [← stalkToField_stalkMap_of_isCompatible M M' f hC x' a]
    refine ⟨(mem_stalkSubalgebra M').2 ⟨_, rfl⟩, ?_⟩
    rw [isUnitIn_stalkToField_iff]
    exact fun hu => hyU ((isUnit_map_iff (f.stalkMap x').hom a).1 hu)

theorem eq_base_of_dominates (y : S) (x' : S') (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f) (h : _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra y)) : y = f.base x' := by
  obtain ⟨O, hO, hdom⟩ := SeparatedModels.exists_valuationSubalgebra_dominates_stalkSubalgebra M' x'
  have hy := dominates_trans hdom h
  have hz := dominates_trans hdom (dominates_of_isCompatible M M' f hC x')
  have hVy : ∀ a, SeparatedModels.stalkToField M y a ∈ SeparatedModels.valuationSubringOfMemOrInvMem O hO :=
    fun a => (hy.1 ((mem_stalkSubalgebra M).2 ⟨a, rfl⟩) :)
  have hVz : ∀ a, SeparatedModels.stalkToField M (f.base x') a ∈ SeparatedModels.valuationSubringOfMemOrInvMem O hO :=
    fun a => (hz.1 ((mem_stalkSubalgebra M).2 ⟨a, rfl⟩) :)
  have := M.sep
  let t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    Spec.map (CommRingCat.ofHom ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom))
  let g₁ := SeparatedModels.fromSpecValuationSubring M y _ hVy
  let g₂ := SeparatedModels.fromSpecValuationSubring M (f.base x') _ hVz
  let sq : ValuativeCommSq (M.s ≫ t) :=
    ⟨SeparatedModels.valuationSubringOfMemOrInvMem O hO, K,
      Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ S.fromSpecStalk (genericPoint S),
      g₁ ≫ M.s ≫ t,
      ⟨by rw [← SeparatedModels.specMap_comp_fromSpecValuationSubring M y _ hVy, Category.assoc]⟩⟩
  have hsub : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion (M.s ≫ t) sq
  let l₁ : sq.commSq.LiftStruct :=
    ⟨g₁, SeparatedModels.specMap_comp_fromSpecValuationSubring M y _ hVy, rfl⟩
  let l₂ : sq.commSq.LiftStruct :=
    ⟨g₂, SeparatedModels.specMap_comp_fromSpecValuationSubring M (f.base x') _ hVz,
      specULiftZIsTerminal.hom_ext _ _⟩
  have hl : g₁ = g₂ := congrArg CommSq.LiftStruct.l (Subsingleton.elim l₁ l₂)
  calc y = g₁ (IsLocalRing.closedPoint _) :=
        (SeparatedModels.fromSpecValuationSubring_closedPoint M y O hO hy hVy).symm
    _ = g₂ (IsLocalRing.closedPoint _) := by rw [hl]
    _ = f.base x' := SeparatedModels.fromSpecValuationSubring_closedPoint M (f.base x') O hO hz hVz

theorem germ_appLE_apply {V : S.Opens} {U' : S'.Opens} (e : U' ≤ f ⁻¹ᵁ V) {x' : S'} (hx' : x' ∈ U') (a : Γ(S, V)) :
    (S'.presheaf.germ U' x' hx').hom ((f.appLE V U' e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx')).hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

end
end SectionSubalgebras
end Desingularization.SemistableReduction.SchemeModels
