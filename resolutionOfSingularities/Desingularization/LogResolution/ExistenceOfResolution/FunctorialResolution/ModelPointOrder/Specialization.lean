import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupValuativeSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupValuativeSeparationSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.Specialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.eval_stalkSpecializes {x y : S} (h : x ⤳ y) (a : S.presheaf.stalk y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToField M x ((S.presheaf.stalkSpecializes h).hom a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToField M y a := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToField, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField]
  exact congrArg M.φ (TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf _ h a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.modelPoint_le_of_specializes {x y : S} (h : x ⤳ y) : M.point y ≤ M.point x := by
  intro f hf
  have hmem : f ∈ (M.point y : Set K) := hf
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.point_eq_range_stalkToField] at hmem
  obtain ⟨a, rfl⟩ := hmem
  have hres : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToField M y a ∈ (M.point x : Set K) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.point_eq_range_stalkToField]
    exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.eval_stalkSpecializes M h a⟩
  exact hres

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_of_modelPoint_le {x y : S} (hle : M.point y ≤ M.point x) : x ⤳ y := by
  obtain ⟨O, hO, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.exists_valuationSubalgebra_dominates_point M x
  have hVx : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToField M x a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.valuationSubringOfSubalgebra O hO :=
    fun a => hx.1 (Algebra.subset_adjoin ⟨a, rfl⟩)
  have hVy : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToField M y a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.valuationSubringOfSubalgebra O hO :=
    fun a => hx.1 (hle (Algebra.subset_adjoin ⟨a, rfl⟩))
  have := M.sep
  let t : S ⟶ ⊤_ Scheme := M.s ≫ Limits.terminal.from _
  let sq : ValuativeCommSq t :=
    { R := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.valuationSubringOfSubalgebra O hO, K := K,
      i₁ := Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.functionFieldHom M) ≫
        S.fromSpecStalk (genericPoint S),
      i₂ := Limits.terminal.from _,
      commSq := ⟨Limits.terminal.hom_ext _ _⟩ }
  have hu : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion t sq
  let Lx : sq.commSq.LiftStruct :=
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.fromSpecValuationSubring M x _ hVx, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.specMap_comp_fromSpecValuationSubring M x _ hVx, Limits.terminal.hom_ext _ _⟩
  let Ly : sq.commSq.LiftStruct :=
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.fromSpecValuationSubring M y _ hVy, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.specMap_comp_fromSpecValuationSubring M y _ hVy, Limits.terminal.hom_ext _ _⟩
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.fromSpecValuationSubring M x _ hVx = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.fromSpecValuationSubring M y _ hVy :=
    congrArg CommSq.LiftStruct.l (Subsingleton.elim Lx Ly)
  have hx' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.fromSpecValuationSubring_closedPoint M x O hO hx hVx
  rw [e] at hx'
  have hr : x ∈ Set.range (S.fromSpecStalk y) :=
    ⟨Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.stalkToValuationSubring M y (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.valuationSubringOfSubalgebra O hO) hVy))
      (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.ValuativeSeparation.valuationSubringOfSubalgebra O hO)), hx'⟩
  rw [Scheme.range_fromSpecStalk] at hr
  exact hr

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_iff_modelPoint_le (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ModelPointOrder k := by
  intro K _ _ _ S _ M x y
  exact ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.modelPoint_le_of_specializes M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_of_modelPoint_le M⟩, fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.point_injective M h⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.Specialization
