import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SeparatedModels
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) := by
  have h1 : Function.Injective (stalkToFunctionField x).hom :=
    IsFractionRing.injective (S.presheaf.stalk x) S.functionField
  exact M.bij.1.comp h1

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ (stalkToField M x).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.germ ⊤ x trivial).hom (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [stalkToField, RingHom.comp_apply]
  have key : S.presheaf.germ ⊤ x trivial ≫ stalkToFunctionField x = S.presheaf.germ ⊤ (genericPoint S) trivial :=
    TopCat.Presheaf.germ_stalkSpecializes _ _ _
  rw [← key]; rfl

theorem coe_stalkSubalgebra_eq_range (x : S) : (M.stalkSubalgebra x : Set K) = Set.range (stalkToField M x) := by
  apply le_antisymm
  · let T : Subalgebra k K := { (stalkToField M x).range with algebraMap_mem' := algebraMap_mem_range_stalkToField M x }
    have : M.stalkSubalgebra x ≤ T := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    intro f hf
    obtain ⟨a, ha⟩ := this hf
    exact ⟨a, ha⟩
  · rintro _ ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨a, rfl⟩

def valuationSubringOfMemOrInvMem (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) : ValuationSubring K :=
  { O.toSubring with mem_or_inv_mem' := h }

noncomputable def stalkToValuationSubring (x : S) (V : ValuationSubring K) (hV : ∀ a, stalkToField M x a ∈ V) :
    S.presheaf.stalk x →+* V :=
  (stalkToField M x).codRestrict V hV

theorem isLocalHom_stalkToValuationSubring (x : S) (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O)
    (hx : Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x)) (hV : ∀ a, stalkToField M x a ∈ valuationSubringOfMemOrInvMem O h) :
    IsLocalHom (stalkToValuationSubring M x (valuationSubringOfMemOrInvMem O h) hV) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨u, hu⟩ := ha
  have hfO : stalkToField M x a ∈ O := hV a
  have e1 : ((u : valuationSubringOfMemOrInvMem O h) : K) = stalkToField M x a := by rw [hu]; rfl
  have e2 : (((u⁻¹ : (valuationSubringOfMemOrInvMem O h)ˣ) : valuationSubringOfMemOrInvMem O h) : K) * stalkToField M x a = 1 := by
    rw [← e1]; exact_mod_cast congrArg Subtype.val u.inv_mul
  have hf0 : stalkToField M x a ≠ 0 := right_ne_zero_of_mul_eq_one e2
  have hfi : (stalkToField M x a)⁻¹ ∈ O := by
    rw [← eq_inv_of_mul_eq_one_left e2]; exact (((u⁻¹ : (valuationSubringOfMemOrInvMem O h)ˣ) : valuationSubringOfMemOrInvMem O h)).2
  have hU : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (stalkToField M x a) := by
    by_contra hn
    have := hx.2 ⟨Algebra.subset_adjoin ⟨a, rfl⟩, hn⟩
    exact this.2 ⟨hfO, hf0, hfi⟩
  have hb : (stalkToField M x a)⁻¹ ∈ Set.range (stalkToField M x) := by
    rw [← coe_stalkSubalgebra_eq_range M x]; exact hU.2.2
  obtain ⟨b, hb⟩ := hb
  have hab : a * b = 1 := stalkToField_injective M x (by rw [map_mul, hb, map_one]; exact mul_inv_cancel₀ hf0)
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

noncomputable def functionFieldToFieldHom : S.functionField ⟶ CommRingCat.of K := CommRingCat.ofHom M.φ

noncomputable def fromSpecValuationSubring (x : S) (V : ValuationSubring K) (hV : ∀ a, stalkToField M x a ∈ V) :
    Spec (CommRingCat.of V) ⟶ S :=
  Spec.map (CommRingCat.ofHom (stalkToValuationSubring M x V hV)) ≫ S.fromSpecStalk x

theorem specMap_comp_fromSpecValuationSubring (x : S) (V : ValuationSubring K) (hV : ∀ a, stalkToField M x a ∈ V) :
    Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ fromSpecValuationSubring M x V hV =
      Spec.map (functionFieldToFieldHom M) ≫
        S.fromSpecStalk (genericPoint S) := by
  have e : CommRingCat.ofHom (stalkToValuationSubring M x V hV) ≫ CommRingCat.ofHom (algebraMap V K) =
      stalkToFunctionField x ≫ functionFieldToFieldHom M := by
    ext a; rfl
  rw [fromSpecValuationSubring, ← Category.assoc, ← Spec.map_comp, e]
  simp only [Spec.map_comp, Category.assoc, stalkToFunctionField, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem fromSpecValuationSubring_closedPoint (x : S) (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O)
    (hx : Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x)) (hV : ∀ a, stalkToField M x a ∈ valuationSubringOfMemOrInvMem O h) :
    fromSpecValuationSubring M x (valuationSubringOfMemOrInvMem O h) hV (IsLocalRing.closedPoint (valuationSubringOfMemOrInvMem O h)) = x := by
  have := isLocalHom_stalkToValuationSubring M x O h hx hV
  show S.fromSpecStalk x (Spec.map (CommRingCat.ofHom (stalkToValuationSubring M x (valuationSubringOfMemOrInvMem O h) hV))
    (IsLocalRing.closedPoint (valuationSubringOfMemOrInvMem O h))) = x
  rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

end SeparatedModels

open Desingularization.SemistableReduction.SchemeModels.SeparatedModels in
theorem eq_of_dominated_by_valuationRing (k : Type u) [Field k] : EqOfDominatedByValuationRing k := by
  intro K _ _ S _ M x y O hO hx hy
  have hVx : ∀ a, stalkToField M x a ∈ valuationSubringOfMemOrInvMem O hO := fun a => hx.1 (Algebra.subset_adjoin ⟨a, rfl⟩)
  have hVy : ∀ a, stalkToField M y a ∈ valuationSubringOfMemOrInvMem O hO := fun a => hy.1 (Algebra.subset_adjoin ⟨a, rfl⟩)
  have := M.sep
  let t : S ⟶ ⊤_ Scheme := M.s ≫ Limits.terminal.from _
  let sq : ValuativeCommSq t :=
    { R := valuationSubringOfMemOrInvMem O hO, K := K,
      i₁ := Spec.map (functionFieldToFieldHom M) ≫
        S.fromSpecStalk (genericPoint S),
      i₂ := Limits.terminal.from _,
      commSq := ⟨Limits.terminal.hom_ext _ _⟩ }
  have hu : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion t sq
  let Lx : sq.commSq.LiftStruct := ⟨fromSpecValuationSubring M x _ hVx, specMap_comp_fromSpecValuationSubring M x _ hVx, Limits.terminal.hom_ext _ _⟩
  let Ly : sq.commSq.LiftStruct := ⟨fromSpecValuationSubring M y _ hVy, specMap_comp_fromSpecValuationSubring M y _ hVy, Limits.terminal.hom_ext _ _⟩
  have e : fromSpecValuationSubring M x _ hVx = fromSpecValuationSubring M y _ hVy := congrArg CommSq.LiftStruct.l (Subsingleton.elim Lx Ly)
  rw [← fromSpecValuationSubring_closedPoint M x O hO hx hVx, ← fromSpecValuationSubring_closedPoint M y O hO hy hVy, e]

end Desingularization.SemistableReduction.SchemeModels
