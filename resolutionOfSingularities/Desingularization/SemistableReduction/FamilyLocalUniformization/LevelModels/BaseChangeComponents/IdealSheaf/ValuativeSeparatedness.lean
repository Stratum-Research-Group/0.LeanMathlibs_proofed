import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace ValuationSubringPoint
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x) := by
  have h1 : Function.Injective (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom :=
    IsFractionRing.injective (S.presheaf.stalk x) S.functionField
  exact M.bij.1.comp h1

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x).range := M.kin x c

theorem coe_stalkSubalgebra_eq_range (x : S) : (M.stalkSubalgebra x : Set K) = Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x) := by
  apply le_antisymm
  · let T : Subalgebra k K := { (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x).range with algebraMap_mem' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.algebraMap_mem_range_stalkToField M x }
    have hT : M.stalkSubalgebra x ≤ T := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    intro f hf
    obtain ⟨a, ha⟩ := hT hf
    exact ⟨a, ha⟩
  · rintro _ ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨a, rfl⟩

def toValuationSubring (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) : ValuationSubring K :=
  { O.toSubring with mem_or_inv_mem' := h }

noncomputable def stalkToValuationSubring (x : S) (V : ValuationSubring K) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ V) :
    S.presheaf.stalk x →+* V :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x).codRestrict V hV

theorem isLocalHom_stalkToValuationSubring (x : S) (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O)
    (hx : Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x)) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) :
    IsLocalHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToValuationSubring M x (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) hV) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨u, hu⟩ := ha
  have hfO : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ O := hV a
  have e1 : ((u : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) : K) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a := by rw [hu]; rfl
  have e2 : (((u⁻¹ : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h)ˣ) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) : K) * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a = 1 := by
    rw [← e1]; exact_mod_cast congrArg Subtype.val u.inv_mul
  have hf0 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ≠ 0 := right_ne_zero_of_mul_eq_one e2
  have hfi : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a)⁻¹ ∈ O := by
    rw [← eq_inv_of_mul_eq_one_left e2]; exact (((u⁻¹ : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h)ˣ) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h)).2
  have hU : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a) := by
    by_contra hn
    have hh := hx.2 ⟨Algebra.subset_adjoin ⟨a, rfl⟩, hn⟩
    exact hh.2 ⟨hfO, hf0, hfi⟩
  have hb : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a)⁻¹ ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x) := by
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.coe_stalkSubalgebra_eq_range M x]; exact hU.2.2
  obtain ⟨b, hb⟩ := hb
  have hab : a * b = 1 :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField_injective M x (by rw [map_mul, hb, map_one]; exact mul_inv_cancel₀ hf0)
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

noncomputable def functionFieldHom : S.functionField ⟶ CommRingCat.of K := CommRingCat.ofHom M.φ

noncomputable def fromSpecValuationSubring (x : S) (V : ValuationSubring K) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ V) :
    Spec (CommRingCat.of V) ⟶ S :=
  Spec.map (CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToValuationSubring M x V hV)) ≫ S.fromSpecStalk x

theorem specMap_comp_fromSpecValuationSubring (x : S) (V : ValuationSubring K) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ V) :
    Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring M x V hV =
      Spec.map (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.functionFieldHom M) ≫
        S.fromSpecStalk (genericPoint S) := by
  have e : CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToValuationSubring M x V hV) ≫ CommRingCat.ofHom (algebraMap V K) =
      Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.functionFieldHom M := by
    ext a; rfl
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring, ← Category.assoc, ← Spec.map_comp, e]
  simp only [Spec.map_comp, Category.assoc, Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem fromSpecValuationSubring_closedPoint (x : S) (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O)
    (hx : Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x)) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring M x (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) hV (IsLocalRing.closedPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h)) = x := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.isLocalHom_stalkToValuationSubring M x O h hx hV
  show S.fromSpecStalk x (Spec.map (CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToValuationSubring M x (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h) hV))
    (IsLocalRing.closedPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O h))) = x
  rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

theorem exists_valuationSubalgebra_dominates (x : S) :
    ∃ O : Subalgebra k K, (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) ∧ Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x) := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x)
  let O : Subalgebra k K :=
    { A.toSubring with
      algebraMap_mem' := fun c => by
        obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.algebraMap_mem_range_stalkToField M x c
        rw [← ha]; exact hA a }
  have hpt : ∀ f ∈ M.stalkSubalgebra x, ∃ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a = f := fun f hf => by
    have hf' : f ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x) := by rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.coe_stalkSubalgebra_eq_range M x]; exact hf
    exact hf'
  refine ⟨O, A.mem_or_inv_mem, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := hpt f hf
    exact hA a
  · rintro f ⟨hf, hn⟩
    obtain ⟨a, rfl⟩ := hpt _ hf
    refine ⟨hA a, fun hu => hn ?_⟩
    obtain ⟨-, h0, hi⟩ := hu
    have hunit : IsUnit ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x).codRestrict A.toSubring hA a) :=
      ⟨⟨_, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    obtain ⟨u, hu⟩ := hloc.map_nonunit a hunit
    have hab : a * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    have e : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x ↑u⁻¹ = (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, hab, map_one]
    refine ⟨hf, h0, ?_⟩
    rw [← e]
    exact Algebra.subset_adjoin ⟨_, rfl⟩

end ValuationSubringPoint

open Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint in
theorem valuationDominatedPointUnique (k : Type u) [Field k] : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationDominatedPointUnique k := by
  intro K _ _ S _ M x y O hO hx hy
  have hVx : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M x a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O hO := fun a => hx.1 (Algebra.subset_adjoin ⟨a, rfl⟩)
  have hVy : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField M y a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O hO := fun a => hy.1 (Algebra.subset_adjoin ⟨a, rfl⟩)
  have := M.sep
  let t : S ⟶ ⊤_ Scheme := Limits.terminal.from S
  let sq : ValuativeCommSq t :=
    { R := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.toValuationSubring O hO, K := K,
      i₁ := Spec.map (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.functionFieldHom M) ≫
        S.fromSpecStalk (genericPoint S),
      i₂ := Limits.terminal.from _,
      commSq := ⟨Limits.terminal.hom_ext _ _⟩ }
  have hu : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion t sq
  let Lx : sq.commSq.LiftStruct :=
    ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring M x _ hVx, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.specMap_comp_fromSpecValuationSubring M x _ hVx, Limits.terminal.hom_ext _ _⟩
  let Ly : sq.commSq.LiftStruct :=
    ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring M y _ hVy, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.specMap_comp_fromSpecValuationSubring M y _ hVy, Limits.terminal.hom_ext _ _⟩
  have e : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring M x _ hVx = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring M y _ hVy :=
    congrArg CommSq.LiftStruct.l (Subsingleton.elim Lx Ly)
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring_closedPoint M x O hO hx hVx, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.fromSpecValuationSubring_closedPoint M y O hO hy hVy, e]

open Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint in
theorem stalkSubalgebra_injective {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  obtain ⟨O, hO, hx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.exists_valuationSubalgebra_dominates M x
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.valuationDominatedPointUnique k K S M x y O hO hx (h ▸ hx)
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
