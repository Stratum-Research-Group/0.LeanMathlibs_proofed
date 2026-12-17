import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IdealSheafOfIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SeparatedValuativeCriterion
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuativeSeparatedness.stalkToField_injective M x

theorem isUnitIn_stalkToField_iff (x : S) (s : S.presheaf.stalk x) : IsUnitIn (M.stalkSubalgebra x) (stalkToField M x s) ↔ IsUnit s := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨t, ht⟩ := (mem_stalkSubalgebra M).1 hinv
    have h : s * t = 1 := stalkToField_injective M x (by rw [map_mul, map_one, ht, mul_inv_cancel₀ h0])
    exact ⟨⟨s, t, h, by rw [mul_comm]; exact h⟩, rfl⟩
  · intro hs
    obtain ⟨t, hst⟩ := hs.exists_right_inv
    have h1 : stalkToField M x s * stalkToField M x t = 1 := by rw [← map_mul, hst, map_one]
    refine ⟨(mem_stalkSubalgebra M).2 ⟨s, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact (mem_stalkSubalgebra M).2 ⟨t, rfl⟩

theorem spanIn_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : spanIn R T ⊆ spanIn R' T := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span ht
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have := Submodule.smul_mem _ (⟨r, h r.2⟩ : R') ha
    rwa [Subalgebra.smul_def] at this ⊢

theorem dominates_trans {O R R' : Subalgebra k K} (h1 : Dominates O R) (h2 : Dominates R R') : Dominates O R' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K)
  (f : S' ⟶ S)

theorem stalkToField_stalkMap_of_isCompatible (hC : IsCompatible M M' f) (x' : S') (a : S.presheaf.stalk (f.base x')) :
    stalkToField M' x' ((f.stalkMap x').hom a) = stalkToField M (f.base x') a := hC x' a

theorem dominates_of_isCompatible (hC : IsCompatible M M' f) (x' : S') : Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  constructor
  · intro r hr
    obtain ⟨s, rfl⟩ := (mem_stalkSubalgebra M).1 hr
    exact (mem_stalkSubalgebra M').2 ⟨_, stalkToField_stalkMap_of_isCompatible M M' f hC x' s⟩
  · rintro r ⟨hr, hnu⟩
    obtain ⟨s, rfl⟩ := (mem_stalkSubalgebra M).1 hr
    rw [isUnitIn_stalkToField_iff] at hnu
    rw [← stalkToField_stalkMap_of_isCompatible M M' f hC x' s]
    refine ⟨(mem_stalkSubalgebra M').2 ⟨_, rfl⟩, ?_⟩
    rw [isUnitIn_stalkToField_iff]
    exact fun hu => hnu ((isUnit_map_iff (f.stalkMap x').hom s).1 hu)

theorem eq_base_of_dominates (y : S) (x' : S') (hC : IsCompatible M M' f) (h : Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra y)) : y = f.base x' := by
  obtain ⟨O, hO, hd⟩ := ValuativeSeparatedness.exists_valuationSubalgebra_dominates_stalkSubalgebra M' x'
  exact eq_of_valuationRing_dominates k K S M y (f.base x') O hO (dominates_trans hd h) (dominates_trans hd (dominates_of_isCompatible M M' f hC x'))

theorem germ_appLE_eq_stalkMap_germ {V : S.Opens} {U' : S'.Opens} (e : U' ≤ f ⁻¹ᵁ V) {x' : S'} (hx' : x' ∈ U') (a : Γ(S, V)) :
    (S'.presheaf.germ U' x' hx').hom ((f.appLE V U' e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx')).hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
    ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

end
end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
