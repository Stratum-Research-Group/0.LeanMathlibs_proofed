import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Torsion
open scoped TensorProduct
open KaehlerDifferential
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

section
variable {O V L : Type u} [CommRing O] [CommRing V] [Field L] [Algebra O V] [Algebra V L] [Algebra O L]
  [IsScalarTower O V L]

noncomputable def toFractionRing (O V L : Type u) [CommRing O] [CommRing V] [Field L] [Algebra O V] [Algebra V L] [Algebra O L]
    [IsScalarTower O V L] (N : Type*) [AddCommGroup N] [Module O N] : V ⊗[O] N →ₗ[V] L ⊗[O] N :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap V L) (LinearMap.id : N →ₗ[O] N)

variable (R : Type*) [CommRing R] [Algebra R O] [Algebra R V] [Algebra R L] [IsScalarTower R O V] [IsScalarTower R V L]
  [IsScalarTower R O L]

theorem map_map_intCast (n : Ω[O⁄R]) :
    KaehlerDifferential.map R R V L (KaehlerDifferential.map R R O V n) = KaehlerDifferential.map R R O L n := by
  have hn : n ∈ Submodule.span O (Set.range (D R O)) := by rw [span_range_derivation]; trivial
  induction hn using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; simp [← IsScalarTower.algebraMap_apply]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    have h1 : KaehlerDifferential.map R R O V (a • x)
        = algebraMap O V a • KaehlerDifferential.map R R O V x := by rw [map_smul, algebraMap_smul]
    rw [h1, map_smul, hx, map_smul (KaehlerDifferential.map R R O L), algebraMap_smul]

theorem map_mapBaseChange (e : V ⊗[O] Ω[O⁄R]) :
    KaehlerDifferential.map R R V L (mapBaseChange R O V e) = mapBaseChange R O L (toFractionRing O V L _ e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x n =>
    simp only [toFractionRing, mapBaseChange_tmul, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      Algebra.linearMap_apply, map_smul, algebraMap_smul]
    rw [map_map_intCast]
  | add x y hx hy => simp only [map_add, hx, hy]

end

theorem injective_mapBaseChange_of_subsingleton_firstCotangentHomology (R : Type*) (S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (h : Subsingleton (Algebra.H1Cotangent S T)) :
    Function.Injective (mapBaseChange R S T) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

theorem subsingleton_firstCotangentHomology_of_injective_mapBaseChange (R : Type*) (S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (h : Subsingleton (Algebra.H1Cotangent R T))
    (hi : Function.Injective (mapBaseChange R S T)) : Subsingleton (Algebra.H1Cotangent S T) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : Algebra.H1Cotangent S T, x = 0 := by
    intro x
    have h1 : Algebra.H1Cotangent.δ R S T x = 0 :=
      hi (by rw [map_zero]; exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T _).2 ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R S T x).1 h1
    rw [Subsingleton.elim y 0, map_zero]
  rw [key x, key y]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
