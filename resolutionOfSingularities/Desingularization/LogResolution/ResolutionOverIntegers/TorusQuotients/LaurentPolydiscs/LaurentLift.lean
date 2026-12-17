import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralLaurentSubalgebra
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

abbrev LaurentRing (B : Type u) [CommRing B] (l : ℕ) := AddMonoidAlgebra B (Fin l →₀ ℤ)

section
variable {B F F' : Type u} [CommRing B] [CommRing F] [CommRing F'] {l : ℕ}

noncomputable def unitMonomialHom (t : Fin l → Fˣ) : Multiplicative (Fin l →₀ ℤ) →* F where
  toFun d := ((∏ i, t i ^ (Multiplicative.toAdd d) i : Fˣ) : F)
  map_one' := by simp
  map_mul' d e := by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [toAdd_mul, Finsupp.add_apply, zpow_add]

noncomputable def laurentLift (φ : B →+* F) (t : Fin l → Fˣ) : LaurentRing B l →+* F :=
  AddMonoidAlgebra.liftNCRingHom φ (unitMonomialHom t) (fun _ _ => Commute.all _ _)

theorem laurentLift_single (φ : B →+* F) (t : Fin l → Fˣ) (d : Fin l →₀ ℤ) (β : B) :
    laurentLift φ t (AddMonoidAlgebra.single d β) = φ β * ((∏ i, t i ^ d i : Fˣ) : F) := by
  simp [laurentLift, unitMonomialHom]

theorem laurentRing_ringHom_ext {f g : LaurentRing B l →+* F}
    (h : ∀ d β, f (AddMonoidAlgebra.single d β) = g (AddMonoidAlgebra.single d β)) : f = g :=
  AddMonoidAlgebra.ringHom_ext (fun b => h 0 b) (fun a => h a 1)

theorem comp_laurentLift (T : F →+* F') (φ : B →+* F) (t : Fin l → Fˣ) :
    T.comp (laurentLift φ t) = laurentLift (T.comp φ) (fun i => Units.map T.toMonoidHom (t i)) := by
  refine laurentRing_ringHom_ext fun d β => ?_
  rw [RingHom.comp_apply, laurentLift_single, laurentLift_single, map_mul]
  congr 1
  have e : (∏ i, (Units.map T.toMonoidHom (t i)) ^ d i) = Units.map T.toMonoidHom (∏ i, t i ^ d i) := by
    rw [map_prod]; simp [map_zpow]
  rw [e, Units.coe_map]; rfl

theorem laurentLift_mul_single (φ : B →+* F) (t γ : Fin l → Fˣ) (d : Fin l →₀ ℤ) (β : B) :
    laurentLift φ (t * γ) (AddMonoidAlgebra.single d β) =
      laurentLift φ t (AddMonoidAlgebra.single d β) * ((∏ i, γ i ^ d i : Fˣ) : F) := by
  rw [laurentLift_single, laurentLift_single, mul_assoc, ← Units.val_mul]
  congr 2
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, mul_zpow]

theorem eq_sum_single_coeff (f : LaurentRing B l) : f = ∑ d ∈ f.coeff.support, AddMonoidAlgebra.single d (f.coeff d) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rfl

theorem map_eq_sum_single_coeff (g : LaurentRing B l →+* F) (f : LaurentRing B l) :
    g f = ∑ d ∈ f.coeff.support, g (AddMonoidAlgebra.single d (f.coeff d)) := by
  conv_lhs => rw [eq_sum_single_coeff f]
  rw [map_sum]
end

theorem exists_ringHom_comp_eq_of_injective {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (i : S →+* T)
    (hi : Function.Injective i) (f : R →+* T) (h : ∀ x, ∃ y, i y = f x) :
    ∃ g : R →+* S, ∀ x, i (g x) = f x := by
  choose g hg using h
  let g' : R →+* S :=
    { toFun := g
      map_one' := hi (by rw [hg, map_one, map_one])
      map_mul' := fun x y => hi (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := hi (by rw [hg, map_zero, map_zero])
      map_add' := fun x y => hi (by rw [hg, map_add, map_add, hg, hg]) }
  exact ⟨g', hg⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
