import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityOfInvariants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.coeff_mem_of_mem_map_C {R : Type u} [CommRing R] (I : Ideal R) (P : LaurentPolynomial R)
    (hP : P ∈ Ideal.map (LaurentPolynomial.C : R →+* LaurentPolynomial R) I) (m : ℤ) : P.coeff m ∈ I := by
  refine Submodule.span_induction (p := fun z _ => ∀ m : ℤ, z.coeff m ∈ I) ?_ ?_ ?_ ?_ hP m
  · rintro _ ⟨a, ha, rfl⟩ m
    rw [LaurentPolynomial.C_apply]
    split_ifs
    · exact ha
    · exact zero_mem _
  · intro m
    simp
  · intro x y _ _ hx hy m
    rw [AddMonoidAlgebra.coeff_add]
    exact add_mem (hx m) (hy m)
  · intro a x _ hx m
    classical
    rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    dsimp only
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx j)
    · exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.homogeneous_of_invariant : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.InvariantIdealsAreHomogeneous.{u} := by
  intro X W c pr act τ hA I hI V hV g hg l
  obtain ⟨h, haff, hbij, hact⟩ := hA V hV
  set E := LaurentPolynomial.eval₂ (pr.app V.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ V.1)) with hE
  let P : W.affineOpens := ⟨pr ⁻¹ᵁ V.1, haff⟩
  have e_pr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X W pr I V P le_rfl
  have e_act := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X W act I V P h.ge
  have h1 : (act.appLE V.1 P.1 h.ge).hom g = E (c.coaction V g) := by
    rw [← hact g]
    simp [Scheme.Hom.appLE]
  have key : E (c.coaction V g) ∈ Ideal.map (pr.appLE V.1 P.1 le_rfl).hom (I.ideal V) := by
    rw [← e_pr, ← hI, e_act, ← h1]
    exact Ideal.mem_map_of_mem _ hg
  have hpr : (pr.appLE V.1 P.1 le_rfl).hom = E.comp LaurentPolynomial.C := by
    ext a
    simp [Scheme.Hom.appLE, hE, LaurentPolynomial.eval₂_C, P]
  rw [hpr, ← Ideal.map_map] at key
  have h2 : c.coaction V g ∈ Ideal.map LaurentPolynomial.C (I.ideal V) := by
    have h3 := Ideal.comap_map_of_bijective E hbij (I := Ideal.map (LaurentPolynomial.C) (I.ideal V))
    rw [← h3]
    exact key
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.coeff_mem_of_mem_map_C _ _ h2 l

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityOfInvariants
