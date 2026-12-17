import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.GradingOfCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.presheaf_map_map {Y : Scheme.{u}} {A B C : Y.Opens} (h1 : A ≤ B) (h2 : B ≤ C) (x : Γ(Y, C)) :
    Y.presheaf.map (homOfLE h1).op (Y.presheaf.map (homOfLE h2).op x) =
      Y.presheaf.map (homOfLE (h1.trans h2)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mem_weight_of_local (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (U : X.affineOpens) (hU : U ∈ c.charts) (f : Γ(X, U.1)) (l : ℤ)
    (h : ∀ x ∈ U.1, ∃ V ∈ c.charts, ∃ hV : V.1 ≤ U.1, x ∈ V.1 ∧ X.presheaf.map (homOfLE hV).op f ∈ c.weight V l) :
    f ∈ c.weight U l := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff]
  refine LaurentPolynomial.ext fun m => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq U.1 _ _ fun x hx => ?_
  obtain ⟨V, hV, hVU, hx', hw⟩ := h x hx
  refine ⟨V.1, hVU, hx', ?_⟩
  rw [← hc.2.2.2.2.1 U hU V hV hVU f m, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weight_pullback {Y : Scheme.{u}} (cX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (f : Y ⟶ X) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cX cY f)
    (U : X.affineOpens) (hU : U ∈ cX.charts) (V : Y.affineOpens) (hV : V ∈ cY.charts) (h : V.1 ≤ f ⁻¹ᵁ U.1)
    (s : Γ(X, U.1)) (l : ℤ) (hs : s ∈ cX.weight U l) :
    Y.presheaf.map (homOfLE h).op (f.app U.1 s) ∈ cY.weight V l := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff]
  refine LaurentPolynomial.ext fun m => ?_
  rw [hf.2 U hU V hV h s m, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  split_ifs <;> simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
