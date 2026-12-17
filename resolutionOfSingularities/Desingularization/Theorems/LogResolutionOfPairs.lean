import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.SingularLocus

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem logResolutionOfPairsTheorem_of (h : StrictLogResolutionTheorem.{u}) :
    LogResolutionOfPairsTheorem.{u} := by
  intro X _ hQE hR Z hZ hF
  have := hR
  have hcl := isClosed_singularLocus hQE
  let B : TopologicalSpace.Closeds X := ⟨(Z : Set X) ∪ singularLocus X, Z.2.union hcl⟩
  have hint : interior (B : Set X) = ∅ := by
    show interior ((Z : Set X) ∪ singularLocus X) = ∅
    exact (interior_union_isClosed_of_interior_empty Z.2 interior_singularLocus).trans hZ
  obtain ⟨J, W, π, hJ, hbl, hprop, hreg, hsnc, -, -⟩ :=
    h X hQE hR B Set.subset_union_right hint hF
  let U : X.Opens := ⟨(B : Set X)ᶜ, B.2.isOpen_compl⟩
  refine ⟨U, J, W, π, rfl, hJ, hbl, hprop, hreg,
    isIso_morphismRestrict_of_isBlowup hbl U (fun x hx hxJ => hx (hJ hxJ)), ?_⟩
  convert hsnc using 3
  ext1
  simp only [U, B]
  simp

end Desingularization
