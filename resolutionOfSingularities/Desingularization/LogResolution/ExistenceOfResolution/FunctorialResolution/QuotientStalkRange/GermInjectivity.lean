import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkRange.GermInjectivity
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkRange.germ_injective_of_isDomain {Y : Scheme.{u}} (V : Y.affineOpens) (x : Y) (hx : x ∈ V.1) [IsDomain Γ(Y, V.1)] :
    Function.Injective (Y.presheaf.germ V.1 x hx) := by
  let := Y.presheaf.algebra_section_stalk (U := V.1) ⟨x, hx⟩
  have := V.2.isLocalization_stalk ⟨x, hx⟩
  intro a b hab
  exact IsLocalization.injective (M := (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    (Y.presheaf.stalk x) (Ideal.primeCompl_le_nonZeroDivisors _) hab

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkRange.GermInjectivity
