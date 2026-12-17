import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PullToExtensionIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u

section
variable {k L L' : Type u} [CommRing k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
  [IsScalarTower k L L']

theorem dominates_comapBase {R' R₁ : Subalgebra k L'} (hd : Dominates R' R₁) :
    Dominates (comapBase (K := L) R') (comapBase R₁) := by
  refine ⟨fun x hx => hd.1 hx, fun x hx => ⟨hd.1 hx.1, fun hu => ?_⟩⟩
  have h1 : algebraMap L L' x ∈ nonUnitsIn R₁ := ⟨hx.1, fun h => hx.2 (isUnitIn_comapBase h)⟩
  exact (hd.2 h1).2 (ToricExtensionTube.isUnitIn_comapBase_iff.1 hu)

theorem dominates_trans {A B C : Subalgebra k L} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
