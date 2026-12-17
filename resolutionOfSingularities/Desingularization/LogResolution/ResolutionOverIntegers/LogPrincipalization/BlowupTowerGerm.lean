import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.CubePatching.UniformizationGerms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra k (WittVector p O)]
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

noncomputable instance instTopologicalSpaceTowerNormSphere (i : ℕ) : TopologicalSpace (TowerNormSphere T i) := TowerNormSphere.topology T i

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem restrictsTo_restrictToSubfield (w' : LocalSeminorm k K') : w'.RestrictsTo (restrictToSubfield (K := K) w') := ⟨rfl, fun _ => rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals
