import Foliation.AllRanks.Local.Slicing.DescentModuleStatements
import Foliation.AllRanks.Local.Slicing.LocalizedCompletionFlat
import Foliation.AllRanks.Local.Slicing.DerivationModuleFreeDescent

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem sliceTangentFree (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceTangentFree k Ω := by
  intro n ρ E _ _ D P hP _ EH _ _ jH hj cmp hc Vh hVh uth hu epsh _ hMB sb _ ext hext hspan
  haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  haveI := isRegularLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI iOB : Algebra (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  haveI : IsScalarTower k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    IsScalarTower.of_algebraMap_eq fun c =>
      (sharpSliceLocalMap_algebraMap P jH hP hc hVh hu epsh hj c).symm
  haveI : IsLocalHom (algebraMap (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh)) :=
    sharpSliceLocalMap_isLocalHom P jH hP hc hVh hu epsh hj
  haveI : Module.Flat (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    flat_sharpSliceLocalMap P jH hP hc hVh hu epsh hj
  haveI : Module.FaithfullyFlat (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨hfree, hfin, -⟩ := hMB
  rw [← hspan] at hfree hfin
  exact free_and_finite_of_extendedDerivations _ ext hext

end Foliation.AllRanks.Local.Slicing
