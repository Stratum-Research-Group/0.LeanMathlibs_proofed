import Foliation.AllRanks.Local.Slicing.LocalizedCompletionFlat
import Foliation.AllRanks.Local.Slicing.RegularFibre

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem goodAtSharpSlicePrime_of_sliceLogDerivationsExtend (hM : SliceLogDerivationsExtend k Ω) : GoodAtSharpSlicePrime k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hc Vh hVh uth hu epsh heps hMB
  haveI hOl := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  haveI := isRegularLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI iOB : Algebra (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  haveI : IsScalarTower k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    IsScalarTower.of_algebraMap_eq fun c => (sharpSliceLocalMap_algebraMap P jH hP hc hVh hu epsh hj c).symm
  haveI : IsLocalHom (algebraMap (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh)) :=
    sharpSliceLocalMap_isLocalHom P jH hP hc hVh hu epsh hj
  haveI : Module.Flat (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    flat_sharpSliceLocalMap P jH hP hc hVh hu epsh hj
  have hFib := isRegularLocalRing_fibre_sharpSliceLocalMap P jH hP hc hVh hu epsh hj
  obtain ⟨sb, hsb, ext, hext, hH, hspanEq, hfree, hfin, hinv⟩ :=
    hM n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps hMB
  have hSG := (GoodLocus.isStronglyGood_extendedDerivations_iff_of_flat_regularFibre k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) hFib
    (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) hfree hfin hinv ext hext hH).1
  rw [hspanEq] at hSG
  exact ⟨sb, hsb, hOl, hfree, hfin, hSG hMB.2.2⟩

end Foliation.AllRanks.Local.Slicing
