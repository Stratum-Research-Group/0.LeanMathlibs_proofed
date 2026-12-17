import Desingularization.SemistableReduction.SeriesFamilies.CubePointRestriction
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end
end Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeRestrictionOfPoints (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint k) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hP : SeminormPointProperties k) (hN : NormalizedBlowupChartDescription k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k := by
  intro A B i ι _ v N hc u hu
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hcen := hCubePointOverUniquePoint i ι v N A.F.X A.F.π hqv A.F.var A.F.idl A.pp
  obtain ⟨huR, hu1, R', hR', huc⟩ := hu
  have huR' : u.R ∈ cubeExtensionSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact huR
  have hR'' : R' ∈ cubeExtensionSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  have h1 : (1 : B.K) ∈ pullAlong i A.F.X A.F.π u.R := by rw [← hc.π_eq u.R huR]; exact hu1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -, hlast⟩ := hcen u.R huR'
  obtain ⟨h1R₀, hspec⟩ := hlast h1
  obtain ⟨hwX, hle⟩ := (hV.gen A.F.var hR₀).1 hspec
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, -, -⟩ := hcen R' hR''
  have hnorm : ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → B.idealNorm (pullAlong i A.space J) u = A.idealNorm J (restrictPoint i u) := fun J hJ =>
    eq_restrictPoint_of_pullAlong_eq hV hI hP i A.F.var B.F.var hJ u hR hR' huc hdom (hpull J)
  refine ⟨restrictPoint i u, ⟨hwX, ?_, R, hR, hasCenter_restrictPoint_of_dominates_map i u huc hdom⟩, ⟨rfl, fun _ => rfl⟩, ?_, hnorm, ?_⟩
  · show (1 : A.K) ∈ A.F.π (u.R.comap i)
    rw [hI.gen A.F.var A.F.idl hR₀ hwX hle]; exact Submodule.subset_span h1R₀
  · show Desingularization.LogRegularModels.idealNorm B.F.X B.F.π u = Desingularization.LogRegularModels.idealNorm A.F.X A.F.π (restrictPoint i u)
    rw [eq_of_ideal_eqOn u hc.π_eq]; exact hnorm A.F.π A.F.idl
  · intro s hs y y' hy hy'
    obtain ⟨hyn, hyc⟩ := hy
    obtain ⟨hy'n, hy'c⟩ := hy'
    have hy'n' : y' ∈ Desingularization.LogRegularModels.normalizedBlowup (cubeExtensionSpace i A.F.X A.F.π v N) (pullAlong i A.F.X s) := by rw [← hc.X_eq]; exact hy'n
    obtain ⟨y₀, hy₀, hd, -⟩ := hCubeBlowupLiesOverBlowup i ι v N A.F hqv A.pp s hs y' hy'n'
    have hvar := (hN.var A.F.var hs.1).1
    have := hP.cen_uniq hvar hyn hy₀ hyc (hasCenter_restrictPoint_of_dominates_map i u hy'c hd)
    subst this; exact hd
end Desingularization.SemistableReduction.BallFamilies
