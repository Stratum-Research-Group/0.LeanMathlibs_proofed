import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.RestrictPoint
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma eq_of_ideal_eqOn {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K} (w : Desingularization.LogRegularModels.SeminormPoint k K) (h : ∀ R ∈ W, J R = J' R) :
    Desingularization.LogRegularModels.idealNorm W J w = Desingularization.LogRegularModels.idealNorm W J' w := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor <;> rintro ⟨R, hR, hc, f, hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

lemma eq_restrictPoint_of_pullAlong_eq (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hP : SeminormPointProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} {X' : Desingularization.LogRegularModels.Model k K'}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hX' : Desingularization.LogRegularModels.IsNormalVariety X') {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) (u : Desingularization.LogRegularModels.SeminormPoint k K')
    {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R ∈ X) (hR' : R' ∈ X') (huc : u.HasCenter R')
    (hdom : Desingularization.LogRegularModels.Dominates R' (R.map i)) (hpull : pullAlong i X J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R)) :
    Desingularization.LogRegularModels.idealNorm X' (pullAlong i X J) u = Desingularization.LogRegularModels.idealNorm X J (restrictPoint i u) := by
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hJR, -, T, hTfin, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt hopen hJ hR
  have hTR : T ⊆ R := fun t ht => hJR (by rw [hJT]; exact Submodule.subset_span ht)
  have hwc := hasCenter_restrictPoint_of_dominates_map i u huc hdom
  have hpJ : pullAlong i X J R' = Desingularization.LogRegularModels.spanIn R' (i '' T) := by rw [hpull, hJT, spanIn_image_spanIn i hdom.1]
  have hT'R : i '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩; exact hdom.1 (Subalgebra.mem_map.2 ⟨t, hTR ht, rfl⟩)
  obtain ⟨⟨g, hg, hA⟩, hAle⟩ := hP.norm hX hR hwc hTfin ⟨f, hfT⟩ hTR hJT
  obtain ⟨⟨_, ⟨t, ht, rfl⟩, hB⟩, hBle⟩ :=
    hP.norm hX' hR' huc (hTfin.image i) ⟨i f, f, hfT, rfl⟩ hT'R hpJ
  apply le_antisymm
  · rw [hB]; exact hAle t (by rw [hJT]; exact Submodule.subset_span ht)
  · rw [hA]; exact hBle (i g) (by rw [hpJ]; exact Submodule.subset_span ⟨g, hg, rfl⟩)
end
end Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubeRestrictionOfPoints (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint k) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hP : SeminormPointProperties k) (hN : NormalizedBlowupChartDescription k) :
    CubeRestrictionOfPoints k := by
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
