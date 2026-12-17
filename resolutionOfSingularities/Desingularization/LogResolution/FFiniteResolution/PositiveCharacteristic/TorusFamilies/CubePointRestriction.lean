import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CenterComap
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma idealNorm_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (w : GlobalPresentations.SeminormPoint k K) (h : ∀ R ∈ W, J R = J' R) :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor <;> rintro ⟨R, hR, hc, f, hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

lemma idealNorm_pullbackIdeal_eq_idealNorm_comap (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'}
    (hX : IsNormalSeparatedVariety X) (hX' : IsNormalSeparatedVariety X') {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (u : GlobalPresentations.SeminormPoint k K')
    {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R ∈ X) (hR' : R' ∈ X') (huc : u.HasCenterOn R')
    (hdom : Dominates R' (R.map i)) (hpull : pullbackIdeal i X J R' = spanIn R' (i '' J R)) :
    idealNorm X' (pullbackIdeal i X J) u = idealNorm X J (comap i u) := by
  have hopen : IsOpenIn X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hJR, -, T, hTfin, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt hopen hJ hR
  have hTR : T ⊆ R := fun t ht => hJR (by rw [hJT]; exact Submodule.subset_span ht)
  have hwc := comap_hasCenter i u huc hdom
  have hpJ : pullbackIdeal i X J R' = spanIn R' (i '' T) := by
    rw [hpull, hJT, spanIn_image_spanIn i hdom.1]
  have hT'R : i '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩
    exact hdom.1 (Subalgebra.mem_map.2 ⟨t, hTR ht, rfl⟩)
  obtain ⟨⟨g, hg, hA⟩, hAle⟩ := hP.norm hX hR hwc hTfin ⟨f, hfT⟩ hTR hJT
  obtain ⟨⟨_, ⟨t, ht, rfl⟩, hB⟩, hBle⟩ :=
    hP.norm hX' hR' huc (hTfin.image i) ⟨i f, f, hfT, rfl⟩ hT'R hpJ
  apply le_antisymm
  · rw [hB]
    exact hAle t (by rw [hJT]; exact Submodule.subset_span ht)
  · rw [hA]
    exact hBle (i g) (by rw [hpJ]; exact Submodule.subset_span ⟨g, hg, rfl⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePointRestriction_of_valuativePointProperties (hUniqueCubeCenter : ExistsUniqueCenterOfMemMonomialCube k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) :
    CubePointRestriction k := by
  intro A B i ι _ v N hc u hu
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hcen := hUniqueCubeCenter i ι v N A.F.X A.F.π hqv A.F.var A.F.idl A.pp
  obtain ⟨huR, hu1, R', hR', huc⟩ := hu
  have huR' : u.R ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact huR
  have hR'' : R' ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  have h1 : (1 : B.K) ∈ pullbackIdeal i A.F.X A.F.π u.R := by rw [← hc.π_eq u.R huR]; exact hu1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -, hlast⟩ := hcen u.R huR'
  obtain ⟨h1R₀, hspec⟩ := hlast h1
  obtain ⟨hwX, hle⟩ := (hV.gen A.F.var hR₀).1 hspec
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, -, -⟩ := hcen R' hR''
  have hnorm : ∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J (comap i u) := fun J hJ =>
    idealNorm_pullbackIdeal_eq_idealNorm_comap hV hI hP i A.F.var B.F.var hJ u hR hR' huc hdom (hpull J)
  refine ⟨comap i u, ⟨hwX, ?_, R, hR, comap_hasCenter i u huc hdom⟩, ⟨rfl, fun _ => rfl⟩, ?_, hnorm, ?_⟩
  · show (1 : A.K) ∈ A.F.π (u.R.comap i)
    rw [hI.gen A.F.var A.F.idl hR₀ hwX hle]
    exact Submodule.subset_span h1R₀
  · show idealNorm B.F.X B.F.π u = idealNorm A.F.X A.F.π (comap i u)
    rw [idealNorm_congr u hc.π_eq]
    exact hnorm A.F.π A.F.idl
  · intro s hs y y' hy hy'
    obtain ⟨hyn, hyc⟩ := hy
    obtain ⟨hy'n, hy'c⟩ := hy'
    have hy'n' : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
      rw [← hc.X_eq]; exact hy'n
    obtain ⟨y₀, hy₀, hd, -⟩ := hCubeBlowupLiesOver i ι v N A.F hqv A.pp s hs y' hy'n'
    have hvar := (hN.var A.F.var hs.1).1
    have := hP.cen_uniq hvar hyn hy₀ hyc (comap_hasCenter i u hy'c hd)
    subst this
    exact hd
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
