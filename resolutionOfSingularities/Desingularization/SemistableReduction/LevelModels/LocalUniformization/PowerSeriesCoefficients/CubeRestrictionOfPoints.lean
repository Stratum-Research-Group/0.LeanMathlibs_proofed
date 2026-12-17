import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComapPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeRestrictionOfPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma idealNorm_congr {W : ModelSpace vk K} {J J' : IdealSheaf vk K} (w : GlobalPrincipalization.SeminormPoint vk K) (h : ∀ R ∈ W, J R = J' R) :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor <;> rintro ⟨R, hR, hc, f, hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

lemma idealNorm_pullbackIdeal_eq (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hP : ValuationPointProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} {X' : ModelSpace vk K'}
    (hX : IsSeparatedVariety X) (hX' : IsSeparatedVariety X') {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J) (u : GlobalPrincipalization.SeminormPoint vk K')
    {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR : R ∈ X) (hR' : R' ∈ X') (huc : u.HasCenter R')
    (hdom : Dominates R' (R.map (i.restrictScalars vk.integer))) (hpull : pullbackIdeal i X J R' = span R' (i '' J R)) :
    idealNorm X' (pullbackIdeal i X J) u = idealNorm X J (comapPoint i u) := by
  have hopen : IsOpenSubspace X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hJR, -, T, hTfin, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt hopen hJ hR
  have hTR : T ⊆ R := fun t ht => hJR (by rw [hJT]; exact Submodule.subset_span ht)
  have hwc := comapPoint_hasCenter i u huc hdom
  have hpJ : pullbackIdeal i X J R' = span R' (i '' T) := by rw [hpull, hJT, span_image_span i hdom.1]
  have hT'R : i '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩; exact hdom.1 (Subalgebra.mem_map.2 ⟨t, hTR ht, rfl⟩)
  obtain ⟨⟨g, hg, hA⟩, hAle⟩ := hP.norm hX hR hwc hTfin ⟨f, hfT⟩ hTR hJT
  obtain ⟨⟨_, ⟨t, ht, rfl⟩, hB⟩, hBle⟩ :=
    hP.norm hX' hR' huc (hTfin.image i) ⟨i f, f, hfT, rfl⟩ hT'R hpJ
  apply le_antisymm
  · rw [hB]; exact hAle t (by rw [hJT]; exact Submodule.subset_span ht)
  · rw [hA]; exact hBle (i g) (by rw [hpJ]; exact Submodule.subset_span ⟨g, hg, rfl⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeRestrictionOfPoints

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeRestrictionOfPoints
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubeRestrictionOfPoints (hCubePointLiesOverUnique : CubePointLiesOverUniquePoint vk) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hP : ValuationPointProperties vk) (hN : NormalizedBlowupProperties vk) :
    CubeRestrictionOfPoints vk := by
  intro A B i ι _ v N hc u hu
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hcen := hCubePointLiesOverUnique i ι v N A.F.X A.F.π hqv A.F.var A.F.idl A.pp
  obtain ⟨huR, hu1, R', hR', huc⟩ := hu
  have huR' : u.R ∈ cubeModelSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact huR
  have hR'' : R' ∈ cubeModelSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  have h1 : (1 : B.K) ∈ pullbackIdeal i A.F.X A.F.π u.R := by rw [← hc.π_eq u.R huR]; exact hu1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -, hlast⟩ := hcen u.R huR'
  obtain ⟨h1R₀, hspec⟩ := hlast h1
  obtain ⟨hwX, hle⟩ := (hV.gen A.F.var hR₀).1 hspec
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, -, -⟩ := hcen R' hR''
  have hnorm : ∀ J, IsCoherentIdealSheaf A.variety J → B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J (comapPoint i u) := fun J hJ =>
    idealNorm_pullbackIdeal_eq hV hI hP i A.F.var B.F.var hJ u hR hR' huc hdom (hpull J)
  refine ⟨comapPoint i u, ⟨hwX, ?_, R, hR, comapPoint_hasCenter i u huc hdom⟩, ⟨rfl, fun _ => rfl⟩, ?_, hnorm, ?_⟩
  · show (1 : A.K) ∈ A.F.π (u.R.comap (i.restrictScalars vk.integer))
    rw [hI.gen A.F.var A.F.idl hR₀ hwX hle]; exact Submodule.subset_span h1R₀
  · show idealNorm B.F.X B.F.π u = idealNorm A.F.X A.F.π (comapPoint i u)
    rw [idealNorm_congr u hc.π_eq]; exact hnorm A.F.π A.F.idl
  · intro s hs y y' hy hy'
    obtain ⟨hyn, hyc⟩ := hy
    obtain ⟨hy'n, hy'c⟩ := hy'
    have hy'n' : y' ∈ normalizedBlowup (cubeModelSpace i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by rw [← hc.X_eq]; exact hy'n
    obtain ⟨y₀, hy₀, hd, -⟩ := hCubeBlowupLiesOverBlowup i ι v N A.F hqv A.pp s hs y' hy'n'
    have hvar := (hN.var A.F.var hs.1).1
    have := hP.cen_uniq hvar hyn hy₀ hyc (comapPoint_hasCenter i u hy'c hd)
    subst this; exact hd
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
