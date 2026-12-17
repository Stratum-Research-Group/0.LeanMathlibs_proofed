import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubePullbackIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubePullbackMonomials
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem monomialsMapUnderCube_of_varietyProperties (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hF : CubeTowers.CubeFamilyProperties vk) : MonomialsMapUnderCube vk := by
  intro A B i ι _ v N hc y' hy' hR'
  obtain ⟨R'₀, hR'₀, hy'R⟩ := hR'
  have hva : ∀ a, ∀ R' ∈ B.variety, v a ∈ monomials B.F.π R' :=
    fun a => ((hF.cube_properties A B i ι v N hc).2.2.2.2.2.1 a).2
  refine ⟨fun a => ?_, fun y hy hR hdom => ?_⟩
  · have h0 := hva a R'₀ hR'₀
    refine ⟨hy'R.1 h0.1, h0.2.1, ?_⟩
    apply span_subset_radical_singleton y' y' le_rfl (hy'R.1 h0.1)
    rintro f ⟨R', hR', hd, hf⟩
    exact radical_singleton_subset_of_le hd.1 ((hva a R' hR').2.2 hf)
  · obtain ⟨R₀, hR₀, hyR⟩ := hR
    have hkey := pullback_pullbackIdeal_eq_span_image_of_isCube vk hV hI hc A.F.π hR₀ hy hyR hy' hR'₀ hy'R hdom
    have hBπ : B.boundaryIdeal y' = span y' (i '' A.boundaryIdeal y) := by
      rw [← hkey]
      exact pullback_congr (fun R hR => hc.π_eq R hR) y'
    refine ⟨fun m hm => ⟨hdom.1 ⟨m, hm.1, rfl⟩, (map_ne_zero i).2 hm.2.1, ?_⟩, fun p hp => ?_⟩
    · rw [hBπ]
      apply span_subset_radical_singleton y' y' le_rfl (hdom.1 ⟨m, hm.1, rfl⟩)
      rintro _ ⟨g, hg, rfl⟩
      exact apply_mem_radical_singleton_of_map_le i y y' hdom.1 (hm.2.2 hg)
    · rw [hBπ, hp, span_image_span_of_map_le i hdom.1, Set.image_singleton]

theorem integralClosureMul_of_integralClosureOfIdealProperties (hIcl : IntegralClosureOfIdealProperties vk) : IntegralClosureMul vk :=
  fun R I J T U hR hIT hJU => CubePullbackMonomials.integralClosureIdeal_mul_eq_of_integralClosureIdeal_eq vk hIcl R I J T U hR hIT hJU

theorem isPrincipalAtPullbackCube_of_idealSheafProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) : IsPrincipalAtPullbackCube vk := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU hsq J _ z y' hz hzR hy'pt hy'R hdomz hpr
  obtain ⟨R, hR, hzR⟩ := hzR
  obtain ⟨R', hR', hy'R'⟩ := hy'R
  obtain ⟨g, hg⟩ := hpr
  have hy' : IsLocalSubalgebra y' := (hB.pt hy'pt).1
  have hy : IsLocalSubalgebra (z.comap (iU.restrictScalars vk.integer)) := isLocalSubalgebra_comap iU z hz
  have hmem : R ∈ cubeModelSpace iU A₀.F.X A₀.F.π u N := hsq.cU.X_eq ▸ hR
  obtain ⟨R₀, hR₀, hd, -⟩ := hmem
  have hyR₀ : Dominates (z.comap (iU.restrictScalars vk.integer)) R₀ :=
    dominates_comap_of_dominates_map iU R₀ z (dominates_trans hzR hd)
  have hzy : Dominates z ((z.comap (iU.restrictScalars vk.integer)).map
      (iU.restrictScalars vk.integer)) := dominates_map_comap iU z
  have k1 := pullback_pullbackIdeal_eq_span_image_of_isCube vk hV hI hsq.cU J hR₀ hy hyR₀ hz hR hzR hzy
  have hcomp : jc.comp ic = jU.comp iU := AlgHom.ext fun f => (hsq.comm f).symm
  have hdom' : Dominates y' ((z.comap (iU.restrictScalars vk.integer)).map
      ((jc.comp ic).restrictScalars vk.integer)) := by
    have hcomp' : (jc.comp ic).restrictScalars vk.integer =
        (jU.restrictScalars vk.integer).comp (iU.restrictScalars vk.integer) := by
      rw [hcomp]; rfl
    rw [hcomp', ← Subalgebra.map_map]
    exact dominates_trans hdomz (dominates_map jU hzy)
  have k2 := pullback_pullbackIdeal_eq_span_image_of_isCube vk hV hI hsq.B0 J hR₀ hy hyR₀ hy' hR' hy'R' hdom'
  refine ⟨jU g, ?_⟩
  rw [k2, hcomp, AlgHom.coe_comp, Set.image_comp, ← span_image_span_of_map_le jU hdomz.1, ← k1, hg,
    span_image_span_of_map_le jU hdomz.1, Set.image_singleton]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
