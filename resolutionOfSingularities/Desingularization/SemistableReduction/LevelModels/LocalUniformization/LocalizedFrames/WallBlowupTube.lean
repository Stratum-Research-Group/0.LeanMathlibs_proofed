import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.OneVariableCubePullbacks
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PullbackIdeal
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace PullbackIdeal

theorem isStableIdeal_of_isPrincipalAt (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}
    (hpp : BoundaryIdealIsPrincipal F) (c : PresentationChain F F.X) {J : IdealSheaf vk K} (hJ : F.IsAdmissibleIdeal F.X J) (hp : ∀ z ∈ F.X, IsPrincipalAt J z) :
    c.IsStableIdeal F.X J := by
  obtain ⟨s₀, hs₀, eX⟩ := L.standing_hypotheses.sm K j F
  refine ⟨hJ, fun m hm R hR p hpR f hf => ?_⟩
  have hmono : ∀ R ∈ F.X, IsMonomialIdeal (pullback F.X F.π) J R := by
    intro R hR
    have hps : pullback F.X J R = J R := L.idls.pull_self F.var hJ.1 hR
    obtain ⟨m, hmM, hmR, -⟩ := C.cn.pr_mono hs₀ hJ (eX ▸ hR) (by rw [IsPrincipalAt, hps]; exact hp R hR)
    rw [hps] at hmR
    unfold IsMonomialIdeal
    rw [hmR]
    refine congrArg (fun N : Submodule R K => (N : Set K)) (le_antisymm
      (span_mono (Set.singleton_subset_iff.2 ⟨subset_span rfl, hmM⟩)) (span_le.2 Set.inter_subset_left))
  have := L.standing_hypotheses.mst K j F F.X c F.X J hpp (L.standing_hypotheses.sm K j F) (isOpenSubspace_of_subset F.inv subset_rfl) hmono m hm R hR p hpR f hf
  exact fun d => subset_integralClosureIdeal R (J R) (this d)
end PullbackIdeal

theorem wallBlowupTubeDescription_of_logTaylorCalculus (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) : WallBlowupTubeDescription vk := by
  intro A B i T N s V H a b c M e Cf c₀ c₁ hR
  obtain ⟨hrad, hX, hpp, hset, -⟩ := hR
  have hc := hset.cube
  obtain ⟨hs, -, ha, hb, hcc⟩ := hrad.st
  have hQ := (isStableIdeal_wallBlowupIdeal Fm C hc hs ha hb hcc M).1
  have lf := Fm.localization_properties B _ Cf c₀ hset.loc
  have hone : IsCoherentIdealSheaf Cf.X (fun R => (R : Set B.K)) := (L.idls.ops Cf.idl Cf.idl).2.2.2.2
  refine ⟨hset.loc.G_eq, lf.2.2.1, fun u => ?_, fun J' hJ' hp => ?_, fun J' hJ' u hu => ((lf.2.2.2.2.2.1 J' hJ').2.2 u hu).1,
    fun g hg hp z hz => ?_, fun u hu z => ?_⟩
  · constructor
    · intro hu
      have hu' := lf.2.1 hu
      rw [lf.1] at hu
      obtain ⟨-, -, z, hz, cz⟩ := hu
      have hz' : z ∈ wallBlowup A B i T s V a b c M := hX ▸ hz
      exact (mem_wallBlowup_iff_liesOverOnWall L Fm C hc hrad hu' ⟨hz'.1, cz⟩).1 hz'
    · rintro ⟨w, hw, hW⟩
      obtain ⟨z, hz, -⟩ := C.cn.ex hQ hW.1
      have := (mem_wallBlowup_iff_liesOverOnWall L Fm C hc hrad hW.1 hz).2 ⟨w, hw, hW⟩
      rw [lf.1]
      exact ⟨hW.1.1, hW.1.2.1, z, hX ▸ this, hz.2⟩
  · exact PullbackIdeal.isStableIdeal_of_isPrincipalAt L C hpp c₁ (lf.2.2.2.2.2.1 J' hJ'.1).1 hp
  · have hz' : z ∈ wallBlowup A B i T s V a b c M := hX ▸ hz
    obtain ⟨y, hyV, hdy⟩ := hz'.2.1
    obtain ⟨yl, R₀, h₀, d₀⟩ := isLocalSubalgebra_and_exists_dominates_of_mem L (hrad.op.1 hyV)
    obtain ⟨zl, R₁, h₁, d₁⟩ := isLocalSubalgebra_and_exists_dominates_of_mem L hz'.1
    obtain ⟨h, eh⟩ := isPrincipalAt_pullbackIdeal_of_dominates L yl h₀ d₀ (hp y hyV) zl hdy
    exact ⟨h, by erw [pullback_pullbackIdeal L hc h₁ zl d₁]; exact eh⟩
  · obtain ⟨-, -, z₀, hz₀, cz₀⟩ := hu
    have hz₀' : z₀ ∈ wallBlowup A B i T s V a b c M := hX ▸ hz₀
    have nv := (L.normalizedBlowup_properties.var B.F.var hQ.1).1
    have hone' : ∀ R ∈ Cf.X, R ∈ normalizedBlowup Cf.X (fun R => (R : Set B.K)) := fun R hR =>
      (L.normalizedBlowup_properties.of_princ Cf.var hone hR).2 ⟨1, (span_one R).symm⟩
    have nv1 := (L.normalizedBlowup_properties.var Cf.var hone).1
    refine ⟨⟨fun h => ⟨(hX ▸ h.1 : z ∈ wallBlowup A B i T s V a b c M).1, h.2⟩, fun h => ?_⟩,
      ⟨fun h => ⟨hone' z h.1, h.2⟩, fun h => ?_⟩⟩
    · obtain rfl := L.valuation_point.cen_uniq nv h.1 hz₀'.1 h.2 cz₀
      exact ⟨hz₀, cz₀⟩
    · obtain rfl := L.valuation_point.cen_uniq nv1 h.1 (hone' z₀ hz₀) h.2 cz₀
      exact ⟨hz₀, cz₀⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
