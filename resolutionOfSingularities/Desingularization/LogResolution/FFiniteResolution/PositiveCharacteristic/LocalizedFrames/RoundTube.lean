import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.SeeEquivalence
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PullbackIdeals
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace PullbackIdeals

theorem isStableIdeal_of_isPrincipalAt (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}
    (hpp : BoundaryIdealPrincipal F) (c : PresentationChain F F.X) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) (hp : ∀ z ∈ F.X, IsPrincipalAt J z) :
    c.IsStableIdeal F.X J := by
  obtain ⟨s₀, hs₀, eX⟩ := L.localResolutionHypotheses.sm K j F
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
  have := L.localResolutionHypotheses.mst K j F F.X c F.X J hpp (L.localResolutionHypotheses.sm K j F) (isOpenIn_of_subset F.inv subset_rfl) hmono m hm R hR p hpR f hf
  exact fun d => subset_integralClosure R (J R) (this d)

end PullbackIdeals

theorem roundTubeProperties_of_familyProperties (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) : RoundTubeProperties k := by
  intro A B i T N s V H a b c M e Cf c₀ c₁ hR
  obtain ⟨hrad, hX, hpp, hset, -⟩ := hR
  have hc := hset.cube
  obtain ⟨hs, -, ha, hb, hcc⟩ := hrad.st
  have hQ := (isStable_roundIdeal Fm C hc hs ha hb hcc M).1
  have lf := Fm.localizationProperties B _ Cf c₀ hset.loc
  have hone : IsCoherentIdeal Cf.X (fun R => (R : Set B.K)) := (L.idls.ops Cf.idl Cf.idl).2.2.2.2
  refine ⟨hset.loc.G_eq, lf.2.2.1, fun u => ?_, fun J' hJ' hp => ?_, fun J' hJ' u hu => ((lf.2.2.2.2.2.1 J' hJ').2.2 u hu).1,
    fun g hg hp z hz => ?_, fun u hu z => ?_⟩
  · constructor
    · intro hu
      have hu' := lf.2.1 hu
      rw [lf.1] at hu
      obtain ⟨-, -, z, hz, cz⟩ := hu
      have hz' : z ∈ roundSpace A B i T s V a b c M := hX ▸ hz
      exact (mem_roundSpace_iff_exists_isOverWall L Fm C hc hrad hu' ⟨hz'.1, cz⟩).1 hz'
    · rintro ⟨w, hw, hW⟩
      obtain ⟨z, hz, -⟩ := C.cn.ex hQ hW.1
      have := (mem_roundSpace_iff_exists_isOverWall L Fm C hc hrad hW.1 hz).2 ⟨w, hw, hW⟩
      rw [lf.1]
      exact ⟨hW.1.1, hW.1.2.1, z, hX ▸ this, hz.2⟩
  · exact PullbackIdeals.isStableIdeal_of_isPrincipalAt L C hpp c₁ (lf.2.2.2.2.2.1 J' hJ'.1).1 hp
  · have hz' : z ∈ roundSpace A B i T s V a b c M := hX ▸ hz
    obtain ⟨y, hyV, hdy⟩ := hz'.2.1
    obtain ⟨yl, R₀, h₀, d₀⟩ := exists_dominates_of_mem_normalizedBlowup L (hrad.op.1 hyV)
    obtain ⟨zl, R₁, h₁, d₁⟩ := exists_dominates_of_mem_normalizedBlowup L hz'.1
    obtain ⟨h, eh⟩ := isPrincipalAt_pullbackIdeal L yl h₀ d₀ (hp y hyV) zl hdy
    exact ⟨h, by erw [pullback_pullbackIdeal L hc h₁ zl d₁]; exact eh⟩
  · obtain ⟨-, -, z₀, hz₀, cz₀⟩ := hu
    have hz₀' : z₀ ∈ roundSpace A B i T s V a b c M := hX ▸ hz₀
    have nv := (L.normalizedBlowup.var B.F.var hQ.1).1
    have hone' : ∀ R ∈ Cf.X, R ∈ normalizedBlowup Cf.X (fun R => (R : Set B.K)) := fun R hR =>
      (L.normalizedBlowup.of_princ Cf.var hone hR).2 ⟨1, (spanIn_one R).symm⟩
    have nv1 := (L.normalizedBlowup.var Cf.var hone).1
    refine ⟨⟨fun h => ⟨(hX ▸ h.1 : z ∈ roundSpace A B i T s V a b c M).1, h.2⟩, fun h => ?_⟩,
      ⟨fun h => ⟨hone' z h.1, h.2⟩, fun h => ?_⟩⟩
    · obtain rfl := L.valuation_point.cen_uniq nv h.1 hz₀'.1 h.2 cz₀
      exact ⟨hz₀, cz₀⟩
    · obtain rfl := L.valuation_point.cen_uniq nv1 h.1 (hone' z₀ hz₀) h.2 cz₀
      exact ⟨hz₀, cz₀⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
