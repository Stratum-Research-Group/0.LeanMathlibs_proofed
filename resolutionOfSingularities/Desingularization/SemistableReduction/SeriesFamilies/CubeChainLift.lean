import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeExtensionPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeChainLifts
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubeChainLifts_of_cubeFamilyLifts (hLF : CubeFamilyLifts k) (hIC : CubeCommutingLifts k) (hTC : CubeTorusCommutesLifted k) (hU : CubeLogSubmersiveLifts k)
    (hCen : CubePointLiesOverUniquePoint k) (hGood : CubeGoodOfGood k) (hTor : HasTorusPresentations k) (hChF : PresentationChainWordProperties k) (hKeep : CoeffPreservationProperties k) (hBase : SubalgebraSpectrumProperties k)
    (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) : CubeChainLifts k := by
  intro A K' _ _ i ι _ v N j' F' σ hv hX hπ hwt
  obtain ⟨tor', htor'⟩ := hTor.ex F'.G
  obtain ⟨M', hM'⟩ := exists_forall₂_of_forall_exists A.c.M (hLF A i ι v N F' hv hX hπ)
  have hpt : ∀ R' ∈ F'.X, ∃ R ∈ A.F.X, ∃ g, A.F.π R = Desingularization.LogRegularModels.spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧
      Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ BirationalAlgebra.IsLocalSubalgebra (R'.comap i) ∧
      Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧ pullAlong i A.F.X A.F.π R' = Desingularization.LogRegularModels.spanIn R' {i g} := fun R' hR' =>
    exists_dominated_point_of_mem_cubeExtensionSpace hCen hCoherentIdealProperties hVar A i ι v N hv (hX ▸ hR')
  have hlift : ∀ m' ∈ M', ∃ m ∈ A.c.M, ∀ R' ∈ F'.X, ∀ R ∈ A.F.X, BirationalAlgebra.IsLocalSubalgebra (R'.comap i) →
      Desingularization.LogRegularModels.Dominates (R'.comap i) R → ∀ q' ∈ m'.presentationsAt R', ∃ q ∈ m.presentationsAt R, InducesFixing i v q q' := by
    intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
    refine ⟨m, hm, fun R' hR' R hR hloc hdom q' hq' => ?_⟩
    obtain ⟨q, hq, hI⟩ := (h.1 R' hR').1 q' hq'
    rw [hChF.at_dom m A.F.var hR hloc hdom] at hq
    exact ⟨q, hq, hI⟩
  refine ⟨{ tor := tor', isTor := htor', M := M', πst := ?_, rad := ?_, commT := ?_,
             comm := ?_, unit := ?_ }, hM'.imp (fun _ _ h => h.1)⟩
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
    exact h.2.1
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
    exact h.2.2
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, -, -, -, hdom, -, hvR, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    exact hTC i ι v N A.F.G F'.G σ R R' A.c.tor q tor' q' hv hwt A.c.isTor htor' hdom.1 hvR
      (A.c.commT m hm R hR q hq) hI
  · refine pairwise_of_forall₂ hM' A.c.comm (fun m₁ m₂ m₁' m₂' h₁ h₂ hS => ?_)
    intro R' hR' p' hp' q' hq'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (hS R hR p hp q hq) hIp hIq
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : Desingularization.LogRegularModels.IsUnitIn R q.T := isUnit_of_dominates i hqT hdom (by rw [← radius_eq_of_inducesFixing i v hI]; exact hUq)
    have hLS0 : IsLogSubmersive A.F.π R (composeList [A.c.tor, q]) :=
      (isLogSubmersive_congr (hCoherentIdealProperties.pull_self A.F.var A.F.idl hR)).1 (A.c.unit m hm R hR q hq hUq0)
    have hPtR : IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hπ' : Desingularization.LogRegularModels.pullback F'.X F'.π R' = F'.π R' := hCoherentIdealProperties.pull_self F'.var F'.idl hR'
    have hπg : Desingularization.LogRegularModels.pullback F'.X F'.π R' = Desingularization.LogRegularModels.spanIn R' {i g} := by rw [hπ', hπ, hpull]
    have hGood' : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F'.X F'.π) R' :=
      hGood i ι v N R A.F.π g (Desingularization.LogRegularModels.pullback F'.X F'.π) hv hPtR hg hg0 hgR (good_of_isLogSubmersive hLS0) R' hspec hdom hπg
    have hPt' : IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hPreservesCoeffs : PreservesCoeffs tor'.τ R' := hTor.keeps_sp htor' F'.inv R' hR'
    have hKq : PreservesCoeffs q'.τ R' := by
      obtain ⟨l, rfl, hl'⟩ := (hChF.at_iff m' F'.var hR').1 hq'
      obtain ⟨-, -, halg, -⟩ := m'.chart l
      exact hKeep.kloc (m'.p l).τ (m'.p l).id0 (hKeep.kalg halg).1 (hBase.spec_iff.1 hl').2
    have hsub : F'.π R' ⊆ R' := (hCoherentIdealProperties.at_pt (isOpenIn_self hVar F'.var) F'.idl hR').1
    have hKπ : PreservesCoeffs tor'.τ (F'.π R') := (hTor.invIdl_iff htor' F'.inv F'.idl).1 F'.πinv R' hR'
    obtain ⟨m₀, -, hm₀⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
    have hst := hm₀.2.1 R' hR' q' hq'
    have hRad : ∀ f ∈ Desingularization.LogRegularModels.pullback F'.X F'.π R', HasCoeffsIn (Desingularization.LogRegularModels.radical R' (Desingularization.LogRegularModels.pullback F'.X F'.π R')) (tor'.τ f) ∧
        HasCoeffsIn (Desingularization.LogRegularModels.radical R' (Desingularization.LogRegularModels.pullback F'.X F'.π R')) (q'.τ f) := by
      intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hπ'] at hf ⊢
        have h1 := hKπ f hf d
        exact ⟨hsub h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
      · have hsub' : Desingularization.LogRegularModels.pullback F'.X F'.π R' ⊆ R' := hπ' ▸ hsub
        exact hIcl.sub (hBase.pt hPt').2.1 hsub' (hst f hf d)
    exact hU i ι v N A.F.G F'.G σ R R' A.F.π (Desingularization.LogRegularModels.pullback F'.X F'.π) g A.c.tor q tor' q' hv hwt A.c.isTor
      htor' hI hPtR hg hg0 hgR hspec hdom hπg hGood' hPreservesCoeffs hKq hRad hLS0
end Desingularization.SemistableReduction.BallFamilies
