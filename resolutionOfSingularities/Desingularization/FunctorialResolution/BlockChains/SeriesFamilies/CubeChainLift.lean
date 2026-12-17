import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.ExtensionAbsorption
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.SeriesFamilies.CubeChainLift
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
import Desingularization.SemistableReduction.SeriesFamilies.CubeExtensionPoints
import Desingularization.SemistableReduction.SeriesFamilies.CubeLiftDefs
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersiveChains
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeExtensionPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.FunctorialResolution.BlockChains
universe u
variable (k : Type u) [Field k] [_root_.Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeChainLifts_of_cubeFamilyLifts (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeFamilyLifts k) (hIC : _root_.Desingularization.SemistableReduction.BallFamilies.CubeCommutingLifts k) (hTC : _root_.Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted k) (hU : _root_.Desingularization.SemistableReduction.BallFamilies.CubeLogSubmersiveLifts k)
    (hCen : _root_.Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint k) (hGood : _root_.Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood k) (hTor : _root_.Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hKeep : _root_.Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hBase : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hVar : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hIdls : _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hIcl : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeChainLifts k := by
  intro A K' _ _ i ι _ v N j' F' σ hv hX hπ hwt
  obtain ⟨tor', htor'⟩ := hTor.ex F'.G
  obtain ⟨M', hM'⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_forall₂_of_forall_exists A.c.M (hLF A i ι v N F' hv hX hπ)
  have hpt : ∀ R' ∈ F'.X, ∃ R ∈ A.F.X, ∃ g, A.F.π R = _root_.Desingularization.LogRegularModels.spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧
      _root_.Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ R' ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.SemistableReduction.BallFamilies.cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R'.comap i) ∧
      _root_.Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧ _root_.Desingularization.SemistableReduction.BallPresentations.pullAlong i A.F.X A.F.π R' = _root_.Desingularization.LogRegularModels.spanIn R' {i g} := fun R' hR' =>
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeChainLifts.exists_dominated_point_of_mem_cubeExtensionSpace hCen hIdls hVar A i ι v N hv (hX ▸ hR')
  have hlift : ∀ m' ∈ M', ∃ m ∈ A.c.M, ∀ R' ∈ F'.X, ∀ R ∈ A.F.X, _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R'.comap i) →
      _root_.Desingularization.LogRegularModels.Dominates (R'.comap i) R → ∀ q' ∈ m'.presentationsAt R', ∃ q ∈ m.presentationsAt R, _root_.Desingularization.SemistableReduction.Cubes.InducesFixing i v q q' := by
    intro m' hm'
    obtain ⟨m, hm, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_mem_of_forall₂_of_mem_right hM' hm'
    refine ⟨m, hm, fun R' hR' R hR hloc hdom q' hq' => ?_⟩
    obtain ⟨q, hq, hI⟩ := (h.1 R' hR').1 q' hq'
    rw [hChF.at_dom m A.F.var hR hloc hdom] at hq
    exact ⟨q, hq, hI⟩
  refine ⟨{ tor := tor', isTor := htor', M := M', πst := ?_, rad := ?_, commT := ?_, blk := A.c.blk,
             blk_le := hM'.length_eq ▸ A.c.blk_le, comm := ?_, commB := ?_, abs := ?_, unit := ?_ },
    hM'.imp (fun _ _ h => h.1)⟩
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_mem_of_forall₂_of_mem_right hM' hm'
    exact h.2.1
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_mem_of_forall₂_of_mem_right hM' hm'
    exact h.2.2
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, -, -, -, hdom, -, hvR, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    exact hTC i ι v N A.F.G F'.G σ R R' A.c.tor q tor' q' hv hwt A.c.isTor htor' hdom.1 hvR
      (A.c.commT m hm R hR q hq) hI
  · refine _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.pairwise_of_forall₂ (List.forall₂_drop A.c.blk hM') A.c.comm (fun m₁ m₂ m₁' m₂' h₁ h₂ hS => ?_)
    intro R' hR' p' hp' q' hq'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (hS R hR p hp q hq) hIp hIq
  · intro m₁' hm₁' m₂' hm₂' R' hR' p' hp' q' hq'
    obtain ⟨m₁, hm₁, h₁⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_mem_of_forall₂_of_mem_right (List.forall₂_take A.c.blk hM') hm₁'
    obtain ⟨m₂, hm₂, h₂⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_mem_of_forall₂_of_mem_right (List.forall₂_drop A.c.blk hM') hm₂'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (A.c.commB m₁ hm₁ m₂ hm₂ R hR p hp q hq) hIp hIq
  · intro hb R' hR' l' hl'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨l, hl, hind⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.forall₂_compose_exists (S := fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily A.F.X) p => p ∈ m.presentationsAt R) (T := _root_.Desingularization.SemistableReduction.Cubes.InducesFixing i v)
      (fun m m' p' h hp' => by
        obtain ⟨p, hp, hI⟩ := (h.1 R' hR').1 p' hp'
        rw [hChF.at_dom m A.F.var hR hloc hdom2] at hp
        exact ⟨p, hp, hI⟩) (List.forall₂_take A.c.blk hM') hl'
    exact _root_.Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.absorption_of_extension i ι v N A.F.G F'.G σ A.c.tor tor' hv hwt A.c.isTor htor' l l' hind
      (A.c.abs hb R hR l hl)
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : _root_.Desingularization.LogRegularModels.IsUnitIn R q.T := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.isUnit_of_dominates i hqT hdom (by rw [← _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.radius_eq_of_inducesFixing i v hI]; exact hUq)
    have hLS0 : _root_.Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive A.F.π R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList [A.c.tor, q]) :=
      (_root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.isLogSubmersive_congr (hIdls.pull_self A.F.var A.F.idl hR)).1 (A.c.unit m hm R hR q hq hUq0)
    have hPtR : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hπ' : _root_.Desingularization.LogRegularModels.pullback F'.X F'.π R' = F'.π R' := hIdls.pull_self F'.var F'.idl hR'
    have hπg : _root_.Desingularization.LogRegularModels.pullback F'.X F'.π R' = _root_.Desingularization.LogRegularModels.spanIn R' {i g} := by rw [hπ', hπ, hpull]
    have hGood' : _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π) R' :=
      hGood i ι v N R A.F.π g (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π) hv hPtR hg hg0 hgR (_root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.good_of_isLogSubmersive hLS0) R' hspec hdom hπg
    have hPt' : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hKT : _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs tor'.τ R' := hTor.keeps_sp htor' F'.inv R' hR'
    have hKq : _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ R' := by
      obtain ⟨l, rfl, hl'⟩ := (hChF.at_iff m' F'.var hR').1 hq'
      obtain ⟨-, -, halg, -⟩ := m'.chart l
      exact hKeep.kloc (m'.p l).τ (m'.p l).id0 (hKeep.kalg halg).1 (hBase.spec_iff.1 hl').2
    have hsub : F'.π R' ⊆ R' := (hIdls.at_pt (_root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.isOpenIn_self hVar F'.var) F'.idl hR').1
    have hKπ : _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs tor'.τ (F'.π R') := (hTor.invIdl_iff htor' F'.inv F'.idl).1 F'.πinv R' hR'
    obtain ⟨m₀, -, hm₀⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.CubeChainLifts.exists_mem_of_forall₂_of_mem_right hM' hm'
    have hst := hm₀.2.1 R' hR' q' hq'
    have hRad : ∀ f ∈ _root_.Desingularization.LogRegularModels.pullback F'.X F'.π R', _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (_root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π R')) (tor'.τ f) ∧
        _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (_root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π R')) (q'.τ f) := by
      intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hπ'] at hf ⊢
        have h1 := hKπ f hf d
        exact ⟨hsub h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
      · have hsub' : _root_.Desingularization.LogRegularModels.pullback F'.X F'.π R' ⊆ R' := hπ' ▸ hsub
        exact hIcl.sub (hBase.pt hPt').2.1 hsub' (hst f hf d)
    exact hU i ι v N A.F.G F'.G σ R R' A.F.π (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π) g A.c.tor q tor' q' hv hwt A.c.isTor
      htor' hI hPtR hg hg0 hgR hspec hdom hπg hGood' hKT hKq hRad hLS0
end Desingularization.FunctorialResolution.BlockChains
