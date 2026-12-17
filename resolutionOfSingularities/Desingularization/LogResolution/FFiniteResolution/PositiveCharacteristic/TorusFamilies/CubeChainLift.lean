import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCubePoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialCubeCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.Absorption
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeChainLifts_of_cubePointGoodOfGood (hLF : CubeFamilyLifts k) (hIC : InducedPresentationsCommute k) (hTC : CubeTorusCommutesInduced k) (hU : CubeLogSubmersiveOfLogSubmersive k)
    (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hGood : CubePointGoodOfGood k) (hTor : TorusPresentationProperties k) (hChF : ChainProperties k) (hKeep : PreservationProperties k) (hBase : SubalgebraSpecProperties k)
    (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hQM : MonomialOverCubePoints k) : CubeChainLifts k := by
  intro A K' _ _ i ι _ v N j' F' σ hv hX hπ hwt
  obtain ⟨tor', htor'⟩ := hTor.ex F'.G
  obtain ⟨M', hM'⟩ := exists_list_forall₂ A.c.M (hLF A i ι v N F' hv hX hπ)
  have hpt : ∀ R' ∈ F'.X, ∃ R ∈ A.F.X, ∃ g, A.F.π R = spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧
      Dominates R' (R.map i) ∧ R' ∈ spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) ∧
      Dominates (R'.comap i) R ∧ pullbackIdeal i A.F.X A.F.π R' = spanIn R' {i g} := fun R' hR' =>
    exists_center_of_mem_monomialCube hCen hIdealSheafProperties hVar A i ι v N hv (hX ▸ hR')
  have hlift : ∀ m' ∈ M', ∃ m ∈ A.c.M, ∀ R' ∈ F'.X, ∀ R ∈ A.F.X, BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) →
      Dominates (R'.comap i) R → ∀ q' ∈ m'.presentationsAt R', ∃ q ∈ m.presentationsAt R, InducesFixingVariables i v q q' := by
    intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_left_of_forall₂ hM' hm'
    refine ⟨m, hm, fun R' hR' R hR hloc hdom q' hq' => ?_⟩
    obtain ⟨q, hq, hI⟩ := (h.1 R' hR').1 q' hq'
    rw [hChF.at_dom m A.F.var hR hloc hdom] at hq
    exact ⟨q, hq, hI⟩
  refine ⟨{ tor := tor', isTor := htor', M := M', πst := ?_, rad := ?_, commT := ?_, blk := A.c.blk,
             blk_le := hM'.length_eq ▸ A.c.blk_le, comm := ?_, commB := ?_, abs := ?_, unit := ?_, rat := ?_ },
    hM'.imp (fun _ _ h => h.1)⟩
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_left_of_forall₂ hM' hm'
    exact h.2.1
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_left_of_forall₂ hM' hm'
    exact h.2.2
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, -, -, -, hdom, -, hvR, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    exact hTC i ι v N A.F.G F'.G σ R R' A.c.tor q tor' q' hv hwt A.c.isTor htor' hdom.1 hvR
      (A.c.commT m hm R hR q hq) hI
  · refine pairwise_of_forall₂ (List.forall₂_drop A.c.blk hM') A.c.comm (fun m₁ m₂ m₁' m₂' h₁ h₂ hS => ?_)
    intro R' hR' p' hp' q' hq'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (hS R hR p hp q hq) hIp hIq
  · intro m₁' hm₁' m₂' hm₂' R' hR' p' hp' q' hq'
    obtain ⟨m₁, hm₁, h₁⟩ := exists_mem_left_of_forall₂ (List.forall₂_take A.c.blk hM') hm₁'
    obtain ⟨m₂, hm₂, h₂⟩ := exists_mem_left_of_forall₂ (List.forall₂_drop A.c.blk hM') hm₂'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (A.c.commB m₁ hm₁ m₂ hm₂ R hR p hp q hq) hIp hIq
  · intro hb R' hR' l' hl'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨l, hl, hind⟩ := AbsorptionOfCubeVariables.exists_forall₂_of_forall₂_forall₂ (S := fun (m : PresentationFamily A.F.X) p => p ∈ m.presentationsAt R) (T := InducesFixingVariables i v)
      (fun m m' p' h hp' => by
        obtain ⟨p, hp, hI⟩ := (h.1 R' hR').1 p' hp'
        rw [hChF.at_dom m A.F.var hR hloc hdom2] at hp
        exact ⟨p, hp, hI⟩) (List.forall₂_take A.c.blk hM') hl'
    exact AbsorptionOfCubeVariables.absorption_of_isCubeVariables i ι v N A.F.G F'.G σ A.c.tor tor' hv hwt A.c.isTor htor' l l' hind (A.c.abs hb R hR l hl)
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : IsUnitIn R q.T := isUnitIn_of_dominates_map i hqT hdom (by rw [← radius_eq_of_inducesFixingVariables i v hI]; exact hUq)
    have hLS0 : IsLogSubmersive A.F.π R (wordExpansion [A.c.tor, q]) :=
      (isLogSubmersive_congr (hIdealSheafProperties.pull_self A.F.var A.F.idl hR)).1 (A.c.unit m hm R hR q hq hUq0)
    have hPtR : IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hπ' : pullback F'.X F'.π R' = F'.π R' := hIdealSheafProperties.pull_self F'.var F'.idl hR'
    have hπg : pullback F'.X F'.π R' = spanIn R' {i g} := by rw [hπ', hπ, hpull]
    have hGood' : IsLogRegular (pullback F'.X F'.π) R' :=
      hGood i ι v N R A.F.π g (pullback F'.X F'.π) hv hPtR hg hg0 hgR (isLogRegular_of_isLogSubmersive hLS0) R' hspec hdom hπg
    have hPt' : IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hTorusPreserves : Preserves tor'.τ R' := hTor.keeps_sp htor' F'.inv R' hR'
    have hKq : Preserves q'.τ R' := by
      obtain ⟨l, rfl, hl'⟩ := (hChF.at_iff m' F'.var hR').1 hq'
      obtain ⟨-, -, halg, -⟩ := m'.chart l
      exact hKeep.kloc (m'.p l).τ (m'.p l).id0 (hKeep.kalg halg).1 (hBase.spec_iff.1 hl').2
    have hsub : F'.π R' ⊆ R' := (hIdealSheafProperties.at_pt (isOpenIn_self hVar F'.var) F'.idl hR').1
    have hKπ : Preserves tor'.τ (F'.π R') := (hTor.invIdl_iff htor' F'.inv F'.idl).1 F'.πinv R' hR'
    obtain ⟨m₀, -, hm₀⟩ := exists_mem_left_of_forall₂ hM' hm'
    have hst := hm₀.2.1 R' hR' q' hq'
    have hRad : ∀ f ∈ pullback F'.X F'.π R', HasCoeffsIn (radicalIn R' (pullback F'.X F'.π R')) (tor'.τ f) ∧
        HasCoeffsIn (radicalIn R' (pullback F'.X F'.π R')) (q'.τ f) := by
      intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hπ'] at hf ⊢
        have h1 := hKπ f hf d
        exact ⟨hsub h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
      · have hsub' : pullback F'.X F'.π R' ⊆ R' := hπ' ▸ hsub
        exact hIcl.sub (hBase.pt hPt').2.1 hsub' (hst f hf d)
    exact hU i ι v N A.F.G F'.G σ R R' A.F.π (pullback F'.X F'.π) g A.c.tor q tor' q' hv hwt A.c.isTor
      htor' hI hPtR hg hg0 hgR hspec hdom hπg hGood' hTorusPreserves hKq hRad hLS0
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : IsUnitIn R q.T := isUnitIn_of_dominates_map i hqT hdom (by rw [← radius_eq_of_inducesFixingVariables i v hI]; exact hUq)
    have hself := hIdealSheafProperties.pull_self A.F.var A.F.idl hR
    have hLS0 : IsLogSubmersive A.F.π R (wordExpansion [A.c.tor, q]) := (isLogSubmersive_congr hself).1 (A.c.unit m hm R hR q hq hUq0)
    have hR0 : IsRationalAt A.F.π R q.τ := RationalScaling.isRationalAt_of_monomials_subset (A.c.rat m hm R hR q hq hUq0) fun x hx => by
      unfold monomials at hx ⊢; rw [hself]; exact hx
    have hPtR : IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hPt' : IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hπg : pullback F'.X F'.π R' = spanIn R' {i g} := by rw [hIdealSheafProperties.pull_self F'.var F'.idl hR', hπ, hpull]
    obtain ⟨⟨hN, -, -, hco⟩, hfix⟩ := hI
    refine RationalScaling.isRationalAt_of_monomialOverCube i (fun f hf => hdom.1 ⟨f, hf, rfl⟩) q'.τ q'.id0 (finCongr hN) (one_mem R') (fun f d => ?_)
      (fun b => RationalScaling.ScalesRational.of_eq_C (hv.2.1.ne_zero b) (hfix b)) hR0
      (hQM i ι v N R A.F.π g _ hv hPtR hg hg0 hgR (isLogRegular_of_isLogSubmersive hLS0) R' hspec hPt' hdom hπg)
    obtain ⟨_, e⟩ := hco ⟨f, trivial⟩ d
    rw [one_pow, one_mul]; exact e
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
