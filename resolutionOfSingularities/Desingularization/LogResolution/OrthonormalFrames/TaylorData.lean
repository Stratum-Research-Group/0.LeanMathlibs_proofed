import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.IsometricPointEmbedding
import Desingularization.LogResolution.OrthonormalFrames.BaseMapSubstitution
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

theorem taylorDataConjugate {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : FiberSystems.IsometryExtends.{u}) : TaylorDataConjugate k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β _ _ _ _ _ _ _ _ E L _
  exact TaylorCoordinates.exists_isIsometric_algEquiv_pointEmbedding hU (Fact.out : p.Prime).ne_zero L

theorem nonemptyLayerOfCenterData {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hFG : FiberSystems.GenericTaylorFiberSystem.{u} k p) (hVol : FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p)
    (hVCF : FiberSystems.VirtualCoordinatesIsFiberSystem.{u} k p) (hU : FiberSystems.IsometryExtends.{u}) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis.{u} k p)
    (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration.{u} k p) (hTT : TaylorExpansionIsTower.{u} p) : NonemptyTaylorDataOfTaylorCenterData k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S₀ κ w₀ β hv hFr hsj hP hJ hsm _ hst E L hY
  obtain ⟨Y⟩ := hY
  have hEssFiniteType : HasFinitePBasis K := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hFr
  have ht : IsSeparatingBasis k t := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨ε, tay, Φ, hopb, htc, hte, htle, hvc, htL, hfib, -⟩ :=
    exists_taylorMap_and_virtualCoordinates hExistsUniqueTaylorMap hFG hVol hVCF hU hP hsm ht L Y
  obtain ⟨tayj, S, hjc, hje, hjle, hgen, hSMem, hΦeq, hSΦ, yM, hRM, hfibM⟩ :=
    exists_taylorMap_and_tangentModelData_isFiberSystem hExistsUniqueTaylorMap hFG hVol hVCF hU hSep hP hsm ht L
  obtain ⟨hcint, hct⟩ := taylorMap_eq_subst_taylorCoordDiff L tay htc htle tayj hjc hje
  obtain ⟨tay', ht'c, ht'u, ht'le, ht'eq⟩ := exists_taylorMap_baseField hExistsUniqueTaylorMap L tay htc
  obtain ⟨w, hweq, htow, hw0, hwint⟩ := exists_isArtinSchreierTower_subst_baseToAll hTT L tay (taylorCoordDiff L tay) (fun m => (hcint m).2) tayj hjc
    hct hgen (fun i => (hst.quot.1 i).1)
  have hKKj : ∀ h : S.M, L.η h ∈ L.KKj := fun h =>
    pointEmbedding_mem_completedFirstVarsField L ⟨h, by rw [← hSMem]; exact h.2⟩
  have hΦc : ∀ h : S.M, Φ h = renameSumEmptyEquiv E.Q n (subst (taylorCoordDiff L tay) (S.Φ h)) := by
    intro h
    have e1 := htL h (pointEmbedding_mem_completeField L h)
    rw [← renameSumEmptyEquiv_symm_apply] at e1
    rw [hSΦ h (hKKj h), ← hct ⟨L.η h, hKKj h⟩ (pointEmbedding_mem_completeField L h), e1, AlgEquiv.apply_symm_apply]
  obtain ⟨c', hrad, hcc'⟩ := exists_isRadicialSubst_eq_subst_inl hFiberExtendsInsep hVol E.big hEssFiniteType ht L.η (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L) Φ hvc
    hfib S yM hRM hfibM (taylorCoordDiff L tay) (fun m => (hcint m).2) hΦc
  obtain ⟨β', hfac⟩ := exists_hasBoundedCoeffs_baseMap_eq_subst L hst.fac S hSMem tayj hSΦ tay (taylorCoordDiff L tay) (fun m => (hcint m).2) hct
    tay' ht'le ht'eq w hweq hw0 hwint c' hrad hcc'
  exact ⟨TaylorData.mk Y.iso Y.closed (pointEmbedding_mem_completeField L) ε hopb tay htc hte htle Φ hvc
    (fun h => htL h (pointEmbedding_mem_completeField L h))
    (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (fun i => rfl)
    S hSMem hΦeq tayj hjc hje hjle (taylorCoordDiff L tay) hcint hct w β' hfac hweq tay' ht'c ht'u ht'le ht'eq
    ⟨c', hrad, hcc'⟩ htow⟩

theorem taylorDataExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hK : TaylorCenterDataExists k p) (hOfK : NonemptyTaylorDataOfTaylorCenterData k p) : TaylorDataExists k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β h1 h2 h3 h4 h5 h6 h7 h8 E L
  exact hOfK K P v G ι n t s e' j hj S κ w β h1 h2 h3 h4 h5 h6 h7 h8 E L
    (hK K P v G ι n t s e' j hj S κ w β h1 h2 h3 h4 h5 h6 h7 h8 E L)

end Desingularization.LogResolution.DeckTransformations
