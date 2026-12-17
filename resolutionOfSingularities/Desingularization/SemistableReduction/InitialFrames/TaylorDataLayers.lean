import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.SmallSetIsometricAutomorphisms
import Desingularization.SemistableReduction.InitialFrames.BaseMapSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames.TowerLayers

theorem taylorDataPointConjugate_of_isometryExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : UniversalPolydiscs.IsometryExtends.{u}) : TaylorDataPointConjugate k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β _ _ _ _ _ _ E L _
  exact TowerLayers.exists_isIsometric_aut_conj_point hU (Fact.out : p.Prime).ne_zero L

theorem existsLayerOfFieldData_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsUniqueTaylorMap : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (hFG : UniversalPolydiscs.GenericTaylorPolydiscIsFiber.{u} k p) (hVol : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume.{u} k p)
    (hVCF : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers.{u} k p) (hU : UniversalPolydiscs.IsometryExtends.{u}) (hSep : ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate.{u} k p)
    (hFiberExtendsInsep : ArtinSchreierDiscs.FiberSystemExtendsAlongPurelyInseparable.{u} k p) (hTT : TaylorExpansionPreservesTower.{u} p) : ExistsLayerOfFieldData k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S₀ κ w₀ β hv hFr hsj hP hJ hst E L hY
  obtain ⟨Y⟩ := hY
  have hEssFiniteType : Algebra.EssFiniteType k K := hFr.vff.1
  have ht : IsSeparatingTranscendenceBasis k t := hFr.sep
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨ε, tay, Φ, hopb, htc, hte, htle, hvc, htL, hfib, -⟩ :=
    exists_taylorMap_completedField hExistsUniqueTaylorMap hFG hVol hVCF hU hP ht L Y
  obtain ⟨tayj, S, hjc, hje, hjle, hgen, hSMem, hΦeq, hSΦ, yM, hRM, hfibM⟩ :=
    exists_taylorMap_subtowerCompletedField hExistsUniqueTaylorMap hFG hVol hVCF hU hSep hP ht hEssFiniteType L
  obtain ⟨hcint, hct⟩ := taylorMap_eq_subst_taylorCoordSubCoord L tay htc htle tayj hjc hje
  obtain ⟨tay', ht'c, ht'u, ht'le, ht'eq⟩ := exists_taylorMap_baseField hExistsUniqueTaylorMap L tay htc
  obtain ⟨w, hweq, htow, hw0, hwint⟩ := exists_artinSchreierTower_taylorCoord hTT L tay (taylorCoordSubCoord L tay) (fun m => (hcint m).2) tayj hjc
    hct hgen (fun i => (hst.quot.1 i).1)
  have hKKj : ∀ h : S.M, L.η h ∈ L.KKj := fun h =>
    point_mem_subtowerCompletedField L ⟨h, by rw [← hSMem]; exact h.2⟩
  have hΦc : ∀ h : S.M, Φ h = renameSumEmptyEquiv E.Q n (subst (taylorCoordSubCoord L tay) (S.Φ h)) := by
    intro h
    have e1 := htL h (point_mem_completedField L h)
    rw [← renameSumEmptyEquiv_symm_apply] at e1
    rw [hSΦ h (hKKj h), ← hct ⟨L.η h, hKKj h⟩ (point_mem_completedField L h), e1, AlgEquiv.apply_symm_apply]
  obtain ⟨c', hrad, hcc'⟩ := exists_isRadicialFreeSubst_eq_subst_inl hFiberExtendsInsep hVol E.big hEssFiniteType ht L.η Φ hvc hfib S yM hRM hfibM (taylorCoordSubCoord L tay)
    (fun m => (hcint m).2) hΦc
  obtain ⟨β', hfac⟩ := exists_isBdd_baseMap_eq_subst L hst.fac S hSMem tayj hSΦ tay (taylorCoordSubCoord L tay) (fun m => (hcint m).2) hct
    tay' ht'le ht'eq w hweq hw0 hwint c' hrad hcc'
  exact ⟨TaylorData.mk Y.iso Y.closed (point_mem_completedField L) ε hopb tay htc hte htle Φ hvc
    (fun h => htL h (point_mem_completedField L h))
    (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (fun i => rfl)
    S hSMem hΦeq tayj hjc hje hjle (taylorCoordSubCoord L tay) hcint hct w β' hfac hweq tay' ht'c ht'u ht'le ht'eq
    ⟨c', hrad, hcc'⟩ htow⟩

theorem taylorDataExists_of_existsLayerOfFieldData {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hK : ExistsLayerFieldData k p) (hOfK : ExistsLayerOfFieldData k p) : TaylorDataExists k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β h1 h2 h3 h4 h5 h6 E L
  exact hOfK K P v ι n t s j hj S κ w β h1 h2 h3 h4 h5 h6 E L
    (hK K P v ι n t s j hj S κ w β h1 h2 h3 h4 h5 h6 E L)

end Desingularization.SemistableReduction.AffinoidFrames
