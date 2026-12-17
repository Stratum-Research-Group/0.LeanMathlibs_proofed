import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ModelFramePullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem principalLogResolutionReduces_of_realizableOfModel (hRR : RealizableOfModel.{u} p) (m : ℕ) : PrincipalLogResolutionReducesToPrincipalIdeals.{u} p m := by
  intro hInv K _ _ _ F hF D hDD hDS a b ha hb q q' hq0 hqq' Ws Vs hStr hab l I hIZ hIV
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hN2 := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupCalculus.{u} p
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hQP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormalizedBlowupQuasiProjective.normalizedBlowupPreservesQuasiProjective_of_frobeniusLiftBase (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizationFinite p) p.hB
  have eX : ∀ R ∈ F.X, pullback F.X F.π R = F.π R := fun R hR => hI.pull_self F.var F.idl hR
  have hIq : ∀ i, F.IsAdmissibleIdeal F.X (I i) := fun i =>
    ⟨(hIZ i).1, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction.isHomogeneousIdeal_of_zero F (hIZ i).1, fun R hR => by rw [eX R hR]; exact (hIZ i).2 R hR⟩
  set L : List (IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) := a :: b :: F.π :: List.ofFn I with hL
  have hLq : ∀ x ∈ L, F.IsAdmissibleIdeal F.X x := by
    intro x hx
    simp only [hL, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ha
    · exact hb
    · exact (hM.self F).2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hIq i
  set c := IdealListProducts.listProd L with hcdef
  have hc : F.IsAdmissibleIdeal F.X c := IdealListProducts.isAdmissibleIdeal_listProd hM L hLq
  have hW : F.IsBlowupModel (normalizedBlowup F.X c) := ⟨c, hc, rfl⟩
  set F1 := modelFrame hI hM F (normalizedBlowup F.X c) hW with hF1
  have mv1 := hM.var hW
  have hX1 : IsNormalVariety (normalizedBlowup F.X c) := mv1.1
  have hX1o : IsOpenSubspace (normalizedBlowup F.X c) (normalizedBlowup F.X c) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isOpenSubspace_self hV hX1
  have hX1X : LiesOver (normalizedBlowup F.X c) F.X := mv1.2.2.1.1
  have epp : ∀ (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsLocalSubalgebra R →
      (∃ R' ∈ normalizedBlowup F.X c, Dominates R R') → pullback (normalizedBlowup F.X c) (pullback F.X J) R = pullback F.X J R :=
    fun J R hloc hov => hI.pull_pull F.var hX1 hX1X hloc hov
  have hF1ok : IsAdmissibleFrame p true F1 := by
    refine ⟨hF.1, hQP K F.X c F.var hc.1 hF.2.1, fun _ R hR i => ?_, hF.2.2.2⟩
    obtain ⟨R0, hR0, hd⟩ := hX1X R hR
    exact Submodule.subset_span ⟨R0, hR0, hd, hF.2.2.1 rfl R0 hR0 i⟩
  have hiff := mv1.2.2.2.2.2
  have hDS1 : IsFiberSaturated F1 D := hRR K F F1 hDS hW (fun _ _ => rfl)
  have pq : ∀ J, F.IsAdmissibleIdeal F.X J → F1.IsAdmissibleIdeal F1.X (pullback F.X J) := fun J hJ =>
    (modelFrame_isAdmissibleIdeal_iff hI hM F _ hW _).2 (hM.pullbackIdealQuasiCoherent K 0 F _ _ J hW hX1o hJ)
  have hIZ1 : IdealsCosupportedInBoundary F1 (fun i => pullback F.X (I i)) := fun i =>
    have h := hI.pull_idl F.var hX1o hX1X (hIZ i).1
    ⟨h.1, h.2.1 F.π (hIZ i).2⟩
  have hprinc : ∀ R ∈ F1.X, IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R ∧
      IsPrincipalAt (pullback F.X F.π) R ∧ ∀ i, IsPrincipalAt (pullback F.X (I i)) R := by
    intro R hR
    obtain ⟨R0, h0, hd⟩ := hX1X R hR
    obtain ⟨A, -, hRA, -⟩ := exists_isNormalAffineChart_of_mem hX1 hR
    have hloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRA).1
    obtain ⟨g, hg⟩ := (hN.var F.var hc.1).2.2.1 R hR
    have hg0 := (mem_and_ne_zero_of_pullback_eq_spanIn_singleton F.var hc.1 h0 hd hg).2
    have hops : ∀ x y : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, pullback F.X (idealMul x y) R = idealMul (pullback F.X x) (pullback F.X y) R :=
      fun x y => (hI.pull_ops F.var hloc ⟨R0, h0, hd⟩).1
    have hpr := IdealListProducts.isPrincipalAt_pullback_of_listProd hloc hops L ⟨g, hg0, hg⟩
    refine ⟨hpr a List.mem_cons_self, hpr b (List.mem_cons_of_mem _ List.mem_cons_self),
      hpr F.π (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun i => hpr (I i) ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
  obtain ⟨s, hs, hWs⟩ := hStr.1
  subst hWs
  have mvs := hM.var hStr.1
  have hWv : IsNormalVariety (normalizedBlowup F.X s) := mvs.1
  have hcW : IsCoherentIdeal (normalizedBlowup F.X s) (pullback F.X c) :=
    (hM.pullbackIdealQuasiCoherent K 0 F _ _ c hStr.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isOpenSubspace_self hV hWv) hc).1
  have hpt : ∀ R ∈ Vs, IsChartPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hWv (hStr.2.1.1 hR)
    exact ⟨A, hA, hRA⟩
  have hlocV : ∀ R ∈ Vs, IsLocalSubalgebra R := fun R hR => (hB.pt (hpt R hR)).1
  have hoverX : LiesOver Vs F.X := fun R hR => mvs.2.2.1.1 R (hStr.2.1.1 hR)
  have hcP : ∀ R ∈ Vs, IsPrincipalAt (pullback F.X c) R := by
    intro R hR
    obtain ⟨R0, h0, hd⟩ := hoverX R hR
    have hops : ∀ x y : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, pullback F.X (idealMul x y) R = idealMul (pullback F.X x) (pullback F.X y) R :=
      fun x y => (hI.pull_ops F.var (hlocV R hR) ⟨R0, h0, hd⟩).1
    refine isPrincipalAt_pullback_listProd hops (isPrincipalAt_pullback_unitIdeal h0 hd) L ?_
    intro x hx
    simp only [hL, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact (hab R hR).1
    · exact (hab R hR).2
    · exact hStr.2.2.2.1 R hR
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hIV i R hR
  have hover' : LiesOver Vs (normalizedBlowup F.X c) := (hN2.over_iff F.var hc.1 hpt hoverX).1 hcP
  have eV : ∀ (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), ∀ R ∈ Vs, pullback (normalizedBlowup F.X c) (pullback F.X J) R = pullback F.X J R :=
    fun J R hR => epp J R (hlocV R hR) (hover' R hR)
  have hm1 := hN2.mul F.var hc.1 hs.1
  have hm2 := hN2.mul F.var hs.1 hc.1
  have hW' : normalizedBlowup (normalizedBlowup F.X c) (pullback F.X s) = normalizedBlowup (normalizedBlowup F.X s) (pullback F.X c) := by
    rw [← hm1.1, hm1.2, hm2.1]
  have hopen : IsOpenSubspace Vs (normalizedBlowup (normalizedBlowup F.X c) (pullback F.X s)) := by
    rcases Set.eq_empty_or_nonempty Vs with hVe | hVne
    · rw [hVe]; exact ⟨Set.empty_subset _, fun R hR => by simp at hR⟩
    · have hVv : IsNormalVariety Vs := hV.openVar K Vs (normalizedBlowup F.X s) hWv hStr.2.1 hVne
      have hcV : IsCoherentIdeal Vs (pullback F.X c) := fun A hA hAV => hcW A hA (hAV.trans hStr.2.1.1)
      have nv := hN.var hVv hcV
      have hVeq : normalizedBlowup Vs (pullback F.X c) = Vs := by
        refine hV.eq_of_over nv.1 hVv nv.2.1.1 ?_
        intro R hR
        exact ⟨R, (hN.of_princ hVv hcV hR).2 (hcP R hR), le_rfl, fun _ h => h⟩
      have := (hN.res hWv hcW hStr.2.1).2
      rw [hVeq] at this
      rw [hW']; exact this
  have hWs' : F1.IsBlowupModel (normalizedBlowup (normalizedBlowup F.X c) (pullback F.X s)) := ⟨pullback F.X s, pq s hs, rfl⟩
  have hlevq := sublevelSet_modelFrame_pullback hI hM hP F hW ha.1 hb.1 (Real.exp (-(q : ℝ)))
  rw [← hF1] at hlevq
  have hStr1 : IsSncStructureNear F1 D (sublevelSet F1 (pullback F.X a) (pullback F.X b) (Real.exp (-(q : ℝ))))
      (normalizedBlowup (normalizedBlowup F.X c) (pullback F.X s)) Vs := by
    rw [hlevq]
    refine ⟨hWs', hopen, fun R hR h1 => ?_, fun R hR => ?_, nearSet_modelFrame_of_nearSet hI hV hM hP F hW hStr.2.2.2.2⟩
    · have e := eV F.π R hR
      have h1' : (1 : K) ∉ pullback F.X F.π R := by rw [← e]; exact h1
      exact isSncWithDivisors_congr e.symm (hStr.2.2.1 R hR h1')
    · exact isPrincipalAt_congr (eV F.π R hR).symm (hStr.2.2.2.1 R hR)
  have hab1 : ∀ R ∈ Vs, IsPrincipalAt (pullback F1.X (pullback F.X a)) R ∧ IsPrincipalAt (pullback F1.X (pullback F.X b)) R :=
    fun R hR => ⟨isPrincipalAt_congr (eV a R hR).symm (hab R hR).1, isPrincipalAt_congr (eV b R hR).symm (hab R hR).2⟩
  have hIV1 : ∀ i, ∀ R ∈ Vs, IsPrincipalAt (pullback F1.X (pullback F.X (I i))) R :=
    fun i R hR => isPrincipalAt_congr (eV (I i) R hR).symm (hIV i R hR)
  obtain ⟨J1, ⟨hJ1q, hJ1m⟩, hExt⟩ := hInv K F1 hF1ok D (by
      refine ⟨fun i => ⟨(hDD.1 i).1, fun O hO => ?_⟩, fun R hR h1 => ?_⟩
      · obtain ⟨hOX, hOd, hO1⟩ := (hDD.1 i).2 O hO
        obtain ⟨h1, h2⟩ := (hiff O).2 ⟨hOX, hO1⟩
        exact ⟨h1, hOd, h2⟩
      · obtain ⟨hRX, h1'⟩ := (hiff R).1 ⟨hR, h1⟩
        exact isSncWithDivisors_congr (eX R hRX).symm (hDD.2 R hRX h1'))
    hDS1 (pullback F.X a) (pullback F.X b) (pq a ha)
    (pq b hb) q q' hq0 hqq' _ Vs hStr1 hab1 l (fun i => pullback F.X (I i)) hIZ1 hIV1 hprinc
  have hJ1F : F.IsAdmissibleIdeal (normalizedBlowup F.X c) J1 := (modelFrame_isAdmissibleIdeal_iff hI hM F _ hW J1).1 hJ1q
  obtain ⟨J'', d, hJ'', heq, -⟩ := hM.blowupBlowup K 0 F c J1 hc hJ1F
  have nv1 := hN.var hX1 hJ1F.1
  have hpt1 : ∀ R ∈ normalizedBlowup (normalizedBlowup F.X c) J1, IsLocalSubalgebra R ∧ ∃ R' ∈ normalizedBlowup F.X c, Dominates R R' := fun R hR => by
    obtain ⟨A, -, hRA, -⟩ := exists_isNormalAffineChart_of_mem nv1.1 hR
    exact ⟨(hB.spec_iff.mp hRA).1, nv1.2.1.1 R hR⟩
  refine ⟨J'', ⟨hJ'', fun R hR => ?_⟩, ?_⟩
  · rw [heq] at hR
    obtain ⟨hloc, hov⟩ := hpt1 R hR
    have e := fun J => epp J R hloc hov
    obtain ⟨h1, h2, h3⟩ := hJ1m R hR
    refine ⟨fun hn => ?_, isPrincipalAt_congr (e F.π) h2, fun i => isPrincipalAt_congr (e (I i)) (h3 i)⟩
    have h1' : (1 : K) ∉ pullback (normalizedBlowup F.X c) (pullback F.X F.π) R := by rw [e]; exact hn
    exact isSncWithDivisors_congr (e F.π) (h1 h1')
  · obtain ⟨Vs', V0, hlog, hV0a, hV0b, hnear⟩ := hExt
    have hlev := sublevelSet_modelFrame_pullback hI hM hP F hW ha.1 hb.1 (Real.exp (-(q' : ℝ)))
    rw [← hF1] at hlev
    rw [hlev] at hnear
    refine ⟨Vs', V0, isLogBlowup_congr (fun R hR => eV F.π R hR) hlog, hV0a, ?_,
      nearSet_of_nearSet_modelFrame_normalizedBlowup hI hV hM hP F hc hW hnear⟩
    rw [heq]; exact hV0b

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
