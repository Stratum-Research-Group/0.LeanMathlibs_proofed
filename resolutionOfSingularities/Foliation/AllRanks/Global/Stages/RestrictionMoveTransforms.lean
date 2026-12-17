import Foliation.AllRanks.Global.Stages.ChartRestrictionStatement
import Foliation.AllRanks.Global.Stages.UnitRootTransforms
import Foliation.AllRanks.Global.Stages.RestrictionMoveLemmas
import Foliation.AllRanks.Global.Stages.RunsAndCharts
import Foliation.AllRanks.Global.Stages.RestrictionLocalization
import Foliation.AllRanks.Global.Stages.ChartIdealRestriction
import Foliation.AllRanks.Global.Stages.ChartTransformConstruction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

universe u

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in

theorem restrictionMoveTransformsJoin_of_nonunit (hC : ChartRestrictionTransformsJoin.{u}) (hBC : BaseChangeMoveTransformsJoin.{u})
    {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsDomain T1] [IsLocalRing T1] (ι : T →+* T1)
    (hι : IsLocalHom ι) (n0 : ℕ) (v : List ℚ) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (D D' : PointedDatum.{u, u} T) (hD : D.IsDatumWithIdealInKer) (hD' : D'.IsDatumWithIdealInKer) (hm : IsRestrictionMove D D')
    (y y' z : T1) (hz : IsUnit z) (hyz : y' = z * y) (hy : y ≠ 0) (hyu : ¬ IsUnit y)
    (D1 D1' : PointedDatum.{u, u} T1) (hD1 : D1.IsDatumWithIdealInKer) (hD1' : D1'.IsDatumWithIdealInKer)
    (ht : IsChartTransform ι n0 v w N D y D1) (ht' : IsChartTransform ι n0 v w N D' y' D1') : MoveZigzag D1 D1' := by
  classical
  have hy' : y' ≠ 0 := by rw [hyz]; exact mul_ne_zero hz.ne_zero hy
  have hinv := inClass_of_isChartTransform_not_isUnit ι hι hD ht hyu
  have ht0 := ht
  have ht0' := ht'
  obtain ⟨x, Y, p, ρ, hres, hpi, hn⟩ := hm
  obtain ⟨hn1, h, Dh, hhu, hDh, vc, ci, hvc, hci, hcw, hcN, Dt, D1c, ε, hr1, hExt, hChart, hD1D, hD1R, hD1π,
    hD1s⟩ := ht
  obtain ⟨hn1', h', Dh', hhu', hDh', vc', ci', hvc', hci', hcw', hcN', Dt', D1c', ε', hr1', hExt', hChart', hD1D',
    hD1R', hD1π', hD1s'⟩ := ht'
  have hhu2 : IsUnit ((ι.comp D.π) h) := hhu
  have hhu2' : IsUnit ((ι.comp D'.π) h') := hhu'

  have hvc1 : Foliation.AllRanks.Global.Stages.EquivInvariantPair (D.n, (1 : ℚ) :: vc') (n0, v) := by rw [← hn]; exact equivInvariantPair_succ_one_cons' hvc'
  have hvv : vc = 1 :: vc' := eq_of_equivInvariantPair_of_equivInvariantPair hvc hvc1
  subst hvv
  have hq : D.Δ.invariantAt D.pointIdeal = 1 :: vc' := eq_of_equivInvariantPair_of_equivInvariantPair hinv hvc1

  have hRL4 : Foliation.AllRanks.Resolution.InvariantEqOneConsOfRestriction'.{u} := AnyUniverse.invariantEqOneConsOfRestriction
  unfold Foliation.AllRanks.Resolution.InvariantEqOneConsOfRestriction' at hRL4
  have h4 := @hRL4 D.M D'.M _ _ D.Δ x Y D'.Δ p ρ D.pointIdeal hD.1 hD'.1 hres (pointIdeal_isPrime D) (relIdeal_le_pointIdeal D hD)
  obtain ⟨ys, hrun⟩ := exists_run_extending_contacts D.Δ D.pointIdeal hD.1 (pointIdeal_isPrime D) (relIdeal_le_pointIdeal D hD) [x] h4.2.1
  have hRD1 : Foliation.AllRanks.Resolution.AnyUniverse.ContactsLeRankAndRunExists.{u} := AnyUniverse.contactsLeRankAndRunExists
  unfold Foliation.AllRanks.Resolution.AnyUniverse.ContactsLeRankAndRunExists at hRD1
  have hlen := ((@hRD1 D.M _ D.Δ D.pointIdeal hD.1 (pointIdeal_isPrime D) (relIdeal_le_pointIdeal D hD)).1 (ys ++ [x]) hrun.1).1
  obtain ⟨ho, hoq, Dho, hDho, cio, hcio, -, -, -, h0o, hx0o⟩ :=
    exists_chart_of_run_first_contact D.Δ (1 :: vc') hD.1 D.pointIdeal (pointIdeal_isPrime D) (relIdeal_le_pointIdeal D hD) hq ys x hrun hlen

  obtain ⟨ht1, hpt⟩ := hres.2.2.1 h'
  have hpiA : ∀ a, D'.π (p a) = D.π a := fun a => by rw [← RingHom.comp_apply D'.π p, hpi]
  have hdh : h ∣ h * (ho * ht1) := dvd_mul_right _ _
  have hdo : ho ∣ h * (ho * ht1) := ⟨h * ht1, by ring⟩
  have hdh' : h' ∣ p (h * (ho * ht1)) := ⟨p h * p ho, by rw [map_mul, map_mul, hpt]; ring⟩
  have hgu : IsUnit ((ι.comp D.π) (h * (ho * ht1))) := by
    simp only [RingHom.comp_apply, map_mul]
    refine hhu.mul (((isUnit_of_notMem_pointIdeal D hoq).map ι).mul ?_)
    rw [← hpiA, hpt]
    exact hhu'
  have hgu' : IsUnit ((ι.comp D'.π) (p (h * (ho * ht1)))) := by
    rw [RingHom.comp_apply, hpiA]
    exact hgu
  obtain ⟨Dg, hcg, hDg⟩ := exists_datum_localization D.Δ hD.1 (h * (ho * ht1))
  obtain ⟨Dg', hcg', hDg'⟩ := exists_datum_localization D'.Δ hD'.1 (p (h * (ho * ht1)))

  have hc1 := hyp_awayMapOfDvd D.Δ hD.1 h _ hdh Dh hDh Dg hcg hDg ci (1 :: vc') hci
  have hc1o := hyp_awayMapOfDvd D.Δ hD.1 ho _ hdo Dho hDho Dg hcg hDg cio (1 :: vc') hcio
  have hc1' := hyp_awayMapOfDvd D'.Δ hD'.1 h' _ hdh' Dh' hDh' Dg' hcg' hDg' ci' vc' hci'

  obtain ⟨p2, ρ2, hp2, hres2⟩ := isRestriction_localization D.Δ x Y D'.Δ p ρ hD.1 hres (h * (ho * ht1)) Dg Dg' hcg hcg'

  have hcomp : ∀ a, (IsLocalization.Away.lift (S := Localization.Away (h * (ho * ht1))) _ hgu)
      (awayMapOfDvd h _ hdh a) = IsLocalization.Away.lift (S := Localization.Away h) h hhu2 a :=
    eq_away_lift_of_algebraMap h _ hhu2 ((IsLocalization.Away.lift (S := Localization.Away (h * (ho * ht1))) _ hgu).comp
      (awayMapOfDvd h _ hdh)) (fun f => by rw [RingHom.comp_apply, awayMapOfDvd_algebraMap, localizationAway_lift_algebraMap])
  have hcomp' : ∀ a, (IsLocalization.Away.lift (S := Localization.Away (p (h * (ho * ht1)))) _ hgu')
      (awayMapOfDvd h' _ hdh' a) = IsLocalization.Away.lift (S := Localization.Away h') h' hhu2' a :=
    eq_away_lift_of_algebraMap h' _ hhu2' ((IsLocalization.Away.lift (S := Localization.Away (p (h * (ho * ht1)))) _ hgu').comp
      (awayMapOfDvd h' _ hdh')) (fun f => by rw [RingHom.comp_apply, awayMapOfDvd_algebraMap, localizationAway_lift_algebraMap])
  have hp2comp : ∀ a, (IsLocalization.Away.lift (S := Localization.Away (p (h * (ho * ht1)))) _ hgu') (p2 a) =
      IsLocalization.Away.lift (S := Localization.Away (h * (ho * ht1))) _ hgu a :=
    eq_away_lift_of_algebraMap _ _ hgu ((IsLocalization.Away.lift (S := Localization.Away (p (h * (ho * ht1)))) _ hgu').comp p2)
      (fun f => by
      rw [RingHom.comp_apply, hp2 f, localizationAway_lift_algebraMap, RingHom.comp_apply, RingHom.comp_apply, hpiA])

  have hJ1 := jr_isRestriction _ _ _ _ p2 ρ2 hDg hDg' hres2 rfl rfl _ _ vc' hc1 hc1'
  have hF1' : (blowupChartDataMap (awayMapOfDvd h' _ hdh') ci').radicand ∈
      (blowupChartDataMap (awayMapOfDvd h' _ hdh') ci').reesIdeal ((blowupChartDataMap (awayMapOfDvd h' _ hdh') ci').exponent : ℚ) :=
    hc1'.2.2.2.2.2.2.2.2.2.2.1
  have hNN : (blowupChartDataMap (awayMapOfDvd h' _ hdh') ci').exponent = (blowupChartDataMap (awayMapOfDvd h _ hdh) ci).exponent := hcN'.trans hcN.symm
  rw [hNN, hJ1] at hF1'
  obtain ⟨Fl, hFl, hpFl⟩ := (Ideal.mem_map_iff_of_surjective p2 hres2.2.2.1).mp hF1'

  obtain ⟨cl, hcl, hclw, hclN, hclF, hclJ, hclx⟩ := exists_hyp_recombine_F _ _ hc1 hc1o Fl hFl
  obtain ⟨h0, ha0⟩ := first_exponent_eq_one_of_hyp cl hcl
  have hx0 : cl.contact ⟨0, h0⟩ = algebraMap D.M (Localization.Away (h * (ho * ht1))) x := by
    rw [hclx h0 h0o]
    show awayMapOfDvd ho _ hdo (cio.contact ⟨0, h0o⟩) = _
    rw [hx0o, awayMapOfDvd_algebraMap]
  have hact : (D.Δ.baseChange (algebraMap D.M (Localization.Away (h * (ho * ht1)))) Dg).action
      (fun j => cl.transversalField ⟨0, h0⟩ (Fin.cast rfl j)) (cl.contact ⟨0, h0⟩) = 1 := by
    have := hcl.2.2.2.2.2.1 ⟨0, h0⟩ ⟨0, h0⟩
    rw [if_pos rfl] at this
    exact this
  have hres3 := isRestriction_congrY hres2 _ (hx0 ▸ hact)
  rw [← hx0] at hres3

  have hdivci : GradedIdealsMapIntoPowers ci (IsLocalization.Away.lift (S := Localization.Away h) h hhu2) y :=
    gradedIdealsMapIntoPowers_of_chartMap ci _ y hci.2.1 (D1.π.comp (ε : ci.chartRing →+* D1.M))
      (fun f => eq_away_lift_of_algebraMap h _ hhu2 (D1.π.comp ((ε : ci.chartRing →+* D1.M).comp (algebraMap _ ci.chartRing)))
        (fun f => hD1π f) f) hD1s
  have hdiv1 := gradedIdealsMapIntoPowers_comp ci _ y (awayMapOfDvd h _ hdh)
    (IsLocalization.Away.lift (S := Localization.Away (h * (ho * ht1))) _ hgu) (RingHom.ext hcomp) hdivci
  have hdivl : GradedIdealsMapIntoPowers cl (IsLocalization.Away.lift (S := Localization.Away (h * (ho * ht1))) _ hgu) y' := by
    rw [hyz]
    exact gradedIdealsMapIntoPowers_congr _ cl _ y z hclw hclJ hz hdiv1
  have hdivci' : GradedIdealsMapIntoPowers ci' (IsLocalization.Away.lift (S := Localization.Away h') h' hhu2') y' :=
    gradedIdealsMapIntoPowers_of_chartMap ci' _ y' hci'.2.1 (D1'.π.comp (ε' : ci'.chartRing →+* D1'.M))
      (fun f => eq_away_lift_of_algebraMap h' _ hhu2' (D1'.π.comp ((ε' : ci'.chartRing →+* D1'.M).comp (algebraMap _ ci'.chartRing)))
        (fun f => hD1π' f) f) hD1s'
  have hdiv1' := gradedIdealsMapIntoPowers_comp ci' _ y' (awayMapOfDvd h' _ hdh')
    (IsLocalization.Away.lift (S := Localization.Away (p (h * (ho * ht1)))) _ hgu') (RingHom.ext hcomp') hdivci'

  have hroot' : y' ^ (w * N) = IsLocalization.Away.lift (S := Localization.Away h') h' hhu2' ci'.radicand := by
    have e := congrArg (fun m => D1'.π (ε' m)) (radicalInChart_pow_F ci')
    simp only [map_pow] at e
    rw [hD1s', hcw', hcN'] at e
    rw [e]
    exact eq_away_lift_of_algebraMap h' _ hhu2' (D1'.π.comp ((ε' : ci'.chartRing →+* D1'.M).comp (algebraMap _ ci'.chartRing)))
      (fun f => hD1π' f) ci'.radicand
  have hroot1' : y' ^ (w * N) = IsLocalization.Away.lift (S := Localization.Away (p (h * (ho * ht1)))) _ hgu'
      (blowupChartDataMap (awayMapOfDvd h' _ hdh') ci').radicand := by
    rw [hroot']
    exact (hcomp' ci'.radicand).symm
  have hrootl : y' ^ (w * N) = IsLocalization.Away.lift (S := Localization.Away (h * (ho * ht1))) _ hgu cl.radicand := by
    rw [hclF, ← hp2comp, hpFl]
    exact hroot1'

  obtain ⟨Dtl, D1l, πl, hExtl, hChartl, -, hπl, hπls, hokl, htl⟩ :=
    isChartTransform_of_blowupChartData ι n0 v w N D hD (h * (ho * ht1)) hgu Dg hcg (1 :: vc') hvc1 cl hcl (hclw.trans hcw)
      (hclN.trans hcN) y' hy' hrootl hdivl
  obtain ⟨DtM, D1M, π'', hExtM, hChartM, -, hπM, hπMs, hokM, htM⟩ :=
    isChartTransform_of_blowupChartData ι n0 v w N D' hD' (p (h * (ho * ht1))) hgu' Dg' hcg' vc' hvc' _ hc1' hcw' hcN' y' hy' hroot1'
      hdiv1'
  have hz1 := hBC ι hι n0 v w N hw hN D D hD hD (isBaseChangeMove_refl D) y y' z hz hyz hy D1 _ hD1 hokl (Or.inl ht0)
    (Or.inl htl)
  have hz3 := hBC ι hι n0 v w N hw hN D' D' hD' hD' (isBaseChangeMove_refl D') y' y' 1 isUnit_one (one_mul y').symm hy'
    _ D1' hokM hD1' (Or.inl htM) (Or.inl ht0')

  have hC' : ChartRestrictionTransformsJoin.{u} := hC
  unfold ChartRestrictionTransformsJoin at hC'
  have hz2 := @hC' T1 _ _ _ (Localization.Away (h * (ho * ht1))) (Localization.Away (p (h * (ho * ht1)))) _ _
    (D.Δ.baseChange (algebraMap D.M (Localization.Away (h * (ho * ht1)))) Dg)
    (D'.Δ.baseChange (algebraMap D'.M (Localization.Away (p (h * (ho * ht1))))) Dg') hDg' D.Δ.rank D'.Δ.rank rfl rfl
    cl (blowupChartDataMap (awayMapOfDvd h' _ hdh') ci') vc' hcl hc1' h0
    (by rw [hx0]; exact Ideal.mem_map_of_mem _ hres.1) ha0 p2 ρ2 hres3
    (hcw'.trans (hclw.trans hcw).symm) (hcN'.trans (hclN.trans hcN).symm) (by rw [hclF, hpFl])
    (fun e => by rw [hJ1 e, hclJ e]) Dtl hExtl D1l hChartl DtM hExtM D1M hChartM πl π''
    (fun f => by rw [hπM, hπl, hp2comp]) (by rw [hπMs, hπls]) (by rw [hπls]; exact hy') D.n D'.n hn hokl hokM
  exact zigzag_trans' (zigzag_trans' hz1 hz2) hz3

theorem restrictionMoveTransformsJoin_of_chart (hC : ChartRestrictionTransformsJoin.{u}) (hBC : BaseChangeMoveTransformsJoin.{u}) : RestrictionMoveTransformsJoin.{u} := by
  intro T T1 _ _ _ _ _ ι hι n0 v w N hw hN D D' hD hD' hm y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'
  by_cases hyu : IsUnit y
  · exact restrictionMoveTransformsJoin_of_unit ι hD hD' hm hz hyz hyu hD1 hD1' ht ht'
  · rcases ht with ht | ht
    · rcases ht' with ht' | ht'
      · exact restrictionMoveTransformsJoin_of_nonunit hC hBC ι hι n0 v w N hw hN D D' hD hD' hm y y' z hz hyz hy hyu D1 D1' hD1 hD1' ht ht'
      · exfalso
        apply hyu
        have hu' := isUnit_of_isRootAdjoinTransform' ι hw hN ht'
        rw [hyz] at hu'
        exact isUnit_of_mul_isUnit_right hu'
    · exact absurd (isUnit_of_isRootAdjoinTransform' ι hw hN ht) hyu

end Foliation.AllRanks.Global.Stages

end
