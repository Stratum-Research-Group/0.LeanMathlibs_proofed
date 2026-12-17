import LargeCharacteristic.LimitLemma.RootTestSteps

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

theorem RootCluster.dominates_of_close (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0)
    (hR : ((S.maxWeight : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0 - algebraMap _ _ c))
    (hc' : constantCoeff (pr.c0 + c) = 0) :
    S.Dominates (P.centreV (P.zPrime ep0) (pr.c0 + c) hc') := by
  classical
  by_contra hnd
  simp only [Setting.Dominates, not_forall] at hnd
  obtain ⟨t, ht0, hle⟩ := hnd
  obtain ⟨Q, hQF, hQV⟩ := SetLike.not_le_iff_exists.1 hle
  set V := P.centreV (P.zPrime ep0) (pr.c0 + c) hc' with hVdef
  have hub : ENNReal.ofReal t ≤ S.ubar Q := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht0]
    exact le_iSup₂ (f := fun (a : ℝ≥0) (_ : Q ∈ S.Fbar a) => (a : ℝ≥0∞)) ⟨t, ht0⟩ hQF
  have hval : V.value Q < ENNReal.ofReal t := by
    by_contra hge
    push Not at hge
    apply hQV
    obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
    refine (V.mem_ideal_iff hφ t Q).2 fun b hb => ?_
    have hw : 0 ≤ exponentWeight V.w b :=
      Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (V.nonneg s)
    have h1 : V.value Q ≤ ENNReal.ofReal (exponentWeight V.w b) := by
      rw [V.value_eq_iInf hφ]
      exact iInf₂_le b hb
    exact (ENNReal.ofReal_le_ofReal_iff hw).1 (hge.trans h1)
  obtain ⟨i, b0, hb0, hq0, hql, hubQ⟩ :=
    rootTest_exists_hasse h c hc' Q (lt_of_lt_of_le hval hub)
  set Q' := rootHasse (pr.c0 + c) i Q with hQ'def
  obtain ⟨aQ, haQ0, hlt1, hlt2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hubQ
  have hb0aQ : b0 < aQ := ((ENNReal.ofReal_lt_ofReal_iff').1 hlt1).1
  set Kset := Finset.univ.filter fun a : Fin D.W.natDegree =>
    ((S.maxWeight : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a - algebraMap _ _ c) with hKset
  have hroot : ∀ a : Fin D.W.natDegree, Polynomial.aeval (RC.th a) D.W = 0 := by
    intro a
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, RC.th_spec, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  have hK : ∀ a ∈ Kset, ∃ ev : S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k),
      IsRootEval S pr.c0 (RC.th a) ev ∧ RC.nuHat (ev Q') = (b0 : WithTop ℝ) := by
    intro a ha
    have has := (Finset.mem_filter.1 ha).2
    obtain ⟨ev, hev⟩ := rootTest_exists_eval S pr.c0 pr.constantCoeff_c0 D.W D.isWeierstrass
      (RC.th a) (hroot a)
    exact ⟨ev, hev, RC.rootTest_nuHat_eval h c hc Q' b0 hq0 hql a has ev hev⟩
  obtain ⟨N1, G, Gt, hN1, -, hGt, hGdeg, hGred, hGr, hGnu, hGord, hGval⟩ :=
    RC.rootTest_exists_aux h Q' b0 aQ hb0 hb0aQ hlt2.le Kset hK
  exact RC.rootTest_false h a0 ha0 c hc hR b0 aQ hb0 hb0aQ N1 hN1 G Gt hGt hGdeg hGred hGr hGnu
    hGord fun a ha => hGval a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)

end ProjectedData

end LimitLemma

end LargeCharacteristic
