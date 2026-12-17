import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.LimitLemma.RootSetting
import LargeCharacteristic.PowerSeriesComplete

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

variable {p n : ℕ}

private theorem rootLift_hasSubst {R : Type*} [CommRing R] {m : ℕ}
    {b : MvPowerSeries (Fin (m + 1)) R} (hb : constantCoeff b = 0) :
    HasSubst (Fin.cons b (fun i : Fin m => X i.succ) : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) R) :=
  hasSubst_of_constantCoeff_zero fun s => by
    refine Fin.cases ?_ (fun i => ?_) s
    · simpa using hb
    · simp

private theorem rootLift_subst_tailEmb {R : Type*} [CommRing R] {m : ℕ}
    {b : MvPowerSeries (Fin (m + 1)) R} (hb : constantCoeff b = 0) (a : MvPowerSeries (Fin m) R) :
    subst (Fin.cons b (fun i : Fin m => X i.succ) : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) R)
      (tailEmb R m a) = tailEmb R m a := by
  simp only [tailEmb, rename_eq_subst]
  rw [subst_comp_subst_apply (HasSubst.X_comp _) (rootLift_hasSubst hb)]
  congr 1
  funext s
  simp [subst_X (rootLift_hasSubst hb)]

private theorem rootLift_subst_eval₂ {R : Type*} [CommRing R] {m : ℕ}
    {b : MvPowerSeries (Fin (m + 1)) R} (hb : constantCoeff b = 0)
    (P : Polynomial (MvPowerSeries (Fin m) R)) (y : MvPowerSeries (Fin (m + 1)) R) :
    subst (Fin.cons b (fun i : Fin m => X i.succ) : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) R)
      (P.eval₂ (tailEmb R m).toRingHom y) =
      P.eval₂ (tailEmb R m).toRingHom
        (subst (Fin.cons b (fun i : Fin m => X i.succ) :
          Fin (m + 1) → MvPowerSeries (Fin (m + 1)) R) y) := by
  have h1 := Polynomial.hom_eval₂ P (tailEmb R m).toRingHom
    (substAlgHom (rootLift_hasSubst hb)).toRingHom y
  have h2 : (substAlgHom (rootLift_hasSubst hb)).toRingHom.comp (tailEmb R m).toRingHom =
      (tailEmb R m).toRingHom := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    exact rootLift_subst_tailEmb hb a
  rw [h2] at h1
  simpa using h1

private theorem rootLift_finSuccEquiv_tailEmb {R : Type*} [CommRing R] {m : ℕ}
    (a : MvPowerSeries (Fin m) R) :
    finSuccEquiv R m (tailEmb R m a) = PowerSeries.C a := by
  ext k x
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  rcases k with _ | j
  · have hx : (Finsupp.cons 0 x : Fin (m + 1) →₀ ℕ) = Finsupp.embDomain (Fin.succEmb m) x := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        simp at hj
      · rw [Finsupp.cons_succ]
        exact (Finsupp.embDomain_apply_self (Fin.succEmb m) x j).symm
    rw [if_pos rfl, hx]
    exact coeff_embDomain_rename (Fin.succEmb m) a x
  · rw [if_neg (Nat.succ_ne_zero j), map_zero]
    apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    have h0 := congrArg (fun z : Fin (m + 1) →₀ ℕ => z 0) hy
    simp only [Finsupp.cons_zero] at h0
    rw [Finsupp.mapDomain_of_notMem_range] at h0
    · exact Nat.succ_ne_zero j h0.symm
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi

private theorem rootLift_finSuccEquiv_eval₂ {R : Type*} [CommRing R] {m : ℕ}
    (P : Polynomial (MvPowerSeries (Fin m) R)) :
    finSuccEquiv R m (P.eval₂ (tailEmb R m).toRingHom (X 0)) = (P : PowerSeries _) := by
  have h1 := Polynomial.hom_eval₂ P (tailEmb R m).toRingHom
    (finSuccEquiv R m).toAlgHom.toRingHom (X 0)
  have h2 : (finSuccEquiv R m).toAlgHom.toRingHom.comp (tailEmb R m).toRingHom =
      PowerSeries.C := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rootLift_finSuccEquiv_tailEmb a
  rw [h2] at h1
  have h3 : (finSuccEquiv R m).toAlgHom.toRingHom (X 0) = PowerSeries.X := by
    simp
  rw [h3, Polynomial.eval₂_C_X_eq_coe] at h1
  simpa using h1

private theorem rootLift_finSuccEquiv_map {k : Type*} [Field k] {m : ℕ}
    (g : MvPowerSeries (Fin (m + 1)) (PowerSeries k)) :
    finSuccEquiv k m (MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) g) =
      PowerSeries.map (MvPowerSeries.map (PowerSeries.constantCoeff (R := k)))
        (finSuccEquiv (PowerSeries k) m g) := by
  ext d x
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_map, coeff_map, coeff_map,
    coeff_coeff_finSuccEquiv]

private theorem rootLift_red_mem {k : Type*} [Field k] {m : ℕ}
    {a : MvPowerSeries (Fin m) (PowerSeries k)}
    (ha : a ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) (PowerSeries k))) :
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) a ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) k) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  apply ha
  rw [MvPowerSeries.isUnit_iff_constantCoeff] at hu ⊢
  rw [MvPowerSeries.constantCoeff_map] at hu
  exact PowerSeries.isUnit_iff_constantCoeff.2 hu

private theorem rootLift_red_tailEmb {k : Type*} [Field k] {m : ℕ}
    (a : MvPowerSeries (Fin m) (PowerSeries k)) :
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) (tailEmb (PowerSeries k) m a) =
      tailEmb k m (MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) a) := by
  simp only [tailEmb]
  exact (rename_map _ _ _).symm

private theorem rootLift_red_lift {k : Type*} [Field k] {m : ℕ} (c : MvPowerSeries (Fin m) k) :
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k))
      (MvPowerSeries.map (algebraMap k (PowerSeries k)) c) = c := by
  ext d
  simp

theorem rootLift_exists_weierstrass (S : Setting.{u} p (n + 2))
    (c0 : MvPowerSeries (Fin (n + 1)) S.k) (hc0 : constantCoeff c0 = 0)
    (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) (hW : IsWeierstrassPoly W) (ht : S.Lam)
    (hred : S.red ht = W.eval₂ S.embA.toRingHom (X 0 - S.embA c0)) :
    ∃ (U : S.Lam) (Wt : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k))),
      IsUnit U ∧ Wt.Monic ∧ Wt.natDegree = W.natDegree ∧
      Wt.map (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))) = W ∧
      ht = U * Wt.eval₂ (tailEmb (PowerSeries S.k) (n + 1)).toRingHom
        (X 0 - tailEmb (PowerSeries S.k) (n + 1)
          (MvPowerSeries.map (algebraMap S.k (PowerSeries S.k)) c0)) := by
  classical
  set ρA : MvPowerSeries (Fin (n + 1)) (PowerSeries S.k) →+* MvPowerSeries (Fin (n + 1)) S.k :=
    MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) with hρA
  set T := tailEmb (PowerSeries S.k) (n + 1) with hT
  set Tk := tailEmb S.k (n + 1) with hTk
  set ct : MvPowerSeries (Fin (n + 1)) (PowerSeries S.k) :=
    MvPowerSeries.map (algebraMap S.k (PowerSeries S.k)) c0 with hct
  have hct0 : constantCoeff (T ct) = 0 := by
    simp [hT, hct, tailEmb, constantCoeff_rename, hc0]
  have hbP : constantCoeff (X 0 + T ct : S.Lam) = 0 := by simp [hct0]
  have hbM : constantCoeff (X 0 - T ct : S.Lam) = 0 := by simp [hct0]
  have hbk : constantCoeff (X 0 + Tk c0 : S.Ser) = 0 := by
    simp [hTk, tailEmb, constantCoeff_rename, hc0]
  have hsP := rootLift_hasSubst hbP
  have hsM := rootLift_hasSubst hbM
  have hsk := rootLift_hasSubst hbk
  set aP : Fin (n + 2) → S.Lam := Fin.cons (X 0 + T ct) (fun i : Fin (n + 1) => X i.succ) with haP
  set aM : Fin (n + 2) → S.Lam := Fin.cons (X 0 - T ct) (fun i : Fin (n + 1) => X i.succ) with haM
  set g' : S.Lam := subst aP ht with hg'

  have hinv : subst aM g' = ht := by
    rw [hg', subst_comp_subst_apply hsP hsM]
    have hfun : (fun s => subst aM (aP s)) = (X : Fin (n + 2) → S.Lam) := by
      funext s
      refine Fin.cases ?_ (fun i => ?_) s
      · simp only [haP, Fin.cons_zero]
        rw [subst_add hsM, subst_X hsM, haM, rootLift_subst_tailEmb hbM, Fin.cons_zero,
          sub_add_cancel]
      · simp only [haP, Fin.cons_succ]
        rw [subst_X hsM, haM, Fin.cons_succ]
    rw [hfun, subst_self]
    rfl

  have hredg : S.red g' = W.eval₂ Tk.toRingHom (X 0) := by
    have h1 : S.red g' = subst (fun i => MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))
        (aP i)) (S.red ht) := by
      simp only [Setting.red, hg']
      exact map_subst hsP ht
    have hfun : (fun i => MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) (aP i)) =
        (Fin.cons (X 0 + Tk c0) (fun i : Fin (n + 1) => X i.succ) : Fin (n + 2) → S.Ser) := by
      funext s
      refine Fin.cases ?_ (fun i => ?_) s
      · simp only [haP, Fin.cons_zero]
        rw [map_add, map_X, hT, rootLift_red_tailEmb, hct, rootLift_red_lift]
      · simp only [haP, Fin.cons_succ, map_X]
    rw [h1, hfun, hred]
    rw [rootLift_subst_eval₂ hbk]
    congr 1
    rw [subst_sub hsk, subst_X hsk, Fin.cons_zero, rootLift_subst_tailEmb hbk, add_sub_cancel_right]
  set E : S.Lam ≃+* PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)) :=
    RingEquivClass.toRingEquiv (finSuccEquiv (PowerSeries S.k) (n + 1)) with hE
  have hEapp : ∀ x, E x = finSuccEquiv (PowerSeries S.k) (n + 1) x := fun _ => rfl
  set Ek := finSuccEquiv S.k (n + 1) with hEk
  have hEkW : Ek (S.red g') = (W : PowerSeries _) := by
    rw [hredg, hEk]
    exact rootLift_finSuccEquiv_eval₂ W

  have hne : (E g').map (IsLocalRing.residue _) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff W.natDegree) h0
    rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff] at h1
    have h2 := rootLift_red_mem h1
    have h3 : MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))
        (PowerSeries.coeff W.natDegree (E g')) = 1 := by
      rw [← PowerSeries.coeff_map, hEapp, ← rootLift_finSuccEquiv_map, ← hEk]
      have : MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) g' = S.red g' := rfl
      rw [this, hEkW, Polynomial.coeff_coe, hW.1.coeff_natDegree]
    rw [h3] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  obtain ⟨h', rfl⟩ := E.surjective h
  have hu' : IsUnit h' := (isUnit_map_iff E h').1 H.isUnit
  have hfd := H.isDistinguishedAt
  have hg'eq : g' = f.eval₂ T.toRingHom (X 0) * h' := by
    apply E.injective
    rw [map_mul, hEapp (Polynomial.eval₂ _ _ _), rootLift_finSuccEquiv_eval₂]
    exact H.eq_mul

  have hmapdeg : (f.map ρA).natDegree = f.natDegree := hfd.monic.natDegree_map ρA
  have hredf : S.red (f.eval₂ T.toRingHom (X 0)) = (f.map ρA).eval₂ Tk.toRingHom (X 0) := by
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    · refine RingHom.ext fun a => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hρA, hT, hTk]
      exact rootLift_red_tailEmb a
    · simp [Setting.red]
  have hfac : (W : PowerSeries _) = (f.map ρA : PowerSeries _) * Ek (S.red (h')) := by
    rw [← hEkW, hg'eq, map_mul, hredf, map_mul, hEk, rootLift_finSuccEquiv_eval₂]
  have HW : (W : PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)).IsWeierstrassFactorization W 1 :=
    ⟨{ mem := fun hi => hW.2 _ hi, monic := hW.1 }, isUnit_one, (mul_one _).symm⟩
  have Hf : (W : PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)).IsWeierstrassFactorization
      (f.map ρA) (Ek (S.red (h'))) := by
    refine ⟨{ mem := fun {i} hi => ?_, monic := hfd.monic.map ρA }, ?_, hfac⟩
    · rw [hmapdeg] at hi
      rw [Polynomial.coeff_map]
      exact rootLift_red_mem (hfd.mem hi)
    · exact (hu'.map S.red).map Ek
  have hWf : W = f.map ρA := (HW.elim Hf).1
  refine ⟨subst aM (h'), f, ?_, hfd.monic, ?_, hWf.symm, ?_⟩
  · have := hu'.map (substAlgHom hsM)
    simpa using this
  · rw [← hmapdeg, ← hWf]
  · conv_lhs => rw [← hinv, hg'eq]
    rw [subst_mul hsM, rootLift_subst_eval₂ hbM, subst_X hsM, haM, Fin.cons_zero, mul_comm]

end LimitLemma

end LargeCharacteristic
