import LargeCharacteristic.LimitLemma.GoodWeierstrass
import LargeCharacteristic.LimitLemma.RootSplit
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.PowerSeriesComplete
import LargeCharacteristic.LimitLemma.WeierstrassPrep

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

variable {p n : ℕ}

structure IsRootEval (S : Setting.{u} p (n + 2)) (c0 : MvPowerSeries (Fin (n + 1)) S.k)
    (θ : RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
    (ev : S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) : Prop where
  apply_embA : ∀ u, ev (S.embA u) = algebraMap _ _ u
  apply_X_sub : ev (X 0 - S.embA c0) = θ
  mem_adjoin : ∀ f, ∃ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) S.k),
    ev f = Polynomial.aeval θ ρ

theorem rootTest_exists_eval (S : Setting.{u} p (n + 2)) (c0 : MvPowerSeries (Fin (n + 1)) S.k)
    (hc0 : constantCoeff c0 = 0) (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k))
    (hW : IsWeierstrassPoly W) (θ : RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
    (hθ : Polynomial.aeval θ W = 0) :
    ∃ ev : S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k), IsRootEval S c0 θ ev := by
  classical
  have H : W.IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) S.k)) :=
    ⟨⟨fun {i} hi => hW.2 i hi⟩, hW.1⟩
  set e := H.algEquivQuotient with he
  set g : Polynomial (MvPowerSeries (Fin (n + 1)) S.k) ⧸ Ideal.span {W} →ₐ[MvPowerSeries (Fin (n + 1)) S.k]
      RootClosure (MvPowerSeries (Fin (n + 1)) S.k) :=
    Ideal.Quotient.liftₐ _ (Polynomial.aeval θ) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hθ, mul_zero]) with hg
  set Φ := (rootShift c0).trans (MvPowerSeries.finSuccEquiv S.k (n + 1)) with hΦ
  have hgmk : ∀ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) S.k),
      g (Ideal.Quotient.mk _ ρ) = Polynomial.aeval θ ρ := fun ρ => by
    rw [hg, Ideal.Quotient.liftₐ_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have hpoly : ∀ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) S.k),
      e.symm (Ideal.Quotient.mk _ (ρ : PowerSeries (MvPowerSeries (Fin (n + 1)) S.k))) =
        Ideal.Quotient.mk _ ρ := fun ρ => by
    rw [AlgEquiv.symm_apply_eq, he]
    simp only [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    rw [Ideal.quotient_map_mkₐ]
    simp only [Ideal.Quotient.mkₐ_eq_mk, Polynomial.coeToPowerSeries.algHom_apply,
      Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
  refine ⟨(g.toRingHom.comp e.symm.toRingEquiv.toRingHom).comp
    ((Ideal.Quotient.mk _).comp Φ.toRingEquiv.toRingHom), ?_, ?_, ?_⟩
  · intro u
    change g (e.symm (Ideal.Quotient.mk _ (Φ (S.embA u)))) = _
    have h1 : Φ (S.embA u) = ((Polynomial.C u : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) :
        PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)) := by
      rw [hΦ, AlgEquiv.trans_apply, rootShift_tailEmb, rootSplit_finSuccEquiv_tailEmb,
        Polynomial.coe_C]
    rw [h1, hpoly, hgmk, Polynomial.aeval_C]
  · change g (e.symm (Ideal.Quotient.mk _ (Φ (X 0 - S.embA c0)))) = _
    have h1 : Φ (X 0 - S.embA c0) = ((Polynomial.X : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) :
        PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)) := by
      rw [hΦ, AlgEquiv.trans_apply, rootShift_X_sub hc0, finSuccEquiv_X_zero, Polynomial.coe_X]
    rw [h1, hpoly, hgmk, Polynomial.aeval_X]
  · intro f
    obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ (Φ f)))
    refine ⟨ρ, ?_⟩
    change g (e.symm (Ideal.Quotient.mk _ (Φ f))) = _
    rw [← hρ, hgmk]

namespace ProjectedData

variable {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}

private theorem rootTest_toWithTop_le_iff {x : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    (t : WithTop ℝ) ≤ centreValuation_toWithTop x ↔ ENNReal.ofReal t ≤ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp [centreValuation_toWithTop_top]
  | coe x =>
    rw [centreValuation_toWithTop_coe, WithTop.coe_le_coe, ENNReal.ofReal_eq_coe_nnreal ht,
      ENNReal.coe_le_coe]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

private theorem rootTest_centreValuation_ne_top {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {a : MvPowerSeries σ k} (ha : a ≠ 0) : centreValuation C a ≠ ⊤ := by
  rw [centreValuation_apply]
  have h := C.value_ne_top ha
  lift C.value a to ℝ≥0 using h with x
  rw [centreValuation_toWithTop_coe]
  exact WithTop.coe_ne_top

private theorem rootTest_coeff_hasse {K : Type*} [Field K] {m : ℕ}
    (d : MvPowerSeries (Fin m) K) (i l : ℕ) (G : MvPowerSeries (Fin (m + 1)) K) :
    rootCoeff d (rootHasse d i G) l = (((l + i).choose i : ℕ) : K) • rootCoeff d G (l + i) := by
  ext e
  unfold rootCoeff rootHasse
  rw [AlgEquiv.apply_symm_apply, coeff_coeff_finSuccEquiv, coeff_hasseDeriv, coeff_smul,
    coeff_coeff_finSuccEquiv]
  have hadd : (Finsupp.cons l e : Fin (m + 1) →₀ ℕ) + Finsupp.single 0 i =
      Finsupp.cons (l + i) e := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [Fin.succ_ne_zero]
  rw [hadd]
  congr 1
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [Finsupp.support_single _ hi.ne', Finset.prod_singleton]
    simp

theorem rootTest_exists_hasse (h : HypZ P sc pr ep0) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc' : constantCoeff (pr.c0 + c) = 0) (Q : S.Ser)
    (hQ : (P.centreV (P.zPrime ep0) (pr.c0 + c) hc').value Q < S.ubar Q) :
    ∃ (i : ℕ) (a0 : ℝ), 0 ≤ a0 ∧
      centreValuation (P.vZ (P.zPrime ep0))
          (rootCoeff (pr.c0 + c) (rootHasse (pr.c0 + c) i Q) 0) = (a0 : WithTop ℝ) ∧
      (∀ l : ℕ, ((a0 - l * S.maxWeight : ℝ) : WithTop ℝ) ≤
        centreValuation (P.vZ (P.zPrime ep0))
          (rootCoeff (pr.c0 + c) (rootHasse (pr.c0 + c) i Q) l)) ∧
      ENNReal.ofReal a0 < S.ubar (rootHasse (pr.c0 + c) i Q) := by
  classical
  set V := P.centreV (P.zPrime ep0) (pr.c0 + c) hc' with hVdef
  set ν := centreValuation (P.vZ (P.zPrime ep0)) with hν
  set R := S.maxWeight with hRdef
  set q : ℕ → MvPowerSeries (Fin (n + 1)) S.k := fun l => rootCoeff (pr.c0 + c) Q l with hq
  have hR : 0 < R := lt_of_lt_of_le (P.b_pos 0) (P.b_le 0)
  have hsplit := fun t => rootSplit_le_centreValuation_iff (P.vZ (P.zPrime ep0)) V hc' R rfl rfl Q t

  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp [Centre.value_zero] at hQ
  obtain ⟨l0, hl0⟩ : ∃ l0, q l0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hQ0
    have h1 : MvPowerSeries.finSuccEquiv S.k (n + 1) (rootShift (pr.c0 + c) Q) = 0 :=
      PowerSeries.ext fun l => by rw [map_zero]; exact hcon l
    have h2 : rootShift (pr.c0 + c) Q = 0 := by
      rw [← map_zero (MvPowerSeries.finSuccEquiv S.k (n + 1))] at h1
      exact (MvPowerSeries.finSuccEquiv S.k (n + 1)).injective h1
    rw [← map_zero (rootShift (pr.c0 + c))] at h2
    exact (rootShift (pr.c0 + c)).injective h2

  set v : ℕ → WithTop ℝ := fun l => ν (q l) + ((l * R : ℝ) : WithTop ℝ) with hv
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 (rootTest_centreValuation_ne_top _ hl0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, M + l0 * R < L * R := by
    obtain ⟨L, hL⟩ := exists_nat_gt ((M + l0 * R) / R)
    exact ⟨L, by rwa [div_lt_iff₀ hR] at hL⟩
  have hne : ((Finset.range L).filter fun l => q l ≠ 0).Nonempty := by
    refine ⟨l0, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hl0⟩⟩
    have hM0 : 0 ≤ M := by
      have := rootSplit_centreValuation_nonneg (P.vZ (P.zPrime ep0)) (q l0)
      rw [← hM] at this
      exact_mod_cast this
    have : (l0 : ℝ) * R < L * R := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right this hR.le)
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image _ v hne
  have hqi : q i ≠ 0 := (Finset.mem_filter.1 hi).2
  have hiL : i < L := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (rootTest_centreValuation_ne_top _ hqi)
  have hx0 : 0 ≤ x := by
    have := rootSplit_centreValuation_nonneg (P.vZ (P.zPrime ep0)) (q i)
    rw [← hx] at this
    exact_mod_cast this

  have hmin : ∀ l : ℕ, ((x + i * R - l * R : ℝ) : WithTop ℝ) ≤ ν (q l) := by
    intro l
    by_cases hql : q l = 0
    · rw [hql, AddValuation.map_zero]; exact le_top
    by_cases hlL : l < L
    · have h1 := himin l (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlL, hql⟩)
      simp only [hv] at h1
      rw [← hx] at h1
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (rootTest_centreValuation_ne_top _ hql)
      rw [← hy] at h1 ⊢
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact WithTop.coe_le_coe.2 (by linarith)
    · push Not at hlL
      have hvi := himin l0 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        have hM0 : 0 ≤ M := by
          have := rootSplit_centreValuation_nonneg (P.vZ (P.zPrime ep0)) (q l0)
          rw [← hM] at this
          exact_mod_cast this
        have : (l0 : ℝ) * R < L * R := by linarith
        exact_mod_cast (lt_of_mul_lt_mul_right this hR.le)), hl0⟩)
      simp only [hv] at hvi
      rw [← hx, ← hM, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hvi
      have hLl : (L : ℝ) * R ≤ l * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlL) hR.le
      refine le_trans ?_ (rootSplit_centreValuation_nonneg _ _)
      exact WithTop.coe_le_coe.2 (by linarith)

  have hVQ : ENNReal.ofReal (x + i * R) ≤ V.value Q := by
    have h1 : ((x + i * R : ℝ) : WithTop ℝ) ≤ centreValuation V Q :=
      (hsplit (x + i * R)).2 hmin
    rw [centreValuation_apply] at h1
    exact (rootTest_toWithTop_le_iff (by positivity)).1 h1

  set Q' := rootHasse (pr.c0 + c) i Q with hQ'
  have hcoef : ∀ l : ℕ, ((x - l * R : ℝ) : WithTop ℝ) ≤ ν (rootCoeff (pr.c0 + c) Q' l) := by
    intro l
    rw [hQ', rootTest_coeff_hasse, smul_eq_C_mul, AddValuation.map_mul]
    have h1 := hmin (l + i)
    have h2 : ((x - l * R : ℝ) : WithTop ℝ) = ((x + i * R - ((l + i : ℕ) : ℝ) * R : ℝ) :
        WithTop ℝ) := by
      congr 1; push_cast; ring
    rw [h2]
    calc _ ≤ ν (q (l + i)) := h1
      _ ≤ _ := le_add_of_nonneg_left (rootSplit_centreValuation_nonneg _ _)
  have hq'0 : rootCoeff (pr.c0 + c) Q' 0 = q i := by
    rw [hQ', rootTest_coeff_hasse]
    simp [hq]

  set ψ := (rootShift (pr.c0 + c)).symm with hψ
  have hT : IsParameters (fun j => ψ (X j)) := by
    rw [isParameters_iff_isStraightenable]
    exact ⟨ψ.symm, fun j => by simp⟩
  have hub := S.ubar_le_ubar_hasseDeriv hT ψ (fun j => rfl) (Finsupp.single 0 i) Q
  have hdeg : ((Finsupp.single (0 : Fin (n + 2)) i).degree : ℝ) = i := by
    simp [Finsupp.degree_single]
  rw [hdeg] at hub
  have hQ'eq : ψ (hasseDeriv (Finsupp.single 0 i) (ψ.symm Q)) = Q' := by
    rw [hQ', hψ, AlgEquiv.symm_symm]
    rfl
  rw [hQ'eq] at hub
  refine ⟨i, x, hx0, ?_, fun l => ?_, ?_⟩
  · rw [hq'0]; exact hx.symm
  · exact hcoef l
  · have h1 : ENNReal.ofReal x + ENNReal.ofReal (R * i) < S.ubar Q' + ENNReal.ofReal (R * i) := by
      rw [← ENNReal.ofReal_add hx0 (by positivity), show x + R * i = x + i * R by ring]
      exact lt_of_le_of_lt hVQ (lt_of_lt_of_le hQ hub)
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h1

variable {D : WeierstrassData P sc pr ep0}

private theorem rootTestNu_lt_add {u s : ℝ} {x y : WithTop ℝ} (hx : (u : WithTop ℝ) ≤ x)
    (hy : (s : WithTop ℝ) < y) : ((u + s : ℝ) : WithTop ℝ) < x + y := by
  induction x using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe y =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      have h1 : u ≤ x := WithTop.coe_le_coe.1 hx
      have h2 : s < y := WithTop.coe_lt_coe.1 hy
      linarith

private theorem rootTestNu_lt_nsmul {R : ℝ} {y : WithTop ℝ} (hy : (R : WithTop ℝ) < y) (i : ℕ) :
    ((((i + 1 : ℕ) : ℝ) * R : ℝ) : WithTop ℝ) < (i + 1) • y := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    rw [succ_nsmul]
    have h := rootTestNu_lt_add ih.le hy
    have he : (((i + 1 : ℕ) : ℝ) * R + R : ℝ) = (((i + 1 + 1 : ℕ) : ℝ) * R : ℝ) := by
      push_cast; ring
    rwa [he] at h

theorem RootCluster.rootTest_nuHat_eval (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0) (Q' : S.Ser) (a0 : ℝ)
    (h0 : centreValuation (P.vZ (P.zPrime ep0)) (rootCoeff (pr.c0 + c) Q' 0) = (a0 : WithTop ℝ))
    (hl : ∀ l : ℕ, ((a0 - l * S.maxWeight : ℝ) : WithTop ℝ) ≤
      centreValuation (P.vZ (P.zPrime ep0)) (rootCoeff (pr.c0 + c) Q' l))
    (a : Fin D.W.natDegree)
    (hs : ((S.maxWeight : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a - algebraMap _ _ c))
    (ev : S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
    (hev : IsRootEval S pr.c0 (RC.th a) ev) :
    RC.nuHat (ev Q') = (a0 : WithTop ℝ) := by
  classical
  set ν := centreValuation (P.vZ (P.zPrime ep0)) with hν
  set R := S.maxWeight with hRdef
  set d := pr.c0 + c with hd_def
  set t := RC.th a - algebraMap (MvPowerSeries (Fin (n + 1)) S.k)
    (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) c with ht
  have hR : 0 < R := lt_of_lt_of_le (P.b_pos 0) (P.b_le 0)
  have hd : constantCoeff d = 0 := by rw [hd_def, map_add, pr.constantCoeff_c0, hc, add_zero]

  obtain ⟨-, -, -, -, -, -, -, hnu, -⟩ := P.rootSetting_spec (P.zPrime ep0) pr.c0
  have hext : ∀ u, RC.nuHat (algebraMap (MvPowerSeries (Fin (n + 1)) S.k)
      (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) u) = ν u := fun u => by
    rw [RC.nuHat_ext u, hnu]

  have hroot : Polynomial.aeval (RC.th a) D.W = 0 := by
    rw [← Polynomial.eval_map_algebraMap, RC.th_spec, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  have hθpos : 0 < RC.nuHat (RC.th a) :=
    rootPolySeries_nuHat_root_pos (P.vZ (P.zPrime ep0))
      (fun i => add_pos_of_pos_of_nonneg (P.b_pos i) (P.zPrime ep0).2) RC.nuHat hext D.W
      D.isWeierstrass (RC.th a) hroot

  have hadj : ∀ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) S.k),
      0 ≤ RC.nuHat (Polynomial.aeval (RC.th a) ρ) := by
    intro ρ
    rw [Polynomial.aeval_eq_sum_range]
    refine AddValuation.map_le_sum _ fun i _ => ?_
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow, hext]
    exact add_nonneg (rootSplit_centreValuation_nonneg _ _) (nsmul_nonneg hθpos.le _)

  set Ψ := ((rootShift d).trans (MvPowerSeries.finSuccEquiv S.k (n + 1))).symm with hΨ
  set ev' := ev.comp Ψ.toRingEquiv.toRingHom with hev'
  have hev'C : ∀ u, ev' (PowerSeries.C u) = algebraMap _ _ u := fun u => by
    have h1 : Ψ (PowerSeries.C u) = S.embA u := by
      rw [hΨ, AlgEquiv.symm_trans_apply]
      rw [(AlgEquiv.symm_apply_eq _).2 (rootSplit_finSuccEquiv_tailEmb u).symm]
      exact (AlgEquiv.symm_apply_eq _).2 (rootShift_tailEmb d u).symm
    change ev (Ψ (PowerSeries.C u)) = _
    rw [h1, hev.apply_embA]
  have hev'X : ev' PowerSeries.X = t := by
    have h1 : Ψ PowerSeries.X = X 0 - S.embA d := by
      rw [hΨ, AlgEquiv.symm_trans_apply]
      rw [(AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_zero).symm]
      exact (AlgEquiv.symm_apply_eq _).2 (rootShift_X_sub hd).symm
    change ev (Ψ PowerSeries.X) = _
    rw [h1, hd_def, map_add, show X 0 - (S.embA pr.c0 + S.embA c) = (X 0 - S.embA pr.c0) - S.embA c
      by ring, map_sub, hev.apply_X_sub, hev.apply_embA]

  set F := MvPowerSeries.finSuccEquiv S.k (n + 1) (rootShift d Q') with hF
  have hQF : Q' = Ψ F := by
    have h1 : ((rootShift d).trans (MvPowerSeries.finSuccEquiv S.k (n + 1))) Q' = F := rfl
    rw [hΨ, ← h1, AlgEquiv.symm_apply_apply]
  have hcoef : ∀ l, PowerSeries.coeff l F = rootCoeff d Q' l := fun l => rfl
  obtain ⟨m, hm⟩ := exists_nat_gt (a0 / R)
  have hm' : a0 < ((m + 1 : ℕ) : ℝ) * R := by
    have := (div_lt_iff₀ hR).1 hm
    push_cast
    nlinarith
  obtain ⟨T, hT⟩ : PowerSeries.X ^ (m + 1) ∣
      F - ∑ l ∈ Finset.range (m + 1), PowerSeries.C (PowerSeries.coeff l F) * PowerSeries.X ^ l := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, map_sum]
    simp only [PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (m + 1)) j, if_pos (Finset.mem_range.2 hj), sub_self]
  have hsplit : F = PowerSeries.C (PowerSeries.coeff 0 F) +
      (∑ i ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff (i + 1) F) * PowerSeries.X ^ (i + 1) +
        PowerSeries.X ^ (m + 1) * T) := by
    rw [← hT, Finset.sum_range_succ']
    ring
  have hevQ : ev Q' = algebraMap _ _ (rootCoeff d Q' 0) +
      (∑ i ∈ Finset.range m, algebraMap _ _ (rootCoeff d Q' (i + 1)) * t ^ (i + 1) +
        t ^ (m + 1) * ev' T) := by
    have h1 : ev Q' = ev' F := by rw [hQF]; rfl
    rw [h1]
    conv_lhs => rw [hsplit]
    simp only [map_add, map_sum, map_mul, map_pow, hev'C, hev'X, hcoef]

  have hterm : ∀ i ∈ Finset.range m, (a0 : WithTop ℝ) <
      RC.nuHat (algebraMap _ _ (rootCoeff d Q' (i + 1)) * t ^ (i + 1)) := by
    intro i _
    rw [AddValuation.map_mul, AddValuation.map_pow, hext]
    have h1 := hl (i + 1)
    have h2 := rootTestNu_lt_add h1 (rootTestNu_lt_nsmul hs i)
    have he : (a0 - ((i + 1 : ℕ) : ℝ) * R + ((i + 1 : ℕ) : ℝ) * R : ℝ) = a0 := by ring
    rw [he] at h2
    exact h2
  have htail : (a0 : WithTop ℝ) < RC.nuHat (t ^ (m + 1) * ev' T) := by
    rw [AddValuation.map_mul, AddValuation.map_pow]
    obtain ⟨ρ, hρ⟩ := hev.mem_adjoin (Ψ T)
    have h1 : (0 : WithTop ℝ) ≤ RC.nuHat (ev' T) := by
      change (0 : WithTop ℝ) ≤ RC.nuHat (ev (Ψ T))
      rw [hρ]
      exact hadj ρ
    have h2 := rootTestNu_lt_add (u := 0) (by exact_mod_cast h1) (rootTestNu_lt_nsmul hs m)
    rw [zero_add, add_comm (RC.nuHat (ev' T))] at h2
    exact lt_trans (WithTop.coe_lt_coe.2 hm') h2
  have hrest : (a0 : WithTop ℝ) < RC.nuHat
      (∑ i ∈ Finset.range m, algebraMap _ _ (rootCoeff d Q' (i + 1)) * t ^ (i + 1) +
        t ^ (m + 1) * ev' T) := by
    refine lt_of_lt_of_le (lt_min ?_ htail) (AddValuation.map_add _ _ _)
    exact AddValuation.map_lt_sum _ WithTop.coe_ne_top hterm
  rw [hevQ, AddValuation.map_add_eq_of_lt_left _ (by rwa [hext, h0]), hext, h0]

private theorem rootTestAux_infinite (k : Type*) [Field k] [IsSepClosed k] : Infinite k := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite k
  let f : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X - 1
  have hder : Polynomial.derivative f = -1 := by
    simp [f, Polynomial.derivative_X_pow]
  have hsep : f.Separable := ⟨0, -1, by rw [hder]; ring⟩
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have h1 := congrArg Polynomial.derivative (Polynomial.eq_C_of_degree_eq_zero h0)
    rw [Polynomial.derivative_C, hder] at h1
    exact neg_ne_zero.mpr one_ne_zero h1
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root f hdeg hsep
  have h1 : Polynomial.eval x f = -1 := by simp [f, FiniteField.pow_card]
  rw [hx.eq_zero] at h1
  exact one_ne_zero (neg_eq_zero.mp h1.symm)

private def rootTestAux_restrict (K : Type*) [Field K] (m : ℕ) :
    MvPowerSeries (Fin (m + 1)) K →+* PowerSeries K :=
  (PowerSeries.map (constantCoeff : MvPowerSeries (Fin m) K →+* K)).comp
    (MvPowerSeries.finSuccEquiv K m : MvPowerSeries (Fin (m + 1)) K →+* PowerSeries (MvPowerSeries (Fin m) K))

private theorem rootTestAux_coeff_restrict {K : Type*} [Field K] {m : ℕ}
    (f : MvPowerSeries (Fin (m + 1)) K) (j : ℕ) :
    PowerSeries.coeff j (rootTestAux_restrict K m f) = coeff (Finsupp.single 0 j) f := by
  simp only [rootTestAux_restrict, RingHom.comp_apply, RingHom.coe_coe]
  rw [PowerSeries.coeff_map, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv]
  have hcons : (Finsupp.cons j 0 : Fin (m + 1) →₀ ℕ) = Finsupp.single 0 j := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  rw [hcons]

private theorem rootTestAux_nonneg_aeval {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    (v : RealValuation F) (hA : ∀ a : A, 0 ≤ v (algebraMap A F a)) {θ : F} (hθ : 0 ≤ v θ)
    (q : Polynomial A) : 0 ≤ v (Polynomial.aeval θ q) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine AddValuation.map_le_sum v fun i _ => ?_
  rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (hA _) (nsmul_nonneg hθ i)

private theorem rootTestAux_eq_zero_of_mul_eq_one {F : Type*} [Field F] (v : RealValuation F)
    {x y : F} (hxy : x * y = 1) (hx : 0 ≤ v x) (hy : 0 ≤ v y) : v x = 0 := by
  have h1 : v x + v y = 0 := by rw [← AddValuation.map_mul, hxy, AddValuation.map_one]
  exact le_antisymm (h1 ▸ le_add_of_nonneg_right hy) hx

private theorem rootTestAux_subsingleton {k F : Type*} [Field k] [Field F] (v : RealValuation F)
    (ψ : k →+* F) (hψ : ∀ d : k, d ≠ 0 → v (ψ d) = 0) (x y : F) (t : WithTop ℝ) (hx : v x = t) :
    {gg : k | t < v (x + ψ gg * y)}.Subsingleton := by
  intro g1 hg1 g2 hg2
  simp only [Set.mem_ofPred_eq] at hg1 hg2
  by_contra hne
  have hle : ∀ gg : k, v y ≤ v (ψ gg * y) := by
    intro gg
    by_cases hg : gg = 0
    · simp [hg]
    · rw [AddValuation.map_mul, hψ gg hg, zero_add]
  have hd : (ψ g2 - ψ g1) * y = (x + ψ g2 * y) - (x + ψ g1 * y) := by ring
  have hy : t < v y := by
    have h1 : t < v ((ψ g2 - ψ g1) * y) := by
      rw [hd]
      exact lt_of_lt_of_le (lt_min hg2 hg1) (AddValuation.map_sub v _ _)
    rwa [← map_sub, AddValuation.map_mul, hψ _ (sub_ne_zero.2 fun h => hne h.symm), zero_add] at h1
  have h2 : v (x + ψ g1 * y) = t := by
    rw [AddValuation.map_add_eq_of_lt_left v (by rw [hx]; exact lt_of_lt_of_le hy (hle g1)), hx]
  rw [h2] at hg1
  exact lt_irrefl t hg1

private theorem rootTestAux_ubar_pow {S : Setting.{u} p (n + 2)} (hw : ∀ i, 0 < S.centre.w i)
    (f : S.Ser) (N : ℕ) : N • S.ubar f ≤ S.ubar (f ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc (N + 1) • S.ubar f = N • S.ubar f + S.ubar f := succ_nsmul _ _
      _ ≤ S.ubar (f ^ N) + S.ubar f := add_le_add ih le_rfl
      _ ≤ S.ubar (f ^ N * f) := S.ubar_add_ubar_le_ubar_mul hw (f ^ N) f
      _ = S.ubar (f ^ (N + 1)) := by rw [pow_succ]

private theorem rootTestAux_ev_rootPolySeries {S : Setting.{u} p (n + 2)}
    {c0 : MvPowerSeries (Fin (n + 1)) S.k} {θ : RootClosure (MvPowerSeries (Fin (n + 1)) S.k)}
    {ev : S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k)} (hev : IsRootEval S c0 θ ev)
    (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) :
    ev (rootPolySeries S c0 W) = Polynomial.aeval θ W := by
  unfold rootPolySeries
  rw [Polynomial.hom_eval₂, hev.apply_X_sub, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext fun u => hev.apply_embA u

theorem RootCluster.rootTest_exists_aux (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (Q' : S.Ser) (a0 aQ : ℝ) (ha0 : 0 ≤ a0) (haQ : a0 < aQ)
    (hQ' : ENNReal.ofReal aQ ≤ S.ubar Q') (Kset : Finset (Fin D.W.natDegree))
    (hK : ∀ a ∈ Kset, ∃ ev : S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k),
      IsRootEval S pr.c0 (RC.th a) ev ∧ RC.nuHat (ev Q') = (a0 : WithTop ℝ)) :
    ∃ (N1 : ℕ) (G : Polynomial (MvPowerSeries (Fin (n + 1)) S.k))
      (Gt : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k))),
      1 ≤ N1 ∧ IsWeierstrassPoly G ∧ Gt.Monic ∧ Gt.natDegree = G.natDegree ∧
      (P.rootSetting (P.zPrime ep0) pr.c0).redPoly Gt = G ∧
      (G.natDegree : ℝ) ≤ N1 * aQ / S.maxWeight * (1 + 3 * gaugeDelta) ∧
      ((N1 * aQ : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).nuKO Gt ∧
      ((N1 * aQ / S.maxWeight : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).Ord G ∧
      ∀ a ∈ Kset, RC.nuHat (Polynomial.aeval (RC.th a) G) ≤ ((N1 * a0 : ℝ) : WithTop ℝ) := by
  classical
  have hR : 0 < S.maxWeight := lt_of_lt_of_le (P.b_pos 0) (P.b_le 0)
  have hw := h.weights_pos
  have hc0 : constantCoeff pr.c0 = 0 := pr.constantCoeff_c0
  have hdel : gaugeDelta = 1 / 10000 := rfl
  have hj0 : (1 : ℝ) ≤ D.j0 := by exact_mod_cast D.j0_pos
  have haQ0 : 0 < aQ := lt_of_le_of_lt ha0 haQ
  obtain ⟨-, -, -, -, -, -, -, s8, -⟩ := P.rootSetting_spec (P.zPrime ep0) pr.c0

  set K0 : ℝ := D.j0 * S.maxWeight * (1 - 2 * gaugeDelta) with hK0
  have hK0pos : 0 < K0 := mul_pos (mul_pos (by linarith) hR) (by rw [hdel]; norm_num)
  obtain ⟨N1, hN1big⟩ := exists_nat_ge (20000 * D.j0 * S.maxWeight / aQ + 1)
  have hquot : 0 ≤ 20000 * D.j0 * S.maxWeight / aQ :=
    div_nonneg (by positivity) haQ0.le
  have hN1 : 1 ≤ N1 := by
    have : (1 : ℝ) ≤ N1 := by linarith
    exact_mod_cast this
  have hN1a : 20000 * D.j0 * S.maxWeight ≤ N1 * aQ := by
    have h1 : 20000 * D.j0 * S.maxWeight / aQ ≤ N1 := by linarith
    rwa [div_le_iff₀ haQ0] at h1
  set N2 : ℕ := ⌈N1 * aQ / K0⌉₊ with hN2
  have hN2a : N1 * aQ ≤ N2 * K0 := by
    have := Nat.le_ceil (N1 * aQ / K0)
    rwa [div_le_iff₀ hK0pos] at this
  have hN2b : (N2 : ℝ) < N1 * aQ / K0 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdeg : (N2 : ℝ) * D.j0 ≤ N1 * aQ / S.maxWeight * (1 + 3 * gaugeDelta) := by
    set u := N1 * aQ / S.maxWeight with hu
    have hu1 : 20000 * D.j0 ≤ u := by
      rw [hu, le_div_iff₀ hR]
      linarith
    have hj0ne : (D.j0 : ℝ) ≠ 0 := by positivity
    have he : N1 * aQ / K0 * D.j0 = u * (5000 / 4999) := by
      rw [hK0, hu, hdel]
      field_simp
      ring
    have h2 : (N2 : ℝ) * D.j0 < u * (5000 / 4999) + D.j0 := by
      have := mul_lt_mul_of_pos_right hN2b (by linarith : (0 : ℝ) < D.j0)
      rwa [add_mul, one_mul, he] at this
    rw [hdel]
    linarith

  have hρT : rootTestAux_restrict S.k (n + 1) D.Qt ≠ 0 := by
    intro h0
    apply D.coeff_Qt
    rw [← rootTestAux_coeff_restrict, h0, map_zero]
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, (rootTestAux_restrict S.k (n + 1) D.Qt).order = m0 :=
    ⟨_, (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm⟩
  have hm0j : m0 ≤ D.j0 := by
    have := PowerSeries.order_le D.j0
      (by rw [rootTestAux_coeff_restrict]; exact D.coeff_Qt : PowerSeries.coeff D.j0
        (rootTestAux_restrict S.k (n + 1) D.Qt) ≠ 0)
    rw [hm0] at this
    exact_mod_cast this
  set M := N2 * m0 with hMdef
  have hc2 : coeff (Finsupp.single 0 M) (D.Qt ^ N2) ≠ 0 := by
    rw [← rootTestAux_coeff_restrict, map_pow]
    have hne : rootTestAux_restrict S.k (n + 1) D.Qt ^ N2 ≠ 0 := pow_ne_zero _ hρT
    have ho : (rootTestAux_restrict S.k (n + 1) D.Qt ^ N2).order = ((N2 * m0 : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_pow, hm0, nsmul_eq_mul]
      push_cast
      rfl
    have := PowerSeries.coeff_order hne
    rwa [ho, ENat.toNat_natCast] at this
  set c1 := coeff (Finsupp.single 0 M) (Q' ^ N1) with hc1
  set c2 := coeff (Finsupp.single 0 M) (D.Qt ^ N2) with hc2def

  have hA : ∀ a : MvPowerSeries (Fin (n + 1)) S.k,
      0 ≤ RC.nuHat (algebraMap _ (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) a) := by
    intro a
    rw [RC.nuHat_ext a]
    exact (P.rootSetting (P.zPrime ep0) pr.c0).nu_nonneg a
  set ψ : S.k →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k) :=
    (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) _).comp
      (algebraMap S.k (MvPowerSeries (Fin (n + 1)) S.k)) with hψdef
  have hψ : ∀ d : S.k, d ≠ 0 → RC.nuHat (ψ d) = 0 := by
    intro d hd
    refine rootTestAux_eq_zero_of_mul_eq_one RC.nuHat (y := ψ d⁻¹) ?_ (hA _) (hA _)
    rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  have hroot : ∀ b, Polynomial.aeval (RC.th b) D.W = 0 := by
    intro b
    have h1 := congrArg (Polynomial.eval (RC.th b)) RC.th_spec
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_prod] at h1
    rw [h1]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
  have hθ : ∀ b, 0 ≤ RC.nuHat (RC.th b) := by
    intro b
    refine (rootPolySeries_nuHat_root_pos (P.vZ (P.zPrime ep0))
      (fun i => add_pos_of_pos_of_nonneg (P.b_pos i) (P.zPrime ep0).2) RC.nuHat
      (fun a => by rw [RC.nuHat_ext a, s8]) D.W D.isWeierstrass (RC.th b) (hroot b)).le

  let evf : Kset → (S.Ser →+* RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) :=
    fun a => Classical.choose (hK a.1 a.2)
  have hevf : ∀ a : Kset, IsRootEval S pr.c0 (RC.th a.1) (evf a) ∧
      RC.nuHat (evf a Q') = (a0 : WithTop ℝ) := fun a => Classical.choose_spec (hK a.1 a.2)

  set bad : Set S.k := {gg | c1 + gg * c2 = 0} ∪
    ⋃ a : Kset, {gg | ((N1 * a0 : ℝ) : WithTop ℝ) <
      RC.nuHat (evf a Q' ^ N1 + ψ gg * evf a D.Qt ^ N2)} with hbad
  have hbadfin : bad.Finite := by
    refine Set.Finite.union ?_ (Set.finite_iUnion fun a => ?_)
    · refine Set.Subsingleton.finite fun g1 h1 g2 h2 => mul_right_cancel₀ hc2 ?_
      simp only [Set.mem_ofPred_eq] at h1 h2
      linear_combination h1 - h2
    · refine (rootTestAux_subsingleton RC.nuHat ψ hψ _ _ _ ?_).finite
      rw [AddValuation.map_pow, (hevf a).2, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have := rootTestAux_infinite S.k
  obtain ⟨gg, hgg⟩ := hbadfin.infinite_compl.nonempty
  simp only [hbad, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or,
    not_exists, not_lt] at hgg
  obtain ⟨hgc, hgv⟩ := hgg

  set Gp : S.Ser := Q' ^ N1 + algebraMap S.k S.Ser gg * D.Qt ^ N2 with hGp
  have hGc : coeff (Finsupp.single 0 M) Gp ≠ 0 := by
    rw [hGp, map_add, ← Algebra.smul_def, coeff_smul]
    exact hgc
  obtain ⟨U, G, hU, hGW, hGdeg, hGeq⟩ := weierstrassPrep_exists pr.c0 hc0 Gp M hGc
  have hGeq' : Gp = U * rootPolySeries S pr.c0 G := hGeq
  have hub : ENNReal.ofReal (N1 * aQ) ≤ S.ubar Gp := by
    refine le_trans (le_min ?_ ?_) (S.min_ubar_le_ubar_add hw _ _)
    · calc ENNReal.ofReal (N1 * aQ) = N1 • ENNReal.ofReal aQ := by
            rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ N1 • S.ubar Q' := nsmul_le_nsmul_right hQ' N1
        _ ≤ S.ubar (Q' ^ N1) := rootTestAux_ubar_pow hw Q' N1
    · calc ENNReal.ofReal (N1 * aQ) ≤ ENNReal.ofReal (N2 * K0) := ENNReal.ofReal_le_ofReal hN2a
        _ = N2 • ENNReal.ofReal K0 := by
            rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ N2 • S.ubar D.Qt := nsmul_le_nsmul_right D.ubar_Qt N2
        _ ≤ S.ubar (D.Qt ^ N2) := rootTestAux_ubar_pow hw D.Qt N2
        _ ≤ S.ubar (algebraMap S.k S.Ser gg) + S.ubar (D.Qt ^ N2) := le_add_self
        _ ≤ S.ubar (algebraMap S.k S.Ser gg * D.Qt ^ N2) := S.ubar_add_ubar_le_ubar_mul hw _ _
  have hub' : ENNReal.ofReal (N1 * aQ) ≤ S.ubar (rootPolySeries S pr.c0 G) := by
    rw [← rootPolySeries_ubar_unit_mul S U _ hU, ← hGeq']
    exact hub
  obtain ⟨Gt, hGtm, hGtdeg, hGtred, hGtnu⟩ :=
    P.rootSetting_exists_lift (P.zPrime ep0) pr.c0 hc0 G hGW hw
  refine ⟨N1, G, Gt, hN1, hGW, hGtm, hGtdeg, hGtred, ?_, ?_, ?_, ?_⟩
  · have h1 : G.natDegree ≤ N2 * D.j0 := hGdeg.trans (Nat.mul_le_mul_left _ hm0j)
    have h2 : (G.natDegree : ℝ) ≤ N2 * D.j0 := by exact_mod_cast h1
    linarith
  · rw [hGtnu]
    exact (rootTest_toWithTop_le_iff (by positivity)).2 hub'
  · exact P.weierstrassPrep_ord_ge (P.zPrime ep0) pr.c0 hc0 G (N1 * aQ) hub'
  · intro a ha
    obtain ⟨hev, -⟩ := hevf ⟨a, ha⟩
    have hv := hgv ⟨a, ha⟩
    have e1 : evf ⟨a, ha⟩ Gp = evf ⟨a, ha⟩ Q' ^ N1 + ψ gg * evf ⟨a, ha⟩ D.Qt ^ N2 := by
      rw [hGp, map_add, map_mul, map_pow, map_pow]
      congr 2
      rw [← S.embA.commutes gg]
      exact hev.apply_embA _
    obtain ⟨uu, rfl⟩ := hU
    have hU0 : RC.nuHat (evf ⟨a, ha⟩ uu) = 0 := by
      obtain ⟨q1, hq1⟩ := hev.mem_adjoin uu
      obtain ⟨q2, hq2⟩ := hev.mem_adjoin ↑uu⁻¹
      refine rootTestAux_eq_zero_of_mul_eq_one RC.nuHat (y := evf ⟨a, ha⟩ ↑uu⁻¹) ?_ ?_ ?_
      · rw [← map_mul, Units.mul_inv, map_one]
      · rw [hq1]
        exact rootTestAux_nonneg_aeval RC.nuHat hA (hθ a) q1
      · rw [hq2]
        exact rootTestAux_nonneg_aeval RC.nuHat hA (hθ a) q2
    calc RC.nuHat (Polynomial.aeval (RC.th a) G) = RC.nuHat (evf ⟨a, ha⟩ Gp) := by
          rw [hGeq', map_mul, AddValuation.map_mul, hU0, zero_add,
            rootTestAux_ev_rootPolySeries hev]
      _ = _ := by rw [e1]
      _ ≤ _ := hv

private theorem rootTest_arith {R X Z A La j r k1 rG Kd N1 aQ a0 : ℝ} (hR : 0 < R) (hX : 0 < X)
    (hZ : 900 * X ≤ Z) (ha0 : 0 ≤ a0) (haQ : a0 < aQ) (hN1 : 1 ≤ N1) (hr0 : 0 ≤ r) (hj : 1 ≤ j)
    (hrG0 : 0 ≤ rG) (hk1 : 87 / 100 * r < k1) (hk1j : 88 / 100 * j < k1) (hk1r : k1 ≤ r)
    (hrG : rG ≤ N1 * aQ / R * (1 + 3 * (1 / 10000))) (hKd : Kd * (2 * k1 - r) = k1 * rG)
    (hLa : La + k1 * R < A + 2 * j * X) (hA : r - A / R ≤ 5 * (1 / 10000) * j)
    (hgraph : Kd * (A - k1 * R) + k1 * N1 * aQ + Z * (Kd * (A / R - k1) + k1 * N1 * aQ / R) ≤
      Kd * La + k1 * N1 * a0) : False := by
  have hk1pos : 0 < k1 := by linarith
  have hden : 85 / 100 * k1 < 2 * k1 - r := by nlinarith
  have hdenpos : 0 < 2 * k1 - r := by linarith
  have hKd0 : 0 ≤ Kd := by
    by_contra hneg
    push Not at hneg
    have : Kd * (2 * k1 - r) < 0 := mul_neg_of_neg_of_pos hneg hdenpos
    nlinarith [mul_nonneg hk1pos.le hrG0]
  have haQpos : 0 < aQ := by linarith
  set Y := N1 * aQ / R with hYdef
  have hY : 0 < Y := by positivity
  have hKdY : Kd ≤ 118 / 100 * Y := by
    have h1 : 85 / 100 * k1 * Kd ≤ Kd * (2 * k1 - r) := by nlinarith
    have h2 : k1 * rG ≤ k1 * (Y * (1 + 3 * (1 / 10000))) :=
      mul_le_mul_of_nonneg_left hrG hk1pos.le
    have h3 : 85 / 100 * k1 * Kd ≤ k1 * (Y * (1 + 3 * (1 / 10000))) := by linarith
    have h4 : k1 * (85 / 100 * Kd) ≤ k1 * (Y * (1 + 3 * (1 / 10000))) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hk1pos
    linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hAR : -(5 * (1 / 10000) * j) ≤ A / R - k1 := by linarith
  have e1 : Kd * (La - 2 * j * X) ≤ Kd * (A - k1 * R) :=
    mul_le_mul_of_nonneg_left (by linarith) hKd0
  have e2 : Z * (Kd * (-(5 * (1 / 10000) * j))) ≤ Z * (Kd * (A / R - k1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAR hKd0) hZ0
  have e3 : k1 * N1 * aQ / R = k1 * Y := by rw [hYdef]; ring
  have e4 : 0 < k1 * N1 * (aQ - a0) := by
    have : 0 < aQ - a0 := by linarith
    positivity
  have key : Z * (k1 * Y) < j * Kd * (2 * X + 5 * (1 / 10000) * Z) := by
    nlinarith
  have hjk : j ≤ 114 / 100 * k1 := by linarith
  have hj0 : 0 ≤ j := by linarith
  have e5 : j * Kd ≤ 114 / 100 * k1 * (118 / 100 * Y) :=
    mul_le_mul hjk hKdY hKd0 (by positivity)
  have e6 : j * Kd * (2 * X + 5 * (1 / 10000) * Z) ≤
      114 / 100 * k1 * (118 / 100 * Y) * (2 * X + 5 * (1 / 10000) * Z) :=
    mul_le_mul_of_nonneg_right e5 (by positivity)
  have e7 : (k1 * Y) * Z < (k1 * Y) * (114 / 100 * (118 / 100) * (2 * X + 5 * (1 / 10000) * Z)) := by
    nlinarith
  have e8 := lt_of_mul_lt_mul_left e7 (by positivity)
  nlinarith

private theorem rootTest_sum_pairs {r : ℕ} (g : Fin r → Fin r → ℝ) (hg : ∀ a, g a a = 0) :
    ∑ a, ∑ b, (if a < b then g a b + g b a else 0) = ∑ a, ∑ b, g a b := by
  have h1 : ∀ a b : Fin r, (if a < b then g a b + g b a else 0) =
      (if a < b then g a b else 0) + (if a < b then g b a else 0) := fun a b => by
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ a, ∑ b, (if a < b then g b a else 0) = ∑ a, ∑ b, (if b < a then g a b else 0) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [hab, hab.not_gt]
  · simp [hg]
  · simp [hab, hab.not_gt]

private theorem rootTest_sum_cross {r : ℕ} (P : Fin r → Prop) [DecidablePred P] (v : Fin r → ℝ) :
    ∑ a, ∑ b, (if P a ∧ ¬ P b then v b else 0) =
      ((Finset.univ.filter P).card : ℝ) * ∑ b ∈ Finset.univ.filter (fun b => ¬ P b), v b := by
  have h1 : ∀ a, ∑ b, (if P a ∧ ¬ P b then v b else 0) =
      if P a then ∑ b ∈ Finset.univ.filter (fun b => ¬ P b), v b else 0 := fun a => by
    by_cases ha : P a
    · simp only [ha, true_and, if_true]
      rw [Finset.sum_filter]
    · simp [ha]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem RootCluster.rootTest_false (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a1 : Fin D.W.natDegree) (ha1 : a1 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0)
    (hR : ((S.maxWeight : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a1 - algebraMap _ _ c))
    (a0 aQ : ℝ) (ha0 : 0 ≤ a0) (haQ : a0 < aQ) (N1 : ℕ) (hN1 : 1 ≤ N1)
    (G : Polynomial (MvPowerSeries (Fin (n + 1)) S.k))
    (Gt : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)))
    (hGt : Gt.Monic) (hGdeg : Gt.natDegree = G.natDegree)
    (hGred : (P.rootSetting (P.zPrime ep0) pr.c0).redPoly Gt = G)
    (hGr : (G.natDegree : ℝ) ≤ N1 * aQ / S.maxWeight * (1 + 3 * gaugeDelta))
    (hGnu : ((N1 * aQ : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).nuKO Gt)
    (hGord : ((N1 * aQ / S.maxWeight : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).Ord G)
    (hGval : ∀ a, ((S.maxWeight : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a - algebraMap _ _ c) →
      RC.nuHat (Polynomial.aeval (RC.th a) G) ≤ ((N1 * a0 : ℝ) : WithTop ℝ)) :
    False := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.numbers
  obtain ⟨cb1, cb2, cb3⟩ := RC.card_bounds h
  obtain ⟨-, -, -, -, q5, -, -⟩ := D.profile h RC.nuHat RC.nuHat_ext RC.th RC.th_spec
  obtain ⟨-, -, sR, sZ, -, -, -, -, -⟩ := P.rootSetting_spec (P.zPrime ep0) pr.c0
  obtain ⟨Wt, hWm, hWdeg, hWred, hWnu⟩ := P.rootSetting_exists_lift (P.zPrime ep0) pr.c0
    pr.constantCoeff_c0 D.W D.isWeierstrass h.weights_pos
  have hZ : ((P.zPrime ep0 : ℝ≥0) : ℝ) = P.Z0 - ep0 := Real.coe_toNNReal _ (by linarith)
  have hR0 : 0 < S.maxWeight := by linarith
  have hdel : gaugeDelta = 1 / 10000 := rfl

  have hultra : ∀ x y : RootClosure (MvPowerSeries (Fin (n + 1)) S.k),
      RC.nuHat x < RC.nuHat y → RC.nuHat (x - y) = RC.nuHat x := by
    intro x y hxy
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      have h1 := AddValuation.map_add RC.nuHat (x - y) y
      rw [sub_add_cancel] at h1
      exact absurd (lt_of_lt_of_le (lt_min hlt hxy) h1) (lt_irrefl _)
    · have h1 := AddValuation.map_sub RC.nuHat x y
      rwa [min_eq_left hxy.le] at h1
  have hnear : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a1) := by
    have := RC.Kl_sub ha1
    simp only [nearRoots, Finset.mem_filter] at this
    exact this.2
  have hcval : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      RC.nuHat (algebraMap _ (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) c) := by
    have h1 : algebraMap _ (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) c =
        RC.th a1 - (RC.th a1 - algebraMap _ _ c) := by ring
    rw [h1]
    refine lt_of_lt_of_le ?_ (AddValuation.map_sub _ _ _)
    refine lt_min hnear (lt_trans ?_ hR)
    exact WithTop.coe_lt_coe.2 (by linarith)
  obtain ⟨s, hs⟩ : ∃ s : Fin D.W.natDegree → WithTop ℝ,
      ∀ a, s a = RC.nuHat (RC.th a - algebraMap _ _ c) := ⟨_, fun _ => rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ Pr : Fin D.W.natDegree → Prop,
      ∀ a, Pr a ↔ ((S.maxWeight : ℝ) : WithTop ℝ) < s a := ⟨_, fun _ => Iff.rfl⟩
  have hKlP : ∀ a ∈ RC.Kl, Pr a := by
    intro a ha
    have h1 : RC.th a - algebraMap _ _ c = (RC.th a - RC.th a1) + (RC.th a1 - algebraMap _ _ c) := by
      ring
    rw [hPr, hs, h1]
    refine lt_of_lt_of_le ?_ (AddValuation.map_add _ _ _)
    refine lt_min (lt_of_lt_of_le ?_ (RC.Kl_close a ha a1 ha1)) hR
    exact WithTop.coe_lt_coe.2 cb3
  have hnotP : ∀ a, ¬ Pr a → s a ≤ ((S.maxWeight : ℝ) : WithTop ℝ) := fun a ha => by
    rw [hPr, not_lt] at ha
    exact ha
  have hne : ∀ a, ¬ Pr a → s a ≠ ⊤ := fun a ha h' => by
    have := hnotP a ha
    rw [h'] at this
    exact absurd this (by simp)
  obtain ⟨sv, hsvdef⟩ : ∃ sv : Fin D.W.natDegree → ℝ,
      ∀ a, sv a = if hs' : s a = ⊤ then 0 else (s a).untop hs' := ⟨_, fun _ => rfl⟩
  have hsv : ∀ a, ¬ Pr a → (sv a : WithTop ℝ) = s a := by
    intro a ha
    rw [hsvdef, dif_neg (hne a ha), WithTop.coe_untop]
  have hsvR : ∀ a, ¬ Pr a → sv a ≤ S.maxWeight := fun a ha => by
    have h1 := hnotP a ha
    rw [← hsv a ha] at h1
    exact_mod_cast h1

  have hper : ∀ a, (((if Pr a then S.maxWeight else sv a : ℝ)) : WithTop ℝ) ≤
      min (RC.nuHat (RC.th a)) ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) +
        ((100 * sc.Xs : ℝ) : WithTop ℝ) := by
    intro a
    by_cases hta : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) ≤ RC.nuHat (RC.th a)
    · rw [min_eq_right hta, ← WithTop.coe_add]
      refine WithTop.coe_le_coe.2 ?_
      split_ifs with hPa
      · linarith
      · have := hsvR a hPa; linarith
    · push Not at hta
      have hlt : RC.nuHat (RC.th a) < RC.nuHat (algebraMap _ _ c) := lt_trans hta hcval
      have hsa : s a = RC.nuHat (RC.th a) := by rw [hs]; exact hultra _ _ hlt
      have hPa : ¬ Pr a := by
        rw [hPr, not_lt, hsa]
        exact le_trans hta.le (WithTop.coe_le_coe.2 (by linarith))
      rw [if_neg hPa, hsv a hPa, hsa, min_eq_left hta.le]
      exact le_add_of_nonneg_right (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 100 * sc.Xs))
  have hsumle : ((∑ a, (if Pr a then S.maxWeight else sv a) : ℝ) : WithTop ℝ) ≤
      rootProfile RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs) +
        ((100 * D.W.natDegree * sc.Xs : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_sum]
    refine (Finset.sum_le_sum fun a _ => hper a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, rootProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
    congr 2
    ring
  have hsumlt := WithTop.coe_lt_coe.1 (lt_of_le_of_lt hsumle q5)
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul] at hsumlt
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = (Finset.univ.filter Pr).card := ⟨_, rfl⟩
  obtain ⟨La, hLa⟩ : ∃ La, La = ∑ a ∈ Finset.univ.filter (fun a => ¬ Pr a), sv a := ⟨_, rfl⟩
  rw [← hk1, ← hLa] at hsumlt

  have hKlk1 : RC.Kl.card ≤ k1 := by
    rw [hk1]
    exact Finset.card_le_card fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, hKlP a ha⟩
  have hk1r : k1 ≤ D.W.natDegree := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin D.W.natDegree)) Pr
    rwa [Finset.card_univ, Fintype.card_fin, ← hk1] at this
  have hcompl : (Finset.univ.filter (fun a => ¬ Pr a)).card = D.W.natDegree - k1 := by
    have h1 : Finset.univ.filter (fun a => ¬ Pr a) = (Finset.univ.filter Pr)ᶜ := by
      ext a
      simp
    rw [h1, Finset.card_compl, Fintype.card_fin, ← hk1]
  have hcomplQ : ((Finset.univ.filter (fun a => ¬ Pr a)).card : ℚ) = D.W.natDegree - k1 := by
    rw [hcompl, Nat.cast_sub hk1r]
  have hk1R : (87 / 100 : ℝ) * D.W.natDegree < k1 := lt_of_lt_of_le cb1 (by exact_mod_cast hKlk1)
  have hk1j : (88 / 100 : ℝ) * ((D.N * D.j0 : ℕ) : ℝ) < k1 :=
    lt_of_lt_of_le cb2 (by exact_mod_cast hKlk1)
  have h2k : (D.W.natDegree : ℚ) < 2 * k1 := by
    have h1 : (D.W.natDegree : ℝ) < 2 * k1 := by
      have := (Nat.cast_nonneg D.W.natDegree : (0 : ℝ) ≤ D.W.natDegree)
      nlinarith
    exact_mod_cast h1

  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (G.natDegree : ℚ) / (2 * k1 - D.W.natDegree) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hqid : q * (2 * k1 - D.W.natDegree) = G.natDegree := by
    have hne' : (2 * (k1 : ℚ) - D.W.natDegree) ≠ 0 := by linarith
    rw [hq, div_mul_cancel₀ _ hne']
  obtain ⟨om, hom⟩ : ∃ om : Fin D.W.natDegree → Fin D.W.natDegree → ℚ, ∀ a b,
      om a b = if (Pr a ∧ ¬ Pr b) ∨ (¬ Pr a ∧ Pr b) then q else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu : Fin D.W.natDegree → ℚ, ∀ a, mu a = if Pr a then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hom_symm : ∀ a b, om a b = om b a := by
    intro a b
    rw [hom, hom]
    by_cases ha : Pr a <;> by_cases hb : Pr b <;> simp [ha, hb]
  have hom_nonneg : ∀ a b, 0 ≤ om a b := by
    intro a b
    rw [hom]
    split_ifs <;> linarith
  have hmu_nonneg : ∀ a, 0 ≤ mu a := by
    intro a
    rw [hmu]
    split_ifs <;> norm_num
  have hsum_om : ∀ a, ∑ b, om a b = if Pr a then ((D.W.natDegree : ℚ) - k1) * q else k1 * q := by
    intro a
    simp_rw [hom]
    by_cases ha : Pr a
    · simp only [ha, true_and, not_true_eq_false, false_and, or_false, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcomplQ]
    · simp only [ha, false_and, false_or, not_false_eq_true, true_and, if_false]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hk1]
  have hKd : ∀ a, (∑ b ∈ Finset.univ.erase a, om a b) + mu a * G.natDegree ≤ (k1 : ℚ) * q := by
    intro a
    have hle : ∑ b ∈ Finset.univ.erase a, om a b ≤ ∑ b, om a b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun b _ _ => hom_nonneg a b)
    have h1 := hsum_om a
    have h2 := hmu a
    by_cases ha : Pr a
    · simp only [ha, if_true] at h1 h2
      rw [h2, one_mul]
      linarith
    · simp only [ha, if_false] at h1 h2
      rw [h2, zero_mul, add_zero]
      linarith
  obtain ⟨T, hTdef⟩ : ∃ T : Fin D.W.natDegree → Fin D.W.natDegree → ℝ,
      ∀ a b, T a b = if Pr a then sv b else sv a := ⟨_, fun _ _ => rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Fin D.W.natDegree → ℝ, ∀ a, U a = N1 * a0 := ⟨_, fun _ => rfl⟩
  have hT : ∀ a b, a < b → 0 < om a b →
      RC.nuHat (RC.th a - RC.th b) ≤ ((T a b : ℝ) : WithTop ℝ) := by
    intro a b _ hpos
    have e : RC.th a - RC.th b = (RC.th a - algebraMap _ _ c) - (RC.th b - algebraMap _ _ c) := by
      ring
    rw [hom] at hpos
    split_ifs at hpos with hcond
    · rcases hcond with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hlt : s b < s a := lt_of_le_of_lt (hnotP b hb) ((hPr a).1 ha)
        rw [hTdef, if_pos ha, hsv b hb, hs, e, AddValuation.map_sub_swap]
        rw [hs, hs] at hlt
        rw [hultra _ _ hlt]
      · have hlt : s a < s b := lt_of_le_of_lt (hnotP a ha) ((hPr b).1 hb)
        rw [hTdef, if_neg ha, hsv a ha, hs, e]
        rw [hs, hs] at hlt
        rw [hultra _ _ hlt]
    · exact absurd hpos (lt_irrefl _)
  have hU : ∀ a, 0 < mu a → RC.nuHat (Polynomial.aeval (RC.th a)
      ((P.rootSetting (P.zPrime ep0) pr.c0).redPoly Gt)) ≤ ((U a : ℝ) : WithTop ℝ) := by
    intro a hpos
    rw [hmu] at hpos
    split_ifs at hpos with ha
    · rw [hGred, hUdef]
      exact hGval a (by rw [← hs]; exact (hPr a).1 ha)
    · exact absurd hpos (lt_irrefl _)
  have hA0 : 0 ≤ D.a := by
    have h1 := D.a_ge
    rw [hdel] at h1
    have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.N_pos
    have hj : (1 : ℝ) ≤ D.j0 := by exact_mod_cast D.j0_pos
    have h2 : 0 < D.a / S.maxWeight := by nlinarith
    exact ((div_pos_iff_of_pos_right hR0).1 h2).le
  have haW : ((D.a : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).nuKO Wt := by
    rw [hWnu]
    have := centreValuation_toWithTop_monotone D.ubar_W
    rwa [ENNReal.ofReal_eq_coe_nnreal hA0, centreValuation_toWithTop_coe] at this
  have hgr := (P.rootSetting (P.zPrime ep0) pr.c0).graph_lower_bound Wt Gt hWm hGt hWdeg hGdeg
    RC.th (by rw [hWred]; exact RC.th_spec) RC.nuHat RC.nuHat_ext D.a (N1 * aQ)
    (D.a / S.maxWeight) (N1 * aQ / S.maxWeight) haW hGnu (by rw [hWred]; exact D.Ord_ge)
    (by rw [hGred]; exact hGord) om hom_symm hom_nonneg mu hmu_nonneg ((k1 : ℚ) * q)
    (by positivity) hKd T U hT hU
  rw [sR, sZ, hZ] at hgr
  have hmuR : ∑ a, ((mu a : ℚ) : ℝ) = k1 := by
    have h1 : ∀ a, ((mu a : ℚ) : ℝ) = if Pr a then 1 else 0 := fun a => by
      rw [hmu]; split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_boole, ← hk1]
  have hOm : ∑ a, ∑ b, (if a < b then ((om a b : ℚ) : ℝ) else 0) =
      k1 * ((D.W.natDegree - k1) * q) := by
    have hpt : ∀ a b, ((om a b : ℚ) : ℝ) = (if Pr a ∧ ¬ Pr b then (q : ℝ) else 0) +
        (if Pr b ∧ ¬ Pr a then (q : ℝ) else 0) := by
      intro a b
      rw [hom]
      by_cases ha : Pr a <;> by_cases hb : Pr b <;> simp [ha, hb]
    simp_rw [hpt]
    have h1 := rootTest_sum_pairs (fun a b => if Pr a ∧ ¬ Pr b then (q : ℝ) else 0)
      (fun a => by simp)
    rw [h1, rootTest_sum_cross Pr (fun _ => (q : ℝ)), Finset.sum_const, nsmul_eq_mul, hcompl,
      ← hk1, Nat.cast_sub hk1r]
  have hRHS1 : ∑ a, ∑ b, (if a < b then ((om a b : ℚ) : ℝ) * T a b else 0) = k1 * (q * La) := by
    have hpt : ∀ a b, ((om a b : ℚ) : ℝ) * T a b = (if Pr a ∧ ¬ Pr b then (q : ℝ) * sv b else 0) +
        (if Pr b ∧ ¬ Pr a then (q : ℝ) * sv a else 0) := by
      intro a b
      rw [hom, hTdef]
      by_cases ha : Pr a <;> by_cases hb : Pr b <;> simp [ha, hb]
    simp_rw [hpt]
    have h1 := rootTest_sum_pairs (fun a b => if Pr a ∧ ¬ Pr b then (q : ℝ) * sv b else 0)
      (fun a => by simp)
    rw [h1, rootTest_sum_cross Pr (fun b => (q : ℝ) * sv b), ← Finset.mul_sum, ← hLa, ← hk1]
  have hRHS2 : ∑ a, ((mu a : ℚ) : ℝ) * U a = k1 * (N1 * a0) := by
    simp_rw [hUdef]
    rw [← Finset.sum_mul, hmuR]
  rw [hOm, hmuR, hRHS1, hRHS2] at hgr
  push_cast at hgr
  have hqR : (q : ℝ) * (2 * k1 - D.W.natDegree) = G.natDegree := by
    have h1 : ((q * (2 * k1 - D.W.natDegree) : ℚ) : ℝ) = ((G.natDegree : ℚ) : ℝ) := by rw [hqid]
    push_cast at h1
    exact h1
  have hKdR : ((k1 : ℝ) * q) * (2 * k1 - D.W.natDegree) = k1 * G.natDegree := by
    rw [mul_assoc, hqR]
  have hj : (1 : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) := by
    have : 1 ≤ D.N * D.j0 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.1 D.N_pos) (Nat.one_le_iff_ne_zero.1 D.j0_pos))
    exact_mod_cast this
  have hsub := D.natDegree_sub_le
  rw [hdel] at hsub hGr
  have hsub' : (D.W.natDegree : ℝ) - D.a / S.maxWeight ≤ 5 * (1 / 10000) * ((D.N * D.j0 : ℕ) : ℝ) := by
    push_cast
    exact hsub
  refine rootTest_arith (R := S.maxWeight) (X := sc.Xs) (Z := P.Z0 - ep0) (A := D.a) (La := La)
    (j := ((D.N * D.j0 : ℕ) : ℝ)) (r := D.W.natDegree) (k1 := k1) (rG := G.natDegree)
    (Kd := k1 * q) (N1 := N1) (aQ := aQ) (a0 := a0) hR0 n5 n2 ha0 haQ (by exact_mod_cast hN1)
    (Nat.cast_nonneg _) hj (Nat.cast_nonneg _) hk1R hk1j (by exact_mod_cast hk1r) hGr hKdR
    (by linarith) hsub' ?_
  linear_combination hgr

end ProjectedData

end LimitLemma

end LargeCharacteristic
