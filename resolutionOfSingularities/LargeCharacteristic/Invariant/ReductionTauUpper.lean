import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.LimitLemma.InseparableUpper
import LargeCharacteristic.LimitLemma.TauLemma
import LargeCharacteristic.LimitLemma.RootSplit

noncomputable section

namespace LargeCharacteristic

open LimitLemma MonicSystem

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem reductionTauUpper_weightPart {k : Type*} [Field k] {m : ℕ} (om : Fin m → ℝ) (t : ℝ)
    (A1 : MvPolynomial (Fin m) k) (q : ℕ) (hq : q ≠ 0)
    (hA1w : ∀ d ∈ A1.support, exponentWeight om d = (q : ℝ) * t) :
    tauDerivation_weightPart om t ((q : ℝ) * t)
        (Polynomial.X ^ q - Polynomial.C (A1 : MvPowerSeries (Fin m) k)) =
      (Polynomial.X ^ q - Polynomial.C A1 : Polynomial (MvPolynomial (Fin m) k)).map
        MvPolynomial.coeToMvPowerSeries.ringHom := by
  classical
  ext j β
  rw [ProjectedData.centreLemma_weightPart_coeff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [if_neg (Ne.symm hq), if_true, zero_sub, map_neg, MvPolynomial.coeff_coe,
      Nat.cast_zero, zero_mul, add_zero]
    rw [MvPolynomial.coeff_neg]
    split_ifs with hw
    · rfl
    · by_cases hc : MvPolynomial.coeff β A1 = 0
      · rw [hc, neg_zero]
      · exact absurd (hA1w β (MvPolynomial.mem_support_iff.2 hc)) hw
  · by_cases hjq : j = q
    · subst hjq
      simp only [if_true, if_neg hj0, sub_zero, MvPolynomial.coe_one]
      split_ifs with hw
      · rfl
      · rw [MvPowerSeries.coeff_one, if_neg]
        rintro rfl
        apply hw
        simp [exponentWeight]
    · simp only [if_neg hjq, if_neg hj0, sub_zero, map_zero, ite_self, MvPolynomial.coe_zero]

theorem reductionTauUpper_dPh {k : Type*} [Field k] {m : ℕ} {om : Fin m → ℝ}
    (Dt : TauDerivation k (Fin m) om) (A1 dA1 : MvPolynomial (Fin m) k) (q : ℕ) (hq : q ≠ 0)
    (hdA1 : (dA1 : MvPowerSeries (Fin m) k) = PowerSeries.coeff 1 (Dt.tr (A1 : MvPowerSeries (Fin m) k)))
    (j : ℕ) :
    (((-Polynomial.C dA1 : Polynomial (MvPolynomial (Fin m) k)).coeff j : MvPolynomial (Fin m) k) :
      MvPowerSeries (Fin m) k) =
      PowerSeries.coeff 1 (Dt.tr (((Polynomial.X ^ q - Polynomial.C A1 :
        Polynomial (MvPolynomial (Fin m) k)).coeff j : MvPolynomial (Fin m) k) :
          MvPowerSeries (Fin m) k)) := by
  simp only [Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  rcases eq_or_ne j 0 with rfl | hj0
  · have e1 : ((-dA1 : MvPolynomial (Fin m) k) : MvPowerSeries (Fin m) k) = -(dA1 : MvPowerSeries (Fin m) k) :=
      map_neg MvPolynomial.coeToMvPowerSeries.ringHom dA1
    have e2 : ((-A1 : MvPolynomial (Fin m) k) : MvPowerSeries (Fin m) k) = -(A1 : MvPowerSeries (Fin m) k) :=
      map_neg MvPolynomial.coeToMvPowerSeries.ringHom A1
    simp only [if_true, if_neg (Ne.symm hq), zero_sub]
    rw [e1, e2, map_neg, map_neg, hdA1]
  · by_cases hjq : j = q
    · simp only [hjq, if_true, if_neg hq, sub_zero, neg_zero, MvPolynomial.coe_zero,
        MvPolynomial.coe_one, map_one, PowerSeries.coeff_one, if_neg (one_ne_zero)]
    · simp only [if_neg hjq, if_neg hj0, sub_zero, neg_zero, MvPolynomial.coe_zero, map_zero]

theorem reductionTauUpper_bound (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k)
    (hV : S.Dominates V) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser)
    (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (e : ℕ) (he : F.deg ≤ p ^ e)
    (hlift : ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reductionConst_isIntegral S F c hadm i)
        (reductionConst_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a))
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s)
    (e' : ℕ) (he' : 1 ≤ e') (hq : p ^ e' ∣ F.deg) (A₁ : MvPolynomial (Fin (m + 1)) S.k)
    (hA₁w : ∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e' : ℕ) : ℝ) * ts)
    (hA₁p : ∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
      h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁)
    (hwp : tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
        ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
      (Polynomial.X ^ (p ^ e') - Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^ (F.deg / p ^ e'))
    (hA₁ν : ((((p ^ e' : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
      ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e') -
        algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))))
    (Dt : TauDerivation S.k (Fin (m + 1)) (fun s => V.w s + Z)) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (hdA : PowerSeries.coeff 1 (Dt.tr (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ≠ 0)
    (th : Fin F.deg → RootClosure S.Ser)
    (hth : (Polynomial.taylor a ((F.f i).map S.red)).map (algebraMap S.Ser (RootClosure S.Ser)) =
      ∏ b, (Polynomial.X - Polynomial.C (th b)))
    (b₀ : Fin F.deg) (hb₀ : th b₀ = θ - algebraMap S.Ser (RootClosure S.Ser) a)
    (A' : Subalgebra S.Ser (RootClosure S.Ser)) (hA' : A' = Algebra.adjoin S.Ser (Set.range th))
    (E : IntermediateField (FractionRing S.Ser) (RootClosure S.Ser))
    (hE : E = IntermediateField.adjoin (FractionRing S.Ser) (Set.range th))
    (Vt : RealValuation (RootClosure (PowerSeries A')))
    (hVt : ∀ (G : PowerSeries A') (r : ℝ),
      (r : WithTop ℝ) ≤ Vt (algebraMap (PowerSeries A') _ G) ↔
        ∀ l : ℕ, ((r - l * (Dt.shift + (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ))) : ℝ) :
          WithTop ℝ) ≤ ν ((PowerSeries.coeff l G : A') : RootClosure S.Ser))
    (ψ : E →+* RootClosure (PowerSeries A'))
    (hψ1 : ∀ g : S.Ser, ψ (algebraMap S.Ser E g) =
      algebraMap (PowerSeries A') _ (PowerSeries.map (algebraMap S.Ser A') (Dt.conj φ g)))
    (hψ2 : ∀ u : E, Vt (ψ u) = ν u)
    (hψ3 : ∀ b, ∃ u : E, (u : RootClosure S.Ser) = th b ∧
      ((Polynomial.taylor a ((F.f i).map S.red)).map
        ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
          ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ)))).eval (ψ u) = 0)
    (hthb : ∀ b, (ts : WithTop ℝ) ≤ ν (th b)) :
    Vt (Polynomial.eval
        (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))
          (PowerSeries.C (⟨th b₀, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b₀)⟩ : A')))
        ((Polynomial.taylor a ((F.f i).map S.red)).map
          ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
            ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ))))) ≤
      (((F.deg : ℝ) * ts + ((F.deg / p ^ e' : ℕ) : ℝ) *
        (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) : ℝ) : WithTop ℝ)  := by
  classical
  set C := reductionShift V Z hZ with hCdef
  have hCw : ∀ s, 0 < C.w s := fun s => by
    show 0 < V.w s + Z
    linarith [(hVw s).1]
  have hφC : ∀ s, φ (C.Y s) = MvPowerSeries.X s := hφ
  have hνC : ∀ g, ν (algebraMap S.Ser (RootClosure S.Ser) g) = centreValuation C g := hν
  have hth' : ν (th b₀) = ts := by rw [hb₀, hθa]
  have hint : IsIntegral S.Ser (th b₀) := by
    rw [hb₀]
    refine IsIntegral.sub ?_ isIntegral_algebraMap
    refine ⟨(F.f i).map S.red, (F.monic i).map _, ?_⟩
    have h1 := (Polynomial.mem_roots'.1 hθ).2
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at h1
  obtain ⟨Ga, _, _, ev, hev_inj, hev⟩ :=
    tauDerivation_exists_ev C hCw φ hφC ν hνC (th b₀) hint ts hts0 hth'
  have hgauss : rootGaussValue (centreValuation C) 0 ts (Polynomial.taylor a ((F.f i).map S.red)) =
      ((F.deg : ℝ) * ts : ℝ) := by
    have h1 := rootGaussValue_map (algebraMap S.Ser (RootClosure S.Ser)) (centreValuation C) ν hνC
      0 ts (Polynomial.taylor a ((F.f i).map S.red))
    rw [map_zero, hth, rootGaussValue_prod_X_sub_C] at h1
    rw [← h1]
    have h2 : ∀ b, min (ν (th b - 0)) ((ts : ℝ) : WithTop ℝ) = ((ts : ℝ) : WithTop ℝ) := fun b => by
      rw [sub_zero]
      exact min_eq_right (hthb b)
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  obtain ⟨dA1, hdA1⟩ := ProjectedData.insepUpper_coeff_one_polynomial hCw Dt A₁
  set q := p ^ e' with hq_def
  set Ph : Polynomial (MvPolynomial (Fin (m + 1)) S.k) :=
    Polynomial.X ^ q - Polynomial.C A₁ with hPh
  set dPh : Polynomial (MvPolynomial (Fin (m + 1)) S.k) := - Polynomial.C dA1 with hdPh_def
  have hin : (Ph ^ (F.deg / q) * 1).map MvPolynomial.coeToMvPowerSeries.ringHom =
      tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
        ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) := by
    rw [hwp]
    simp only [hPh, mul_one, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  have hdPh : ∀ j, ((dPh.coeff j : MvPolynomial (Fin (m + 1)) S.k) :
      MvPowerSeries (Fin (m + 1)) S.k) =
      PowerSeries.coeff 1 (Dt.tr (Ph.coeff j : MvPowerSeries (Fin (m + 1)) S.k)) := by
    intro j
    exact reductionTauUpper_dPh Dt A₁ dA1 q (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hdA1 j
  have hPh0 : ev Ph = 0 := by
    have hq0 : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    set Pl : Polynomial S.Ser := Polynomial.X ^ q -
      Polynomial.C (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) with hPl
    have hmap : Pl.map φ.toRingHom = Polynomial.X ^ q -
        Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k) := by
      simp only [hPl, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      congr 2
      exact φ.apply_symm_apply _
    have hwPl : Ph.map MvPolynomial.coeToMvPowerSeries.ringHom =
        tauDerivation_weightPart (fun s => V.w s + Z) ts ((q : ℝ) * ts) (Pl.map φ.toRingHom) := by
      rw [hmap, reductionTauUpper_weightPart _ ts A₁ q hq0 (by
        intro d hd
        have := hA₁w d hd
        rw [this])]
    have hgPl : (((q : ℝ) * ts : ℝ) : WithTop ℝ) ≤ rootGaussValue (centreValuation C) 0 ts Pl := by
      rw [le_rootGaussValue_iff]
      intro j
      have hcomp : Pl.comp (Polynomial.X + Polynomial.C 0) = Pl := by
        rw [map_zero, add_zero, Polynomial.comp_X]
      rw [hcomp]
      simp only [hPl, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [if_neg (Ne.symm hq0), if_true, zero_sub, AddValuation.map_neg, Nat.cast_zero,
          zero_mul, sub_zero]
        refine rootSplit_le_of_weight C hφC fun e he => ?_
        rw [φ.apply_symm_apply, MvPolynomial.coeff_coe] at he
        have := hA₁w e (MvPolynomial.mem_support_iff.2 he)
        show ((q : ℕ) : ℝ) * ts ≤ exponentWeight (fun s => V.w s + Z) e
        rw [this]
      · by_cases hjq : j = q
        · subst hjq
          simp only [if_true, if_neg hj0, sub_zero, AddValuation.map_one, sub_self]
          exact le_rfl
        · simp only [if_neg hjq, if_neg hj0, sub_zero, AddValuation.map_zero]
          exact le_top
    obtain ⟨-, hiff⟩ := hev Pl ((q : ℝ) * ts) Ph hgPl hwPl
    by_contra hne
    have heq := hiff.2 hne
    have hval : Polynomial.aeval (th b₀) Pl = (θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ q -
        algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) := by
      rw [hPl, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hb₀]
    rw [hval] at heq
    have hlt := hA₁ν
    rw [heq] at hlt
    push_cast at hlt
    exact lt_irrefl _ hlt
  have hdPh0 : ev dPh ≠ 0 := by
    intro h0
    have h1 : ev (Polynomial.C dA1) = 0 := by
      rw [hdPh_def, map_neg, neg_eq_zero] at h0
      exact h0
    have hd0 : dA1 = 0 := hev_inj (by rw [RingHom.comp_apply, h1, RingHom.comp_apply, map_zero, map_zero])
    apply hdA
    rw [← hdA1, hd0, MvPolynomial.coe_zero]
  have hPs : ev 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hT4 := tauDerivation_nuHat_coeff_eq C hCw Dt φ hφC ν hνC (th b₀) ts hts0 Ga ev hev_inj hev
    (Polynomial.taylor a ((F.f i).map S.red)) ((F.deg : ℝ) * ts) hgauss Ph 1 dPh (F.deg / q)
    hin hdPh hPh0 hdPh0 hPs
  set G : PowerSeries A' := ((Polynomial.taylor a ((F.f i).map S.red)).map
    ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ))).eval
      (PowerSeries.C (⟨th b₀, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b₀)⟩ : A')) with hG_def
  have hG : algebraMap (PowerSeries A') (RootClosure (PowerSeries A')) G = Polynomial.eval
      (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))
        (PowerSeries.C (⟨th b₀, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b₀)⟩ : A')))
      ((Polynomial.taylor a ((F.f i).map S.red)).map
        ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
          ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ)))) := by
    simp only [hG_def, Polynomial.eval_map, Polynomial.hom_eval₂]
  have hcoeff : ((PowerSeries.coeff (F.deg / q) G : A') : RootClosure S.Ser) =
      ∑ j ∈ (Polynomial.taylor a ((F.f i).map S.red)).support,
        algebraMap S.Ser (RootClosure S.Ser)
          (PowerSeries.coeff (F.deg / q) (Dt.conj φ ((Polynomial.taylor a ((F.f i).map S.red)).coeff j))) *
          th b₀ ^ j := by
    rw [hG_def, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
    simp only [← map_pow, PowerSeries.coeff_mul_C, RingHom.comp_apply, PowerSeries.coeff_map,
      AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap]
  rw [← hG]
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, (F.deg : ℝ) * ts + ((F.deg / p ^ e' : ℕ) : ℝ) *
      (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) < s ∧
      (s : WithTop ℝ) ≤ Vt (algebraMap (PowerSeries A') _ G) := by
    by_cases htop : Vt (algebraMap (PowerSeries A') _ G) = ⊤
    · exact ⟨(F.deg : ℝ) * ts + ((F.deg / p ^ e' : ℕ) : ℝ) *
        (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) + 1, by linarith only,
        by rw [htop]; exact le_top⟩
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 htop
      rw [← hv] at hlt ⊢
      exact ⟨v, WithTop.coe_lt_coe.1 hlt, le_rfl⟩
  have hl := (hVt G s).1 hs2 (F.deg / q)
  rw [hcoeff] at hl
  have hl' := WithTop.coe_le_coe.1 (hl.trans_eq hT4)
  linarith only [hs1, hl']

end LargeCharacteristic

end
