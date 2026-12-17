import LargeCharacteristic.LimitLemma.InseparableRoots

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace LimitLemma

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

theorem insepUpper_coeff_one_polynomial {k : Type*} [Field k] {m : ℕ} {om : Fin m → ℝ}
    (hom : ∀ i, 0 < om i) (Dt : TauDerivation k (Fin m) om) (f : MvPolynomial (Fin m) k) :
    ∃ f' : MvPolynomial (Fin m) k,
      (f' : MvPowerSeries (Fin m) k) = PowerSeries.coeff 1 (Dt.tr (f : MvPowerSeries (Fin m) k)) := by
  classical
  set g := PowerSeries.coeff 1 (Dt.tr (f : MvPowerSeries (Fin m) k)) with hg
  set M : ℝ := ∑ β ∈ f.support, |exponentWeight om β| with hM
  have hsupp : {β : Fin m →₀ ℕ | MvPowerSeries.coeff β g ≠ 0} ⊆
      {β : Fin m →₀ ℕ | exponentWeight om β ≤ M} := by
    intro β hβ
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_contra hlt
    push Not at hlt
    apply hβ
    refine Dt.coeff_tr_eq_zero 1 _ β fun β' hβ' => ?_
    rw [MvPolynomial.coeff_coe]
    by_contra hne
    have hmem : β' ∈ f.support := MvPolynomial.mem_support_iff.2 hne
    have h1 : exponentWeight om β' ≤ M :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |exponentWeight om b|)
        (fun b _ => abs_nonneg _) hmem)
    have h2 := Dt.shift_nonneg
    push_cast at hβ'
    linarith
  have hfin := (centreLemma_finite_weight_le om hom M).subset hsupp
  refine ⟨∑ β ∈ hfin.toFinset, MvPolynomial.monomial β (MvPowerSeries.coeff β g), ?_⟩
  ext β
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    exact h.symm

theorem RootCluster.insepUpper_G0_le (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (tstar : ℝ) (hc : constantCoeff c = 0)
    (hbest : RC.nuHat (RC.th a0 - algebraMap _ _ c) = tstar)
    (hmax : ∀ c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 →
      RC.nuHat (RC.th a0 - algebraMap _ _ c') ≤ (tstar : WithTop ℝ))
    (htR : tstar ≤ S.maxWeight)
    (hnu : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) c)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (IF : RC.InitialFactorisation a0 c tstar φ) (he : 1 ≤ IF.e)
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (hmove : PowerSeries.coeff 1 (Dt.tr (IF.A1 : MvPowerSeries (Fin (n + 1)) S.k)) *
        (IF.B1 : MvPowerSeries (Fin (n + 1)) S.k) ≠
      (IF.A1 : MvPowerSeries (Fin (n + 1)) S.k) *
        PowerSeries.coeff 1 (Dt.tr (IF.B1 : MvPowerSeries (Fin (n + 1)) S.k)))
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) : WithTop ℝ) ≤
          RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k))) :
    V (insepRoots_G0 RC Dt φ a0 c) ≤ ((IF.aW + IF.kk * inseparableZeta P sc : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨-, hZX, -, -, hX, ht1pos, -, -⟩ := h.numbers
  have hthn : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0) := by
    have := RC.Kl_sub ha0
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have htpos : 0 < tstar := by
    have := hmax 0 (map_zero _)
    simp only [map_zero, sub_zero] at this
    have := WithTop.coe_lt_coe.1 (hthn.trans_le this)
    linarith
  have hwpos : ∀ i, 0 < (P.vZ (P.zPrime ep0)).w i := fun i => by
    show 0 < P.b i + (P.zPrime ep0 : ℝ)
    linarith [P.b_pos i, (P.zPrime ep0).2]
  obtain ⟨dA1, hdA⟩ := insepUpper_coeff_one_polynomial hwpos Dt IF.A1
  obtain ⟨dB1, hdB⟩ := insepUpper_coeff_one_polynomial hwpos Dt IF.B1
  set Ph : Polynomial (MvPolynomial (Fin (n + 1)) S.k) :=
    Polynomial.C IF.B1 * Polynomial.X ^ (p ^ IF.e) - Polynomial.C IF.A1 with hPh
  set dPh : Polynomial (MvPolynomial (Fin (n + 1)) S.k) :=
    Polynomial.C dB1 * Polynomial.X ^ (p ^ IF.e) - Polynomial.C dA1 with hdPh_def
  have hdPh : ∀ i, ((dPh.coeff i : MvPolynomial (Fin (n + 1)) S.k) :
      MvPowerSeries (Fin (n + 1)) S.k) =
      PowerSeries.coeff 1 (Dt.tr (Ph.coeff i : MvPowerSeries (Fin (n + 1)) S.k)) := by
    intro i
    simp only [hPh, hdPh_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub]
    congr 1
    · split_ifs
      · exact hdB
      · simp
    · split_ifs
      · exact hdA
      · simp
  have hdPh0 : IF.ev dPh ≠ 0 := by
    intro h0
    have e1 : IF.ev (Polynomial.C IF.B1) * IF.ev Polynomial.X ^ (p ^ IF.e) -
        IF.ev (Polynomial.C IF.A1) = 0 := by
      have := IF.ev_Ph
      rwa [map_sub, map_mul, map_pow] at this
    have e2 : IF.ev (Polynomial.C dB1) * IF.ev Polynomial.X ^ (p ^ IF.e) -
        IF.ev (Polynomial.C dA1) = 0 := by
      rwa [hdPh_def, map_sub, map_mul, map_pow] at h0
    have e3 : IF.ev (Polynomial.C (IF.B1 * dA1 - dB1 * IF.A1)) = 0 := by
      rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
      linear_combination IF.ev (Polynomial.C dB1) * e1 - IF.ev (Polynomial.C IF.B1) * e2
    have e4 : IF.B1 * dA1 - dB1 * IF.A1 = 0 := by
      apply IF.ev_injective
      rw [RingHom.comp_apply, RingHom.comp_apply, e3, map_zero, map_zero]
    apply hmove
    rw [← hdA, ← hdB, ← MvPolynomial.coe_mul, ← MvPolynomial.coe_mul]
    congr 1
    linear_combination e4
  have hT4 := tauDerivation_nuHat_coeff_eq (P.vZ (P.zPrime ep0)) hwpos Dt φ hφ RC.nuHat
    RC.centreLemma_nuHat_algebraMap (RC.th a0 - algebraMap _ _ c) tstar htpos IF.Ga IF.ev
    IF.ev_injective IF.ev_spec (D.W.comp (Polynomial.X + Polynomial.C c)) IF.aW
    IF.rootGaussValue_eq Ph IF.Ps dPh IF.kk IF.initial_eq hdPh IF.ev_Ph hdPh0 IF.ev_Ps
  set G : PowerSeries RC.adj := ((D.W.comp (Polynomial.X + Polynomial.C c)).map
    ((PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj)).comp
      (Dt.conj φ))).eval (PowerSeries.C (insepRoots_thAdj RC a0 c)) with hG_def
  have hG : algebraMap (PowerSeries RC.adj) _ G = insepRoots_G0 RC Dt φ a0 c := by
    simp only [hG_def, insepRoots_G0, insepRoots_iota, Polynomial.eval_map, Polynomial.hom_eval₂,
      RingHom.comp_assoc]
  have hcoeff : ((PowerSeries.coeff IF.kk G : RC.adj) :
      RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) =
      ∑ i ∈ (D.W.comp (Polynomial.X + Polynomial.C c)).support,
        algebraMap (MvPowerSeries (Fin (n + 1)) S.k) (RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
          (PowerSeries.coeff IF.kk (Dt.conj φ ((D.W.comp (Polynomial.X + Polynomial.C c)).coeff i))) *
          (RC.th a0 - algebraMap _ _ c) ^ i := by
    rw [hG_def, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
    simp only [← map_pow, PowerSeries.coeff_mul_C, RingHom.comp_apply, PowerSeries.coeff_map,
      AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap, insepRoots_thAdj, Subalgebra.coe_sub]
  rw [← hG]
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, IF.aW + IF.kk * inseparableZeta P sc < s ∧
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) := by
    by_cases htop : V (algebraMap (PowerSeries RC.adj) _ G) = ⊤
    · exact ⟨IF.aW + IF.kk * inseparableZeta P sc + 1, by linarith, by rw [htop]; exact le_top⟩
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 htop
      rw [← hv] at hlt ⊢
      exact ⟨v, WithTop.coe_lt_coe.1 hlt, le_rfl⟩
  have hl := (hV G s).1 hs2 IF.kk
  rw [hcoeff, hT4] at hl
  have hl' := WithTop.coe_le_coe.1 hl
  linarith

end ProjectedData

end LimitLemma

end LargeCharacteristic
