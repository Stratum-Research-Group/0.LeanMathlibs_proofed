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

set_option maxHeartbeats 850000 in
theorem RootCluster.insepLower_G0_ge (h : HypZ P sc pr ep0) (RC : RootCluster D)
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
    (IF : RC.InitialFactorisation a0 c tstar φ)
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w)
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) : WithTop ℝ) ≤
          RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
    (ψ : RC.rootField →+* RootClosure (PowerSeries RC.adj))
    (hψ1 : ∀ g : MvPowerSeries (Fin (n + 1)) S.k,
      ψ (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField g) =
        algebraMap (PowerSeries RC.adj) _
          (PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (Dt.conj φ g)))
    (hψ2 : ∀ u : RC.rootField, V (ψ u) = RC.nuHat u)
    (s : ℝ)
    (hs1 : (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _
      (PowerSeries.C (insepRoots_thAdj RC a0 c)) - ψ (insepRoots_thField RC a0 c)))
    (hs2 : s ≤ S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs) :
    ((IF.aW - RC.Kl.card * tstar + RC.Kl.card * s : ℝ) : WithTop ℝ) ≤
      V (insepRoots_G0 RC Dt φ a0 c) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : RootClosure (PowerSeries RC.adj),
      x = algebraMap (PowerSeries RC.adj) _ (PowerSeries.C (insepRoots_thAdj RC a0 c)) := ⟨_, rfl⟩
  rw [← hx] at hs1
  have hcoe : ∀ a, ((insepRoots_thField RC a c : RC.rootField) :
      RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) = RC.th a - algebraMap _ _ c := by
    intro a
    rfl
  have hsplit : (D.W.comp (Polynomial.X + Polynomial.C c)).map
      (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField) =
      ∏ a, (Polynomial.X - Polynomial.C (insepRoots_thField RC a c)) := by
    apply Polynomial.map_injective
      (algebraMap RC.rootField (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
      (algebraMap RC.rootField (RootClosure (MvPowerSeries (Fin (n + 1)) S.k))).injective
    have hAL : (algebraMap RC.rootField (RootClosure (MvPowerSeries (Fin (n + 1)) S.k))).comp
        (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField) =
        algebraMap (MvPowerSeries (Fin (n + 1)) S.k) _ := RingHom.ext fun _ => rfl
    rw [Polynomial.map_map, hAL, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, RC.th_spec, Polynomial.prod_comp, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have e : algebraMap RC.rootField (RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
        (insepRoots_thField RC a c) = RC.th a - algebraMap _ _ c := hcoe a
    rw [e, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
    ring
  have hF : (insepRoots_iota RC).comp (Dt.conj φ) =
      ψ.comp (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField) :=
    RingHom.ext fun g => (hψ1 g).symm
  have hG0 : insepRoots_G0 RC Dt φ a0 c = ∏ a, (x - ψ (insepRoots_thField RC a c)) := by
    rw [insepRoots_G0, hF, ← Polynomial.map_map, hsplit, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [hx]
  have hVprod : ∀ (f : Fin D.W.natDegree → RootClosure (PowerSeries RC.adj))
      (T : Finset (Fin D.W.natDegree)), V (∏ a ∈ T, f a) = ∑ a ∈ T, V (f a) := by
    intro f T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]
  have hVx : ((tstar : ℝ) : WithTop ℝ) ≤ V x := by
    rw [hx, hV]
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have e : (((PowerSeries.coeff 0 (PowerSeries.C (insepRoots_thAdj RC a0 c)) : RC.adj)) :
          RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) = RC.th a0 - algebraMap _ _ c := by
        simp only [PowerSeries.coeff_C, if_pos rfl, ite_true, insepRoots_thAdj, Subalgebra.coe_sub]
        rfl
      rw [e, hbest]
      simp
    · rw [PowerSeries.coeff_C, if_neg (by omega)]
      simp
  have hfac_all : ∀ a, min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ) ≤
      V (x - ψ (insepRoots_thField RC a c)) := by
    intro a
    refine le_trans ?_ (AddValuation.map_sub V _ _)
    rw [hψ2, hcoe]
    exact (min_comm _ _).le.trans (min_le_min hVx le_rfl)
  have hfac_K : ∀ a ∈ RC.Kl, ((s : ℝ) : WithTop ℝ) ≤ V (x - ψ (insepRoots_thField RC a c)) := by
    intro a ha
    have e : x - ψ (insepRoots_thField RC a c) = (x - ψ (insepRoots_thField RC a0 c)) +
        ψ (insepRoots_thField RC a0 c - insepRoots_thField RC a c) := by
      exact (sub_add_sub_cancel _ _ _).symm.trans (congrArg _ (RingHom.map_sub ψ _ _).symm)
    rw [e]
    refine AddValuation.map_le_add V hs1 ?_
    rw [hψ2]
    have h1 : ((insepRoots_thField RC a0 c - insepRoots_thField RC a c : RC.rootField) :
        RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) = RC.th a0 - RC.th a := by
      exact (congrArg₂ (fun y z => y - z) (hcoe a0) (hcoe a)).trans (sub_sub_sub_cancel_right _ _ _)
    rw [h1]
    exact le_trans (WithTop.coe_le_coe.2 hs2) (RC.Kl_close a0 ha0 a ha)
  have haW : ((IF.aW : ℝ) : WithTop ℝ) =
      ∑ a, min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ) := by
    have e1 := rootGaussValue_map
      (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
      (centreValuation (P.vZ (P.zPrime ep0))) RC.nuHat
      (fun g => RC.centreLemma_nuHat_algebraMap g) 0 tstar (D.W.comp (Polynomial.X + Polynomial.C c))
    rw [IF.rootGaussValue_eq, map_zero, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, tauGauss_rootGaussValue_comp, zero_add, RC.th_spec,
      rootGaussValue_prod_X_sub_C] at e1
    exact e1.symm

  have hmr : ∀ a, min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ) =
      (((min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ)).untopD 0 : ℝ) :
        WithTop ℝ) := by
    intro a
    have hne : min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    generalize min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ) = v at hne ⊢
    induction v using WithTop.recTopCoe with
    | top => exact absurd rfl hne
    | coe y => simp
  have hrle : ∀ a, (min (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ)).untopD 0
      ≤ tstar := by
    intro a
    have h := min_le_right (RC.nuHat (RC.th a - algebraMap _ _ c)) ((tstar : ℝ) : WithTop ℝ)
    rw [hmr a] at h
    exact WithTop.coe_le_coe.1 h
  have haWr : IF.aW = ∑ a, (min (RC.nuHat (RC.th a - algebraMap _ _ c))
      ((tstar : ℝ) : WithTop ℝ)).untopD 0 := by
    have h := haW
    rw [Finset.sum_congr rfl fun a _ => hmr a, ← WithTop.coe_sum] at h
    exact WithTop.coe_inj.1 h
  have hKsum : ∑ a ∈ RC.Kl, (min (RC.nuHat (RC.th a - algebraMap _ _ c))
      ((tstar : ℝ) : WithTop ℝ)).untopD 0 ≤ RC.Kl.card * tstar := by
    have h := Finset.sum_le_card_nsmul RC.Kl _ tstar fun a _ => hrle a
    rwa [nsmul_eq_mul] at h
  have hsplitR := Finset.sum_add_sum_compl RC.Kl fun a => (min (RC.nuHat (RC.th a - algebraMap _ _ c))
      ((tstar : ℝ) : WithTop ℝ)).untopD 0
  rw [hG0, hVprod, ← Finset.sum_add_sum_compl RC.Kl]
  have hlow1 : ∑ a ∈ RC.Kl, ((s : ℝ) : WithTop ℝ) ≤
      ∑ a ∈ RC.Kl, V (x - ψ (insepRoots_thField RC a c)) :=
    Finset.sum_le_sum fun a ha => hfac_K a ha
  have hlow2 : ∑ a ∈ RC.Klᶜ, (((min (RC.nuHat (RC.th a - algebraMap _ _ c))
      ((tstar : ℝ) : WithTop ℝ)).untopD 0 : ℝ) : WithTop ℝ) ≤
      ∑ a ∈ RC.Klᶜ, V (x - ψ (insepRoots_thField RC a c)) :=
    Finset.sum_le_sum fun a _ => (hmr a).symm.le.trans (hfac_all a)
  refine le_trans ?_ (add_le_add hlow1 hlow2)
  rw [← WithTop.coe_sum, ← WithTop.coe_sum, ← WithTop.coe_add, WithTop.coe_le_coe,
    Finset.sum_const, nsmul_eq_mul]
  linarith [hsplitR, haWr, hKsum]

end ProjectedData

end LimitLemma

end LargeCharacteristic
