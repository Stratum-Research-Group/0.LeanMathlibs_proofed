import LargeCharacteristic.LimitLemma.InseparableUpper
import LargeCharacteristic.LimitLemma.InseparableLower

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem insepEst_le_gauss_mul {T : Type*} [CommRing T] (v : RealValuation T) (c : T) (R : ℝ)
    (f g : Polynomial T) (a b : ℝ) (ha : (a : WithTop ℝ) ≤ rootGaussValue v c R f)
    (hb : (b : WithTop ℝ) ≤ rootGaussValue v c R g) :
    ((a + b : ℝ) : WithTop ℝ) ≤ rootGaussValue v c R (f * g) := by
  rw [le_rootGaussValue_iff] at ha hb ⊢
  intro k
  rw [Polynomial.mul_comp, Polynomial.coeff_mul]
  refine AddValuation.map_le_sum _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [AddValuation.map_mul]
  have h1 := ha x.1
  have h2 := hb x.2
  calc ((a + b - (k : ℝ) * R : ℝ) : WithTop ℝ)
      = ((a - (x.1 : ℝ) * R : ℝ) : WithTop ℝ) + ((b - (x.2 : ℝ) * R : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_add]
        congr 1
        rw [← hx]
        push_cast
        ring
    _ ≤ _ := add_le_add h1 h2

theorem insepEst_value_ge_of_weights {σ k : Type*} [Fintype σ] [Field k] (C C' : Centre σ k)
    (hY : C'.Y = C.Y) (lam : ℝ) (hlam : 0 ≤ lam) (hw : ∀ i, lam * C.w i ≤ C'.w i)
    (g : MvPowerSeries σ k) (s : ℝ) (hs : ENNReal.ofReal s ≤ C.value g) :
    ENNReal.ofReal (lam * s) ≤ C'.value g := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  have hφ' : ∀ i, φ (C'.Y i) = X i := fun i => by rw [hY]; exact hφ i
  rw [C.value_eq_iInf hφ] at hs
  rw [C'.value_eq_iInf hφ']
  refine le_iInf₂ fun b hb => ?_
  have h1 := le_trans hs (iInf₂_le b hb)
  have hw0 : 0 ≤ exponentWeight C.w b :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg i)
  have h2 : s ≤ exponentWeight C.w b := by
    refine le_of_not_gt fun hlt => ?_
    have h3 : ENNReal.ofReal (exponentWeight C.w b) < ENNReal.ofReal s :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hw0 hlt)).2 hlt
    exact absurd h1 (not_le.2 h3)
  refine ENNReal.ofReal_le_ofReal ?_
  calc lam * s ≤ lam * exponentWeight C.w b := mul_le_mul_of_nonneg_left h2 hlam
    _ = ∑ i, (b i : ℝ) * (lam * C.w i) := by
        rw [exponentWeight, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, (b i : ℝ) * C'.w i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (Nat.cast_nonneg _)
    _ = exponentWeight C'.w b := rfl

theorem insepEst_coe_le_toWithTop (x : ℝ) (v : ℝ≥0∞) (h : ENNReal.ofReal x ≤ v) :
    ((x : ℝ) : WithTop ℝ) ≤ centreValuation_toWithTop v := by
  induction v using ENNReal.recTopCoe with
  | top => exact le_top
  | coe v =>
    rw [centreValuation_toWithTop_coe]
    refine WithTop.coe_le_coe.2 ?_
    have := (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 h
    simpa using this

theorem insepEst_eq_of_forall_le_iff (x y : WithTop ℝ) (h : ∀ s : ℝ, (s : WithTop ℝ) ≤ x ↔ (s : WithTop ℝ) ≤ y) :
    x = y := by
  have key : ∀ x y : WithTop ℝ, (∀ s : ℝ, (s : WithTop ℝ) ≤ y → (s : WithTop ℝ) ≤ x) → y ≤ x := by
    intro x y hxy
    induction y using WithTop.recTopCoe with
    | top =>
      induction x using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe x =>
        have := hxy (x + 1) le_top
        exact absurd (WithTop.coe_le_coe.1 this) (by linarith)
    | coe y => exact hxy y le_rfl
  exact le_antisymm (key y x fun s hs => (h s).1 hs) (key x y fun s hs => (h s).2 hs)

theorem insepEst_card_fin_add {r : ℕ} (s : Finset (Fin (r + r))) (t : Finset (Fin r))
    (h1 : ∀ a, Fin.castAdd r a ∈ s ↔ a ∈ t) (h2 : ∀ a, Fin.natAdd r a ∈ s ↔ a ∈ t) :
    s.card = t.card + t.card := by
  classical
  have key : ∀ {m : ℕ} (u : Finset (Fin m)), u.card = ∑ i, if i ∈ u then 1 else 0 := by
    intro m u
    rw [Finset.sum_boole]
    simp
  rw [key s, key t, Fin.sum_univ_add]
  simp only [h1, h2]

theorem insepEst_sum_fin_add {r : ℕ} (s : Finset (Fin (r + r))) (t : Finset (Fin r))
    (h1 : ∀ a, Fin.castAdd r a ∈ s ↔ a ∈ t) (h2 : ∀ a, Fin.natAdd r a ∈ s ↔ a ∈ t)
    (f : Fin r → ℝ) :
    ∑ i ∈ sᶜ, (Fin.append f f : Fin (r + r) → ℝ) i = ∑ a ∈ tᶜ, f a + ∑ a ∈ tᶜ, f a := by
  classical
  have key : ∀ {m : ℕ} (u : Finset (Fin m)) (g : Fin m → ℝ),
      ∑ i ∈ uᶜ, g i = ∑ i, if i ∈ u then 0 else g i := by
    intro m u g
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext i
    simp
  rw [key s, key t, Fin.sum_univ_add]
  simp only [h1, h2, Fin.append_left, Fin.append_right]

theorem insepEst_cluster_hom {A AO AK : Type*} [CommRing A] [IsDomain A] [CommRing AO]
    [CommRing AK] [IsDomain AK] (S : RootSetting A AO AK) {F : Type*} [Field F] (f : A →+* F)
    (R0 Z0 : ℝ) (hR0 : S.R = R0) (hZ0 : S.Z = Z0)
    {r : ℕ} (Wt : Polynomial AO) (hWt : Wt.Monic) (hWdeg : Wt.natDegree = r) (th : Fin r → F)
    (hth : (S.redPoly Wt).map f = ∏ a, (Polynomial.X - Polynomial.C (th a)))
    (nuHat : RealValuation F) (hnuHat : ∀ a, nuHat (f a) = S.nu a)
    (Xs : ℝ) (hXs : 0 < Xs) (ht1 : 0 < R0 - 100 * Xs)
    (aW oW : ℝ) (haW : (aW : WithTop ℝ) ≤ S.nuKO Wt)
    (hoW : (oW : WithTop ℝ) ≤ S.Ord (S.redPoly Wt))
    (tv : Fin r → ℝ)
    (htv : ∀ a, a ∉ nearRoots nuHat th (R0 - 100 * Xs) → nuHat (th a) ≤ ((tv a : ℝ) : WithTop ℝ))
    (hnear : 1 ≤ (nearRoots nuHat th (R0 - 100 * Xs)).card)
    (hfar : (r : ℝ) - (nearRoots nuHat th (R0 - 100 * Xs)).card
      ≤ 3 / 100 * (nearRoots nuHat th (R0 - 100 * Xs)).card)
    (haW' : (∑ a ∈ (nearRoots nuHat th (R0 - 100 * Xs))ᶜ, tv a)
      + (nearRoots nuHat th (R0 - 100 * Xs)).card * (R0 - 3 * Xs) ≤ aW)
    (hoW' : (r : ℝ) - oW ≤ 1 / 1000 * (nearRoots nuHat th (R0 - 100 * Xs)).card) :
    ∃ Kl ⊆ nearRoots nuHat th (R0 - 100 * Xs),
      9 / 10 * ((nearRoots nuHat th (R0 - 100 * Xs)).card : ℝ) < Kl.card ∧
      ∀ a ∈ Kl, ∀ b ∈ Kl, ((R0 + Z0 / 2 - 70 * Xs : ℝ) : WithTop ℝ) ≤ nuHat (th a - th b) := by
  subst hR0 hZ0
  letI := f.toAlgebra
  exact S.exists_cluster Wt hWt hWdeg th hth nuHat hnuHat Xs hXs ht1 aW oW haW hoW tv htv hnear
    hfar haW' hoW'

theorem insepEst_forall_fin_add {r : ℕ} (q : Fin (r + r) → Prop) (h1 : ∀ a, q (Fin.castAdd r a))
    (h2 : ∀ a, q (Fin.natAdd r a)) : ∀ i, q i := fun i => Fin.addCases h1 h2 i

theorem insepEst_comp_roots {T K : Type*} [CommRing T] [Field K] (f : T →+* K) {r : ℕ}
    (p : Polynomial T) (ρ : Fin r → K) (hp : p.map f = ∏ a, (Polynomial.X - Polynomial.C (ρ a)))
    (d : T) : (p.comp (Polynomial.X + Polynomial.C d)).map f =
      ∏ a, (Polynomial.X - Polynomial.C (ρ a - f d)) := by
  rw [Polynomial.map_comp, hp, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, Polynomial.C_sub]
  ring

namespace LimitLemma

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

theorem insepEst_adj_split (RC : RootCluster D) :
    D.W.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) =
      ∏ a, (Polynomial.X - Polynomial.C (⟨RC.th a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : RC.adj)) := by
  refine Polynomial.map_injective RC.adj.val.toRingHom (fun x y h => Subtype.ext h) ?_
  rw [Polynomial.map_map]
  have hc : RC.adj.val.toRingHom.comp
      (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) =
      algebraMap (MvPowerSeries (Fin (n + 1)) S.k) _ := RingHom.ext fun x => rfl
  rw [hc, RC.th_spec, Polynomial.map_prod]
  simp

theorem insepEst_field_split (RC : RootCluster D) :
    D.W.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField) =
      ∏ a, (Polynomial.X - Polynomial.C
        (⟨RC.th a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ : RC.rootField)) := by
  refine Polynomial.map_injective RC.rootField.val.toRingHom (fun x y h => Subtype.ext h) ?_
  rw [Polynomial.map_map]
  have hc : RC.rootField.val.toRingHom.comp
      (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField) =
      algebraMap (MvPowerSeries (Fin (n + 1)) S.k) _ := RingHom.ext fun x => rfl
  rw [hc, RC.th_spec, Polynomial.map_prod]
  simp

theorem insepEst_const_split (RC : RootCluster D) :
    (D.W.map PowerSeries.C).map (insepRoots_iota RC) =
      ∏ a, (Polynomial.X - Polynomial.C (algebraMap (PowerSeries RC.adj) _
        (PowerSeries.C (⟨RC.th a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : RC.adj)))) := by
  rw [Polynomial.map_map]
  have hc : (insepRoots_iota RC).comp PowerSeries.C =
      ((algebraMap (PowerSeries RC.adj) (RootClosure (PowerSeries RC.adj))).comp
        PowerSeries.C).comp (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) :=
    RingHom.ext fun x => by simp [insepRoots_iota]
  rw [hc, ← Polynomial.map_map, insepEst_adj_split, Polynomial.map_prod]
  simp

theorem insepEst_tr_split (RC : RootCluster D) {om : Fin (n + 1) → ℝ}
    (Dt : TauDerivation S.k (Fin (n + 1)) om)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (ψ : RC.rootField →+* RootClosure (PowerSeries RC.adj))
    (hψ1 : ∀ g : MvPowerSeries (Fin (n + 1)) S.k,
      ψ (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField g) =
        algebraMap (PowerSeries RC.adj) _
          (PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (Dt.conj φ g))) :
    (D.W.map (Dt.conj φ)).map (insepRoots_iota RC) =
      ∏ a, (Polynomial.X - Polynomial.C
        (ψ ⟨RC.th a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩)) := by
  have h1 := congrArg (Polynomial.map ψ) (insepEst_field_split RC)
  rw [Polynomial.map_map, Polynomial.map_prod] at h1
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h1
  rw [Polynomial.map_map]
  have hc : (insepRoots_iota RC).comp (Dt.conj φ) =
      ψ.comp (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField) :=
    RingHom.ext fun g => (hψ1 g).symm
  rw [hc, h1]

theorem insepEst_nu_c1 (h : HypZ P sc pr ep0) (c1 : MvPowerSeries (Fin (n + 1)) S.k)
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0)) :
    ((S.maxWeight - 4 * sc.Xs : ℝ) : WithTop ℝ) ≤
      centreValuation (P.vZ (P.zPrime ep0)) (c1 - pr.c0) := by
  obtain ⟨-, hX900, -, -, hX, hR100, -, he⟩ := h.numbers
  have hR : 0 < S.maxWeight := by linarith
  have hZ0 : 0 ≤ (P.Z0 : ℝ) - ep0 := by linarith
  have hZ' : ((P.zPrime ep0 : ℝ≥0) : ℝ) = (P.Z0 : ℝ) - ep0 := by
    rw [zPrime, Real.coe_toNNReal _ hZ0]
  obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := P.b)
  have hinf : 0 < ⨅ j, P.b j := hi0 ▸ P.b_pos i0
  have hbinf : ∀ i, (⨅ j, P.b j) ≤ P.b i := fun i => ciInf_le (Set.finite_range _).bddBelow i
  set e := sc.Xs / (2 * S.maxWeight) with he_def
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    rw [he_def, div_le_one (by positivity)]
    linarith
  have h2ep : 2 * ep0 ≤ e * (⨅ j, P.b j) := by
    have := he
    rw [div_le_iff₀ hinf] at this
    exact this
  have hZa := h.Za_lt
  have hZa0 : (0 : ℝ) ≤ pr.Za := pr.Za.2
  have hw : ∀ i, (1 - e) * (P.vZ pr.Za).w i ≤ (P.vZ (P.zPrime ep0)).w i := by
    intro i
    show (1 - e) * (P.b i + pr.Za) ≤ P.b i + ((P.zPrime ep0 : ℝ≥0) : ℝ)
    rw [hZ']
    have h3 : e * (⨅ j, P.b j) ≤ e * P.b i := mul_le_mul_of_nonneg_left (hbinf i) he0
    have h4 : 0 ≤ e * (pr.Za : ℝ) := mul_nonneg he0 hZa0
    nlinarith
  have hv := insepEst_value_ge_of_weights (P.vZ pr.Za) (P.vZ (P.zPrime ep0)) rfl (1 - e)
    (by linarith) hw (c1 - pr.c0) _ hT2
  rw [centreValuation_apply]
  refine insepEst_coe_le_toWithTop _ _ (le_trans (ENNReal.ofReal_le_ofReal ?_) hv)
  have h5 : e * (S.maxWeight - 3 * sc.Xs) ≤ sc.Xs := by
    rw [he_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem insepEst_V_ext (RC : RootCluster D) (t : ℝ)
    (RSt : RootSetting (PowerSeries (MvPowerSeries (Fin (n + 1)) S.k))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) S.K')))
    (hchar : ∀ (G : PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)) (s : ℝ),
      (s : WithTop ℝ) ≤ RSt.nu G ↔ ∀ l : ℕ, ((s - l * t : ℝ) : WithTop ℝ) ≤
        (P.rootSetting (P.zPrime ep0) pr.c0).nu (PowerSeries.coeff l G))
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * t : ℝ) : WithTop ℝ) ≤ RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k))) :
    ∀ G, V (insepRoots_iota RC G) = RSt.nu G := by
  intro G
  refine insepEst_eq_of_forall_le_iff _ _ fun s => ?_
  rw [hchar, RingHom.comp_apply, hV]
  refine forall_congr' fun l => ?_
  rw [PowerSeries.coeff_map]
  exact Iff.of_eq (congrArg _ (RC.nuHat_ext (PowerSeries.coeff l G)))

theorem insepEst_constantCoeff_conj {om : Fin (n + 1) → ℝ}
    (Dt : TauDerivation S.k (Fin (n + 1)) om)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (g : MvPowerSeries (Fin (n + 1)) S.k) : PowerSeries.coeff 0 (Dt.conj φ g) = g := by
  simp [TauDerivation.conj, PowerSeries.coeff_map, Dt.constantCoeff_tr]

theorem insepEst_V_delta (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k)
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0))
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) : WithTop ℝ) ≤
          RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k))) :
    ((S.maxWeight - 4 * sc.Xs + inseparableZeta P sc : ℝ) : WithTop ℝ) ≤
      V (insepRoots_iota RC (inseparableShift Dt φ pr.c0 c1)) := by
  rw [RingHom.comp_apply, hV]
  intro l
  rw [PowerSeries.coeff_map]
  have hext := RC.nuHat_ext
  have hnu := (P.rootSetting_spec (P.zPrime ep0) pr.c0).2.2.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h0 : PowerSeries.coeff 0 (inseparableShift Dt φ pr.c0 c1) = 0 := by
      rw [inseparableShift, map_sub, insepEst_constantCoeff_conj, PowerSeries.coeff_zero_C,
        sub_self]
    rw [h0, map_zero]
    simp
  · have hl' : PowerSeries.coeff l (inseparableShift Dt φ pr.c0 c1) =
        PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0)) := by
      rw [inseparableShift, map_sub, PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl),
        sub_zero]
    rw [hl']
    have e1 : ((algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj
        (PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0))) : RC.adj) :
          RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) =
        algebraMap _ _ (PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0))) := rfl
    rw [e1, hext, hnu]
    have hT := TauDerivation.le_centreValuation_coeff (P.vZ (P.zPrime ep0)) Dt φ hφ (c1 - pr.c0)
      (S.maxWeight - 4 * sc.Xs) l (insepEst_nu_c1 h c1 hT2)
    refine le_trans (WithTop.coe_le_coe.2 ?_) hT
    have hζ : 0 ≤ inseparableZeta P sc := by
      have := h.numbers.2.2.2.2.1
      exact le_trans (by linarith) (le_max_right _ _)
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith

theorem insepEst_V_const (RC : RootCluster D) (t : ℝ)
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * t : ℝ) : WithTop ℝ) ≤ RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
    (x : RC.adj) :
    V (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C x)) = RC.nuHat (x : _) := by
  refine insepEst_eq_of_forall_le_iff _ _ fun s => ?_
  rw [hV]
  constructor
  · intro H
    simpa using H 0
  · intro H l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using H
    · rw [PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl)]
      simp

theorem insepEst_V_image_root (RC : RootCluster D) (u d : RootClosure (PowerSeries RC.adj))
    (V : RealValuation (RootClosure (PowerSeries RC.adj))) (t1 : ℝ)
    (hd : (t1 : WithTop ℝ) < V d) :
    ((t1 : WithTop ℝ) < V u → (t1 : WithTop ℝ) < V (u - d)) ∧
      (V u ≤ (t1 : WithTop ℝ) → V (u - d) = V u) := by
  constructor
  · intro hu
    exact lt_of_lt_of_le (lt_min hu hd) (AddValuation.map_sub V u d)
  · intro hu
    have hlt : V u < V (-d) := by rw [AddValuation.map_neg]; exact lt_of_le_of_lt hu hd
    rw [sub_eq_add_neg]
    rw [AddValuation.map_add_eq_of_lt_left V hlt]

set_option maxHeartbeats 1000000 in
theorem insepEst_main_c (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (hT1 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1))
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0))
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (RSt : RootSetting (PowerSeries (MvPowerSeries (Fin (n + 1)) S.k))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) S.K')))
    (hRSt : D.IsTauSetting RSt (Dt.shift + inseparableZeta P sc)
      (inseparableImage Dt φ pr.c0 c1 D.W))
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) :
          WithTop ℝ) ≤ RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
    (ψ : RC.rootField →+* RootClosure (PowerSeries RC.adj))
    (hψ1 : ∀ g : MvPowerSeries (Fin (n + 1)) S.k,
      ψ (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField g) =
        algebraMap (PowerSeries RC.adj) _
          (PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (Dt.conj φ g)))
    (hψ2 : ∀ u : RC.rootField, V (ψ u) = RC.nuHat u)
    (hψ3 : ∀ a, ∃ u : RC.rootField, (u : RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) = RC.th a ∧
        (D.W.map ((algebraMap (PowerSeries RC.adj) (RootClosure (PowerSeries RC.adj))).comp
          ((PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj)).comp
            (Dt.conj φ)))).eval (ψ u) = 0) :
    ((S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs : ℝ) : WithTop ℝ) ≤
      V (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C ⟨RC.th a0, Algebra.subset_adjoin ⟨a0, rfl⟩⟩) -
        ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩ +
        algebraMap (PowerSeries RC.adj) _ (PowerSeries.map
          (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (inseparableShift Dt φ pr.c0 c1))) := by
  classical
  obtain ⟨hRR, hRZ, hchar, hWtm, hWtdeg, ⟨Wl, hWlm, hWldeg, hWlred, hWlnu, hWlOrd⟩,
    ⟨Wl0, hW0m, hW0deg, hW0red, hW0nu, hW0Ord⟩⟩ := hRSt
  obtain ⟨-, hX900, -, -, hX, hR100, -, -⟩ := h.numbers
  let δ := insepRoots_iota RC (inseparableShift Dt φ pr.c0 c1)
  let thC : Fin D.W.natDegree → RootClosure (PowerSeries RC.adj) := fun a =>
    algebraMap (PowerSeries RC.adj) _ (PowerSeries.C ⟨RC.th a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
  let thT : Fin D.W.natDegree → RootClosure (PowerSeries RC.adj) := fun a =>
    ψ ⟨RC.th a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ - δ
  let thP : Fin (D.W.natDegree + D.W.natDegree) → RootClosure (PowerSeries RC.adj) :=
    Fin.append thC thT
  have hsplitA : (RSt.redPoly (Wl0 * Wl)).map (insepRoots_iota RC) =
      ∏ i, (Polynomial.X - Polynomial.C (thP i)) := by
    have e0 : Wl0.map RSt.red = D.W.map PowerSeries.C := hW0red
    have e1 : Wl.map RSt.red = inseparableImage Dt φ pr.c0 c1 D.W := hWlred
    rw [RootSetting.redPoly, Polynomial.map_mul, Polynomial.map_mul, e0, e1, Fin.prod_univ_add]
    simp only [thP, Fin.append_left, Fin.append_right]
    congr 1
    · exact insepEst_const_split RC
    · exact insepEst_comp_roots (insepRoots_iota RC) _ _ (insepEst_tr_split RC Dt φ ψ hψ1) _
  have hVext : ∀ G, V (insepRoots_iota RC G) = RSt.nu G := insepEst_V_ext RC _ RSt hchar V hV
  have hδ := insepEst_V_delta h RC c1 hT2 Dt φ hφ V hV
  have hζ : 300 * sc.Xs ≤ inseparableZeta P sc := le_max_right _ _
  have hδ1 : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < V δ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith only [hζ, hX])) hδ
  have hvC : ∀ a, V (thC a) = RC.nuHat (RC.th a) := fun a => insepEst_V_const RC _ V hV _
  have hvT : ∀ a, (((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a) →
      ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < V (thT a)) ∧
      (RC.nuHat (RC.th a) ≤ ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) →
        V (thT a) = RC.nuHat (RC.th a)) := by
    intro a
    have := insepEst_V_image_root RC (ψ ⟨RC.th a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩)
      δ V _ hδ1
    rw [hψ2] at this
    exact ⟨this.1, fun hh => this.2 hh⟩
  have hmem : ∀ a, a ∈ nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs) ↔
      ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a) := fun a => by
    simp [nearRoots]
  have hmemC : ∀ a, Fin.castAdd D.W.natDegree a ∈ nearRoots V thP (S.maxWeight - 100 * sc.Xs) ↔
      a ∈ nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs) := fun a => by
    rw [hmem]
    simp [nearRoots, thP, hvC]
  have hmemT : ∀ a, Fin.natAdd D.W.natDegree a ∈ nearRoots V thP (S.maxWeight - 100 * sc.Xs) ↔
      a ∈ nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs) := fun a => by
    rw [hmem]
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and, thP, Fin.append_right]
    constructor
    · intro hh
      by_contra hn
      rw [(hvT a).2 (not_lt.1 hn)] at hh
      exact hn hh
    · exact (hvT a).1
  obtain ⟨-, -, hp1, hp2, -, -, hp5⟩ := D.profile h RC.nuHat RC.nuHat_ext RC.th RC.th_spec
  have hcardP := insepEst_card_fin_add _ _ hmemC hmemT
  let tr : Fin D.W.natDegree → ℝ := fun a =>
    if hh : RC.nuHat (RC.th a) = ⊤ then 0 else (RC.nuHat (RC.th a)).untop hh
  have htr : ∀ a, a ∉ nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs) →
      ((tr a : ℝ) : WithTop ℝ) = RC.nuHat (RC.th a) := by
    intro a ha
    rw [hmem, not_lt] at ha
    have hne : RC.nuHat (RC.th a) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ha
    simp only [tr, dif_neg hne, WithTop.coe_untop]
  have hsumP := insepEst_sum_fin_add _ _ hmemC hmemT tr
  have hfarR : (∑ a ∈ (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs))ᶜ, tr a) +
      ((nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs)).card *
        (S.maxWeight - 3 * sc.Xs)) ≤ D.a := by
    have e : (∑ a ∈ (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs))ᶜ, RC.nuHat (RC.th a)) =
        ((∑ a ∈ (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs))ᶜ, tr a : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      exact Finset.sum_congr rfl fun a ha => (htr a (Finset.mem_compl.1 ha)).symm
    rw [e, ← WithTop.coe_add] at hp5
    exact WithTop.coe_le_coe.1 hp5
  have hnear1 : 1 ≤ (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs)).card := by
    have hj : (1 : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos D.N_pos D.j0_pos)
    have hpos : (0 : ℝ) < (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs)).card := by
      linarith only [hp1, hj]
    exact Nat.cast_pos.1 hpos
  have hRR' : RSt.R - 100 * sc.Xs = S.maxWeight - 100 * sc.Xs := by rw [hRR]
  have hdegA : (Wl0 * Wl).natDegree = D.W.natDegree + D.W.natDegree := by
    rw [hW0m.natDegree_mul hWlm, hW0deg, hWldeg]
  have hdelta : gaugeDelta = 1 / 10000 := rfl
  have hsub := D.natDegree_sub_le
  rw [hdelta] at hsub
  have e0' : Wl0.map RSt.red = D.W.map PowerSeries.C := hW0red
  have e1' : Wl.map RSt.red = inseparableImage Dt φ pr.c0 c1 D.W := hWlred
  have haW_ : ((2 * D.a : ℝ) : WithTop ℝ) ≤ RSt.nuKO (Wl0 * Wl) := by
    show ((2 * D.a : ℝ) : WithTop ℝ) ≤
      rootGaussValue RSt.nuLow RSt.centre RSt.R ((Wl0 * Wl).map RSt.incl)
    rw [Polynomial.map_mul, two_mul]
    exact insepEst_le_gauss_mul _ _ _ _ _ _ _ hW0nu hWlnu
  have hoW_ : ((2 * (D.a / S.maxWeight) : ℝ) : WithTop ℝ) ≤ RSt.Ord (RSt.redPoly (Wl0 * Wl)) := by
    show ((2 * (D.a / S.maxWeight) : ℝ) : WithTop ℝ) ≤
      rootGaussValue RSt.ord 0 1 ((Wl0 * Wl).map RSt.red)
    rw [Polynomial.map_mul, e0', e1', two_mul]
    exact insepEst_le_gauss_mul _ _ _ _ _ _ _ hW0Ord hWlOrd
  have htv_ : ∀ i, i ∉ nearRoots V thP (S.maxWeight - 100 * sc.Xs) →
      V (thP i) ≤ (((Fin.append tr tr : Fin (D.W.natDegree + D.W.natDegree) → ℝ) i : ℝ) :
        WithTop ℝ) := by
    refine insepEst_forall_fin_add (fun i => i ∉ nearRoots V thP (S.maxWeight - 100 * sc.Xs) →
      V (thP i) ≤ (((Fin.append tr tr : Fin (D.W.natDegree + D.W.natDegree) → ℝ) i : ℝ) :
        WithTop ℝ)) (fun a hi => ?_) (fun a hi => ?_)
    · rw [hmemC] at hi
      simp only [thP, Fin.append_left]
      rw [hvC, htr a hi]
    · rw [hmemT] at hi
      simp only [thP, Fin.append_right]
      have hfar' := hi
      rw [hmem, not_lt] at hfar'
      rw [(hvT a).2 hfar', htr a hi]
  have hcardP' := hcardP
  have hcardR : ((nearRoots V thP (S.maxWeight - 100 * sc.Xs)).card : ℝ) =
      (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs)).card +
        (nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs)).card := by
    rw [hcardP']
    push_cast
    ring
  have hnear_ : 1 ≤ (nearRoots V thP (S.maxWeight - 100 * sc.Xs)).card :=
    le_of_le_of_eq (le_trans hnear1 (Nat.le_add_right _ _)) hcardP'.symm
  have hfar_ : ((D.W.natDegree + D.W.natDegree : ℕ) : ℝ) -
      (nearRoots V thP (S.maxWeight - 100 * sc.Xs)).card ≤
      3 / 100 * (nearRoots V thP (S.maxWeight - 100 * sc.Xs)).card := by
    rw [hcardR]
    push_cast
    linarith only [hp2]
  have hsumP' := hsumP
  have haW'_ : (∑ i ∈ (nearRoots V thP (S.maxWeight - 100 * sc.Xs))ᶜ,
      (Fin.append tr tr : Fin (D.W.natDegree + D.W.natDegree) → ℝ) i) +
      (nearRoots V thP (S.maxWeight - 100 * sc.Xs)).card * (S.maxWeight - 3 * sc.Xs) ≤ 2 * D.a := by
    rw [hsumP', hcardR]
    linarith only [hfarR]
  have hoW'_ : ((D.W.natDegree + D.W.natDegree : ℕ) : ℝ) - 2 * (D.a / S.maxWeight) ≤
      1 / 1000 * (nearRoots V thP (S.maxWeight - 100 * sc.Xs)).card := by
    rw [hcardR]
    have hp1' := hp1
    push_cast at hp1' hsub ⊢
    linarith only [hp1', hsub]
  obtain ⟨KlP, hKsub, hKcard, hKclose⟩ := insepEst_cluster_hom RSt (insepRoots_iota RC)
    S.maxWeight (P.zPrime ep0 : ℝ) hRR hRZ
    (Wl0 * Wl) (hW0m.mul hWlm) hdegA thP hsplitA V hVext sc.Xs hX hR100 (2 * D.a) (2 * (D.a / S.maxWeight)) haW_ hoW_ (Fin.append tr tr)
    htv_ hnear_ hfar_ haW'_ hoW'_
  rw [hcardP] at hKcard
  let Nn := nearRoots RC.nuHat RC.th (S.maxWeight - 100 * sc.Xs)
  let K1 := Nn.filter (fun a => Fin.castAdd D.W.natDegree a ∈ KlP)
  let K2 := Nn.filter (fun a => Fin.natAdd D.W.natDegree a ∈ KlP)
  have hKP : KlP.card ≤ K1.card + K2.card := by
    have hsub2 : KlP ⊆ K1.map (Fin.castAddEmb D.W.natDegree) ∪
        K2.map (Fin.natAddEmb D.W.natDegree) := by
      refine insepEst_forall_fin_add (fun i => i ∈ KlP → i ∈ K1.map (Fin.castAddEmb D.W.natDegree) ∪
        K2.map (Fin.natAddEmb D.W.natDegree)) (fun a hi => ?_) (fun a hi => ?_)
      · exact Finset.mem_union_left _
          (Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨(hmemC a).1 (hKsub hi), hi⟩, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨(hmemT a).1 (hKsub hi), hi⟩, rfl⟩)
    calc KlP.card ≤ (K1.map (Fin.castAddEmb D.W.natDegree) ∪
          K2.map (Fin.natAddEmb D.W.natDegree)).card := Finset.card_le_card hsub2
      _ ≤ (K1.map (Fin.castAddEmb D.W.natDegree)).card +
          (K2.map (Fin.natAddEmb D.W.natDegree)).card := Finset.card_union_le _ _
      _ = K1.card + K2.card := by rw [Finset.card_map, Finset.card_map]
  have hK1N : K1 ⊆ Nn := Finset.filter_subset _ _
  have hK2N : K2 ⊆ Nn := Finset.filter_subset _ _
  have hK1c : (K1.card : ℝ) ≤ Nn.card := by exact_mod_cast Finset.card_le_card hK1N
  have hK2c : (K2.card : ℝ) ≤ Nn.card := by exact_mod_cast Finset.card_le_card hK2N
  have hKPr : (KlP.card : ℝ) ≤ K1.card + K2.card := by exact_mod_cast hKP
  have hKl := RC.Kl_card
  have hN1 : (1 : ℝ) ≤ Nn.card := by exact_mod_cast hnear1
  have hKcard' := hKcard
  push_cast at hKcard'
  have hI1 : (K1 ∩ RC.Kl).Nonempty := by
    refine Finset.inter_nonempty_of_card_lt_card_add_card hK1N RC.Kl_sub ?_
    have : (Nn.card : ℝ) < K1.card + RC.Kl.card := by
      linarith only [hKPr, hK2c, hKl, hKcard', hN1]
    exact_mod_cast this
  have hI2 : (K2 ∩ RC.Kl).Nonempty := by
    refine Finset.inter_nonempty_of_card_lt_card_add_card hK2N RC.Kl_sub ?_
    have : (Nn.card : ℝ) < K2.card + RC.Kl.card := by
      linarith only [hKPr, hK1c, hKl, hKcard', hN1]
    exact_mod_cast this
  obtain ⟨a1, ha1⟩ := hI1
  obtain ⟨a2, ha2⟩ := hI2
  rw [Finset.mem_inter, Finset.mem_filter] at ha1 ha2
  have hmid := hKclose _ ha1.1.2 _ ha2.1.2
  simp only [thP, Fin.append_left, Fin.append_right] at hmid
  have hx : ((S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs : ℝ) : WithTop ℝ) ≤
      V (thC a0 - thC a1) := by
    have e : thC a0 - thC a1 = algebraMap (PowerSeries RC.adj) _ (PowerSeries.C
        ((⟨RC.th a0, Algebra.subset_adjoin ⟨a0, rfl⟩⟩ : RC.adj) -
          ⟨RC.th a1, Algebra.subset_adjoin ⟨a1, rfl⟩⟩)) := by
      simp only [thC, RingHom.map_sub]
    rw [e, insepEst_V_const RC _ V hV]
    exact RC.Kl_close a0 ha0 a1 ha1.2
  have hz : ((S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs : ℝ) : WithTop ℝ) ≤
      V (ψ ⟨RC.th a2, IntermediateField.subset_adjoin _ _ ⟨a2, rfl⟩⟩ -
        ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩) := by
    rw [← RingHom.map_sub, hψ2]
    exact RC.Kl_close a2 ha2.2 a0 ha0
  have hsum : algebraMap (PowerSeries RC.adj) _ (PowerSeries.C ⟨RC.th a0, Algebra.subset_adjoin ⟨a0, rfl⟩⟩) -
      ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩ +
      algebraMap (PowerSeries RC.adj) _ (PowerSeries.map
        (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (inseparableShift Dt φ pr.c0 c1)) =
      (thC a0 - thC a1) + (thC a1 - thT a2) +
        (ψ ⟨RC.th a2, IntermediateField.subset_adjoin _ _ ⟨a2, rfl⟩⟩ -
          ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩) := by
    simp only [thC, thT, δ, insepRoots_iota, RingHom.comp_apply]
    ring
  rw [hsum]
  exact AddValuation.map_le_add _ (AddValuation.map_le_add _ hx hmid) hz

theorem insepEst_V_N0 (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (c : MvPowerSeries (Fin (n + 1)) S.k) (tstar : ℝ) (htR : tstar ≤ S.maxWeight)
    (hnu : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) c)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k)
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0))
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) : WithTop ℝ) ≤
          RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k))) :
    ((tstar + 2 * inseparableZeta P sc / 3 : ℝ) : WithTop ℝ) ≤
      V (insepRoots_iota RC (Dt.conj φ (c1 - pr.c0 - c) - PowerSeries.C (c1 - pr.c0 - c))) := by
  rw [RingHom.comp_apply, hV]
  intro l
  rw [PowerSeries.coeff_map]
  have hext := RC.nuHat_ext
  have hnuS := (P.rootSetting_spec (P.zPrime ep0) pr.c0).2.2.2.2.2.2.2.1
  have hX : 0 < sc.Xs := h.numbers.2.2.2.2.1
  have hζ : 300 * sc.Xs ≤ inseparableZeta P sc := le_max_right _ _
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h0 : PowerSeries.coeff 0 (Dt.conj φ (c1 - pr.c0 - c) - PowerSeries.C (c1 - pr.c0 - c)) = 0 := by
      rw [map_sub, insepEst_constantCoeff_conj, PowerSeries.coeff_zero_C, sub_self]
    rw [h0, map_zero]
    simp
  · have hl' : PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0 - c) - PowerSeries.C (c1 - pr.c0 - c)) =
        PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0 - c)) := by
      rw [map_sub, PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl), sub_zero]
    rw [hl']
    have e1 : ((algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj
        (PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0 - c))) : RC.adj) :
          RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) =
        algebraMap _ _ (PowerSeries.coeff l (Dt.conj φ (c1 - pr.c0 - c))) := rfl
    rw [e1, hext, hnuS]
    have hN0 : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) ≤
        centreValuation (P.vZ (P.zPrime ep0)) (c1 - pr.c0 - c) := by
      refine le_trans (le_min ?_ hnu.le) (AddValuation.map_sub _ _ _)
      exact le_trans (WithTop.coe_le_coe.2 (by linarith only [hX])) (insepEst_nu_c1 h c1 hT2)
    have hT := TauDerivation.le_centreValuation_coeff (P.vZ (P.zPrime ep0)) Dt φ hφ
      (c1 - pr.c0 - c) (S.maxWeight - 100 * sc.Xs) l hN0
    refine le_trans (WithTop.coe_le_coe.2 ?_) hT
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith

theorem RootCluster.le_value_image (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (hT1 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1))
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0))
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (RSt : RootSetting (PowerSeries (MvPowerSeries (Fin (n + 1)) S.k))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) S.K')))
    (hRSt : D.IsTauSetting RSt (Dt.shift + inseparableZeta P sc)
      (inseparableImage Dt φ pr.c0 c1 D.W))
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) :
          WithTop ℝ) ≤ RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
    (ψ : RC.rootField →+* RootClosure (PowerSeries RC.adj))
    (hψ1 : ∀ g : MvPowerSeries (Fin (n + 1)) S.k,
      ψ (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField g) =
        algebraMap (PowerSeries RC.adj) _
          (PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (Dt.conj φ g)))
    (hψ2 : ∀ u : RC.rootField, V (ψ u) = RC.nuHat u)
    (hψ3 : ∀ a, ∃ u : RC.rootField, (u : RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) = RC.th a ∧
        (D.W.map ((algebraMap (PowerSeries RC.adj) (RootClosure (PowerSeries RC.adj))).comp
          ((PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj)).comp
            (Dt.conj φ)))).eval (ψ u) = 0) :
    ((S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs : ℝ) : WithTop ℝ) ≤
      V (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C ⟨RC.th a0, Algebra.subset_adjoin ⟨a0, rfl⟩⟩) -
        ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩ +
        algebraMap (PowerSeries RC.adj) _ (PowerSeries.map
          (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (inseparableShift Dt φ pr.c0 c1))) :=
  insepEst_main_c h RC a0 ha0 φ hφ c1 hc1 hT1 hT2 Dt o hDt RSt hRSt V hV ψ hψ1 hψ2 hψ3

theorem RootCluster.false_of_le_value_image (h : HypZ P sc pr ep0) (RC : RootCluster D)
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
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (hT1 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1))
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0))
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (hmove : PowerSeries.coeff 1 (Dt.tr (IF.A1 : MvPowerSeries (Fin (n + 1)) S.k)) *
        (IF.B1 : MvPowerSeries (Fin (n + 1)) S.k) ≠
      (IF.A1 : MvPowerSeries (Fin (n + 1)) S.k) *
        PowerSeries.coeff 1 (Dt.tr (IF.B1 : MvPowerSeries (Fin (n + 1)) S.k)))
    (V : RealValuation (RootClosure (PowerSeries RC.adj)))
    (hV : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) :
          WithTop ℝ) ≤ RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
    (ψ : RC.rootField →+* RootClosure (PowerSeries RC.adj))
    (hψ1 : ∀ g : MvPowerSeries (Fin (n + 1)) S.k,
      ψ (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.rootField g) =
        algebraMap (PowerSeries RC.adj) _
          (PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (Dt.conj φ g)))
    (hψ2 : ∀ u : RC.rootField, V (ψ u) = RC.nuHat u)
    (hψ3 : ∀ a, ∃ u : RC.rootField, (u : RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) = RC.th a ∧
        (D.W.map ((algebraMap (PowerSeries RC.adj) (RootClosure (PowerSeries RC.adj))).comp
          ((PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj)).comp
            (Dt.conj φ)))).eval (ψ u) = 0)
    (hclose : ((S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs : ℝ) : WithTop ℝ) ≤
      V (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C ⟨RC.th a0, Algebra.subset_adjoin ⟨a0, rfl⟩⟩) -
        ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩ +
        algebraMap (PowerSeries RC.adj) _ (PowerSeries.map
          (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (inseparableShift Dt φ pr.c0 c1)))) :
    False := by
  obtain ⟨-, hZX, hZD, -, hX, hR100, hDe, -⟩ := h.numbers
  have hζ300 : 300 * sc.Xs ≤ inseparableZeta P sc := le_max_right _ _
  have hζle : inseparableZeta P sc ≤ 300 * sc.Xs + 4 * P.deltaLow :=
    max_le (by linarith only [hX, hDe]) (by linarith only [hDe])
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith only [hp2]
  have hN0 := insepEst_V_N0 h RC c tstar htR hnu c1 hT2 Dt φ hφ V hV
  have hdec : algebraMap (PowerSeries RC.adj) _
        (PowerSeries.C ⟨RC.th a0, Algebra.subset_adjoin ⟨a0, rfl⟩⟩) -
      ψ ⟨RC.th a0, IntermediateField.subset_adjoin _ _ ⟨a0, rfl⟩⟩ +
      algebraMap (PowerSeries RC.adj) _ (PowerSeries.map
        (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj) (inseparableShift Dt φ pr.c0 c1)) =
      (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C (insepRoots_thAdj RC a0 c)) -
        ψ (insepRoots_thField RC a0 c)) +
      insepRoots_iota RC (Dt.conj φ (c1 - pr.c0 - c) - PowerSeries.C (c1 - pr.c0 - c)) := by
    simp only [insepRoots_thAdj, insepRoots_thField, RingHom.map_sub, hψ1, inseparableShift,
      insepRoots_iota, RingHom.comp_apply, PowerSeries.map_C]
    ring
  rw [hdec] at hclose
  have hA : ((min (S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs)
      (tstar + 2 * inseparableZeta P sc / 3) : ℝ) : WithTop ℝ) ≤
      V (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C (insepRoots_thAdj RC a0 c)) -
        ψ (insepRoots_thField RC a0 c)) := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : V (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C (insepRoots_thAdj RC a0 c)) -
        ψ (insepRoots_thField RC a0 c)) <
        V (insepRoots_iota RC (Dt.conj φ (c1 - pr.c0 - c) - PowerSeries.C (c1 - pr.c0 - c))) :=
      lt_of_lt_of_le (lt_of_lt_of_le hlt (WithTop.coe_le_coe.2 (min_le_right _ _))) hN0
    rw [AddValuation.map_add_eq_of_lt_left V h1] at hclose
    exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hlt (WithTop.coe_le_coe.2 (min_le_left _ _)))
      hclose) (lt_irrefl _)
  have hLo := RC.insepLower_G0_ge h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ IF Dt V hV ψ hψ1
    hψ2 _ hA (min_le_left _ _)
  have hUp := RC.insepUpper_G0_le h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ IF he Dt o hDt
    hmove V hV
  have hcomb := WithTop.coe_le_coe.1 (le_trans hLo hUp)

  have hk87 := (RC.card_bounds h).1
  have hkkr : (IF.kk : ℝ) * p ≤ D.W.natDegree := by
    have h1 : IF.kk * p ≤ IF.kk * p ^ IF.e :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he) p)
    exact_mod_cast le_trans h1 IF.le_natDegree
  have hkk0 : (0 : ℝ) ≤ IF.kk := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ RC.Kl.card := Nat.cast_nonneg _
  have hkp : 87 / 100 * ((IF.kk : ℝ) * p) < RC.Kl.card := by linarith only [hkkr, hk87]
  have hζpos : 0 < inseparableZeta P sc := by linarith only [hζ300, hX]

  have ha1 : 174 / 100 * (IF.kk : ℝ) < RC.Kl.card := by
    have : 2 * (IF.kk : ℝ) ≤ IF.kk * p := by nlinarith only [hp2, hkk0]
    linarith only [this, hkp]
  have ha2 : 174 / 100 * ((IF.kk : ℝ) * inseparableZeta P sc) <
      (RC.Kl.card : ℝ) * inseparableZeta P sc := by
    have := mul_lt_mul_of_pos_right ha1 hζpos
    linarith only [this]

  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = P.deltaLow / p := ⟨_, rfl⟩
  have hDeu : P.deltaLow = u * p := by rw [hu, div_mul_cancel₀ _ hp0.ne']
  have hu0 : 0 ≤ u := hu ▸ div_nonneg hDe hp0.le
  have hZ2 : 200 * sc.Xs + 180 * u ≤ (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs := by
    rw [hu]
    have hz : ((P.zPrime ep0 : ℝ≥0) : ℝ) = (P.Z0 : ℝ) - ep0 := by
      rw [zPrime, Real.coe_toNNReal _ (by linarith only [hZX, hX])]
    rw [hz]
    linarith only [hZX, hZD]
  have hb1 : (IF.kk : ℝ) * inseparableZeta P sc ≤
      (IF.kk : ℝ) * (300 * sc.Xs + 4 * P.deltaLow) := mul_le_mul_of_nonneg_left hζle hkk0
  have hb2 : 2 * ((IF.kk : ℝ) * sc.Xs) ≤ (IF.kk : ℝ) * p * sc.Xs := by
    have := mul_nonneg (mul_nonneg hkk0 hX.le) (sub_nonneg.2 hp2)
    linarith only [this]
  have hkp' : (IF.kk : ℝ) * p < (RC.Kl.card : ℝ) * (100 / 87) := by linarith only [hkp]
  have hb3 : (IF.kk : ℝ) * p * sc.Xs < (RC.Kl.card : ℝ) * (100 / 87) * sc.Xs :=
    mul_lt_mul_of_pos_right hkp' hX
  have hb4 : (IF.kk : ℝ) * p * u ≤ (RC.Kl.card : ℝ) * (100 / 87) * u :=
    mul_le_mul_of_nonneg_right hkp'.le hu0
  have hb5 : (RC.Kl.card : ℝ) * (200 * sc.Xs + 180 * u) ≤
      (RC.Kl.card : ℝ) * ((P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs) :=
    mul_le_mul_of_nonneg_left hZ2 hk0
  have hb6 : (IF.kk : ℝ) * (300 * sc.Xs + 4 * P.deltaLow) =
      300 * ((IF.kk : ℝ) * sc.Xs) + 4 * ((IF.kk : ℝ) * p * u) := by
    rw [hDeu]; ring
  have hkX : 0 ≤ (RC.Kl.card : ℝ) * sc.Xs := mul_nonneg hk0 hX.le
  have hku : 0 ≤ (RC.Kl.card : ℝ) * u := mul_nonneg hk0 hu0
  have hb : (IF.kk : ℝ) * inseparableZeta P sc <
      (RC.Kl.card : ℝ) * ((P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs) := by
    nlinarith only [hb1, hb2, hb3, hb4, hb5, hb6, hkX, hku]

  rcases min_cases (S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs)
      (tstar + 2 * inseparableZeta P sc / 3) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at hcomb
    have : (RC.Kl.card : ℝ) * ((P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs) ≤
        (RC.Kl.card : ℝ) * (S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs - tstar) :=
      mul_le_mul_of_nonneg_left (by linarith only [htR]) hk0
    nlinarith only [hcomb, hb, this]
  · rw [hm] at hcomb
    have := mul_nonneg hkk0 hζpos.le
    nlinarith only [hcomb, ha2, this]

theorem RootCluster.false_of_e_pos (h : HypZ P sc pr ep0) (RC : RootCluster D)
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
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (hT1 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1))
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0)) : False := by
  obtain ⟨Dt, o, hDt, hmove⟩ := inseparable_exists_tauDerivation (p := p)
    (P.vZ (P.zPrime ep0)).w (P.vZ (P.zPrime ep0)).nonneg IF.A1 IF.B1 IF.B1_ne_zero (IF.not_pow he)
  obtain ⟨RSt, hRSt⟩ := D.exists_tauSetting h φ hφ c1 hc1 hT1 hT2 Dt o hDt
  have hX : 0 < sc.Xs := h.numbers.2.2.2.2.1
  have hζ : 0 < inseparableZeta P sc := by
    have h1 : 300 * sc.Xs ≤ inseparableZeta P sc := le_max_right _ _
    linarith
  have ht : 0 < Dt.shift + inseparableZeta P sc := by
    have := Dt.shift_nonneg
    linarith
  obtain ⟨hnn, hfin⟩ := RC.nuHat_adj h
  obtain ⟨Vpre, hVpre, hVfin⟩ := tauDerivation_exists_tauValuation _ hnn hfin _ ht
  obtain ⟨V, hV⟩ := rootGaussValue_exists_extension Vpre hVfin
  have hV' : ∀ (G : PowerSeries RC.adj) (s : ℝ),
      (s : WithTop ℝ) ≤ V (algebraMap (PowerSeries RC.adj) _ G) ↔
        ∀ l : ℕ, ((s - l * (Dt.shift + inseparableZeta P sc) : ℝ) :
          WithTop ℝ) ≤ RC.nuHat ((PowerSeries.coeff l G : RC.adj) :
            RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) := by
    intro G s
    rw [hV]
    exact hVpre G s
  have hC : ∀ i, 0 < (P.vZ (P.zPrime ep0)).w i := fun i =>
    add_pos_of_pos_of_nonneg (P.b_pos i) (P.zPrime ep0).2
  have hnuHat : ∀ g, RC.nuHat (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) _ g) =
      centreValuation (P.vZ (P.zPrime ep0)) g := fun g => by
    rw [RC.nuHat_ext g, (P.rootSetting_spec _ _).2.2.2.2.2.2.2.1]
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := tauDerivation_exists_extension (P.vZ (P.zPrime ep0)) hC Dt φ hφ
    _ hζ RC.nuHat hnuHat D.W D.isWeierstrass.1 RC.th RC.th_spec RC.adj rfl RC.rootField rfl V hV'
  exact RC.false_of_le_value_image h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ IF he c1 hc1 hT1 hT2
    Dt o hDt hmove V hV' ψ hψ1 hψ2 hψ3
    (RC.le_value_image h a0 ha0 φ hφ c1 hc1 hT1 hT2 Dt o hDt RSt hRSt V hV' ψ hψ1 hψ2 hψ3)

end ProjectedData

end LimitLemma

end LargeCharacteristic
