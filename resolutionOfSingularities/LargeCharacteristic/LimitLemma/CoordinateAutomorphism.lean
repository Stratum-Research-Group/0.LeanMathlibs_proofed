import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.LimitLemma.AdicSubstitution

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem coordinates_red_eq_zero {g : S.Lam} (hg : S.red g = 0) :
    ∃ h : S.Lam, g = C PowerSeries.X * h := by
  have hc : ∀ e, PowerSeries.X ∣ coeff e g := by
    intro e
    rw [PowerSeries.X_dvd_iff]
    have := congrArg (coeff e) hg
    simpa [red, coeff_map] using this
  choose q hq using hc
  let w : S.Lam := fun e => q e
  have hw : ∀ e, coeff e w = q e := fun _ => rfl
  refine ⟨w, MvPowerSeries.ext fun e => ?_⟩
  rw [coeff_C_mul, hq e, hw]

theorem coordinates_C_mul_eq_zero {r : PowerSeries S.k} (hr : r ≠ 0) {a : S.Lam}
    (h : C r * a = 0) : a = 0 := by
  refine MvPowerSeries.ext fun e => ?_
  have := congrArg (coeff e) h
  rw [coeff_C_mul, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.1 this).resolve_left hr

theorem coordinates_redPow_eq_zero_iff (j : ℕ) (f : S.Lam) :
    AdicSubst.redPow (Ideal.span {PowerSeries.X}) j f = 0 ↔
      ∃ w : S.Lam, f = C (PowerSeries.X ^ j) * w := by
  constructor
  · intro h
    have hc : ∀ e, PowerSeries.X ^ j ∣ coeff e f := by
      intro e
      have := congrArg (coeff e) h
      rw [AdicSubst.redPow, coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      exact this
    choose q hq using hc
    let w : S.Lam := fun e => q e
    have hw : ∀ e, coeff e w = q e := fun _ => rfl
    refine ⟨w, MvPowerSeries.ext fun e => ?_⟩
    rw [coeff_C_mul, hq e, hw]
  · rintro ⟨w, rfl⟩
    refine MvPowerSeries.ext fun e => ?_
    rw [AdicSubst.redPow, coeff_map, coeff_C_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem coordinates_bijective_of_red {Φ : S.Lam →+* S.Lam} (hΦC : ∀ r, Φ (C r) = C r)
    (ψ : S.Ser →+* S.Ser) (hψ : Function.Bijective ψ) (hred : ∀ g, S.red (Φ g) = ψ (S.red g)) :
    Function.Bijective Φ := by
  classical
  have hlin : ∀ r g, Φ (C r * g) = C r * Φ g := fun r g => by rw [map_mul, hΦC]
  have hXj : ∀ j : ℕ, (PowerSeries.X : PowerSeries S.k) ^ j ≠ 0 :=
    fun j => pow_ne_zero _ PowerSeries.X_ne_zero
  constructor
  · rw [injective_iff_map_eq_zero]
    intro g hg
    have hall : ∀ j : ℕ, ∃ h : S.Lam, g = C (PowerSeries.X ^ j) * h := by
      intro j
      induction j with
      | zero => exact ⟨g, by simp⟩
      | succ j ih =>
        obtain ⟨h, rfl⟩ := ih
        rw [hlin] at hg
        have hΦh := S.coordinates_C_mul_eq_zero (hXj j) hg
        have hrh : S.red h = 0 := by
          apply hψ.1
          rw [← hred, hΦh, map_zero, map_zero]
        obtain ⟨h', rfl⟩ := S.coordinates_red_eq_zero hrh
        exact ⟨h', by rw [← mul_assoc, ← map_mul, ← pow_succ]⟩
    refine AdicSubst.eq_of_redPow_eq (Ideal.span {PowerSeries.X}) fun j => ?_
    rw [map_zero]
    exact (S.coordinates_redPow_eq_zero_iff j g).2 (hall j)
  · intro h
    let lift : S.Ser → S.Lam := fun u => MvPowerSeries.map (PowerSeries.C) u
    have hlift : ∀ u, S.red (lift u) = u := by
      intro u
      refine MvPowerSeries.ext fun e => ?_
      simp [red, lift]
    let pre : S.Ser → S.Ser := Function.surjInv hψ.2
    have hpre : ∀ u, ψ (pre u) = u := Function.surjInv_eq hψ.2
    let corr : S.Lam → S.Lam := fun r => lift (pre (S.red r))
    have hstep : ∀ r, ∃ r' : S.Lam, r - Φ (corr r) = C PowerSeries.X * r' := fun r =>
      S.coordinates_red_eq_zero (by rw [map_sub, hred, hlift, hpre, sub_self])
    choose next hnext using hstep
    let rs : ℕ → S.Lam := fun j => Nat.rec h (fun _ r => next r) j
    let gs : ℕ → S.Lam := fun j => Nat.rec 0 (fun i g => g + C (PowerSeries.X ^ i) * corr (rs i)) j
    have hrs : ∀ j, rs (j + 1) = next (rs j) := fun j => rfl
    have hgs : ∀ j, gs (j + 1) = gs j + C (PowerSeries.X ^ j) * corr (rs j) := fun j => rfl
    have hinv : ∀ j, h - Φ (gs j) = C (PowerSeries.X ^ j) * rs j := by
      intro j
      induction j with
      | zero => simp [gs, rs]
      | succ j ih =>
        rw [hgs, map_add, hlin, sub_add_eq_sub_sub, ih, ← mul_sub, hnext, hrs, ← mul_assoc,
          ← map_mul, ← pow_succ]
    have hcomp : ∀ j m, j ≤ m → AdicSubst.redPow (Ideal.span {PowerSeries.X}) j (gs m) =
        AdicSubst.redPow (Ideal.span {PowerSeries.X}) j (gs j) := by
      intro j m hjm
      induction m, hjm using Nat.le_induction with
      | base => rfl
      | succ m hjm ih =>
        rw [hgs, map_add, ih, add_eq_left, S.coordinates_redPow_eq_zero_iff]
        refine ⟨C (PowerSeries.X ^ (m - j)) * corr (rs m), ?_⟩
        rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel' hjm]
    obtain ⟨G, hG⟩ := AdicSubst.exists_redPow_eq (Ideal.span {PowerSeries.X})
      (fun j => AdicSubst.redPow (Ideal.span {PowerSeries.X}) j (gs j)) fun j m hjm => by
        rw [← hcomp j m hjm, AdicSubst.redPow, AdicSubst.redPow, MvPowerSeries.map_map,
          Ideal.Quotient.factor_comp_mk]
    refine ⟨G, AdicSubst.eq_of_redPow_eq (Ideal.span {PowerSeries.X}) fun j => ?_⟩
    have h1 : AdicSubst.redPow (Ideal.span {PowerSeries.X}) j (G - gs j) = 0 := by
      rw [map_sub, hG, sub_self]
    obtain ⟨w, hw⟩ := (S.coordinates_redPow_eq_zero_iff j _).1 h1
    have h2 : Φ G = Φ (gs j) + C (PowerSeries.X ^ j) * Φ w := by
      rw [← hlin, ← hw, ← map_add, add_sub_cancel]
    have h3 : h = Φ (gs j) + C (PowerSeries.X ^ j) * rs j := by
      rw [← hinv, add_sub_cancel]
    rw [h2, h3, map_add, map_add, (S.coordinates_redPow_eq_zero_iff j _).2 ⟨_, rfl⟩,
      (S.coordinates_redPow_eq_zero_iff j _).2 ⟨_, rfl⟩]

theorem coordinates_exists_algEquiv {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) :
    ∃ φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam, ∀ i, φ (X i) = Xc i := by
  have hc0 : ∀ i, PowerSeries.constantCoeff (constantCoeff (Xc i)) = 0 := by
    intro i
    have := mem_seriesMaximalIdeal.1 (hX.mem_maximalIdeal i)
    simpa [red, constantCoeff_map] using this
  obtain ⟨Φ, hΦC, hΦX⟩ := AdicSubst.exists_ringHom (A := PowerSeries S.k)
    (Ideal.span {PowerSeries.X}) Xc fun i => ⟨1, by
      rw [pow_one, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact hc0 i⟩
  have hΦC' : ∀ r, Φ (C r) = C r := fun r => by rw [hΦC]; rfl
  obtain ⟨φ0, hφ0⟩ := (isParameters_iff_isStraightenable _).1 hX
  let ψ : S.Ser →+* S.Ser := φ0.symm.toRingEquiv.toRingHom
  have hψX : ∀ i, ψ (X i) = S.red (Xc i) := fun i => by
    show φ0.symm (X i) = _
    rw [AlgEquiv.symm_apply_eq, hφ0]
  have hred : ∀ g, S.red (Φ g) = ψ (S.red g) := by
    have := AdicSubst.ringHom_eq_of_isNilpotent (S.red.comp Φ) (ψ.comp S.red)
      (fun r => by
        rw [RingHom.comp_apply, RingHom.comp_apply, hΦC', red, map_C]
        show _ = φ0.symm (algebraMap S.k S.Ser _)
        rw [AlgEquiv.commutes]
        rfl)
      (fun i => by rw [RingHom.comp_apply, RingHom.comp_apply, hΦX, red, map_X, hψX]; rfl)
      (fun i => by
        rw [RingHom.comp_apply, hΦX]
        rw [mem_seriesMaximalIdeal.1 (hX.mem_maximalIdeal i)]
        exact IsNilpotent.zero)
    exact fun g => RingHom.congr_fun this g
  have hbij := S.coordinates_bijective_of_red hΦC' ψ φ0.symm.bijective hred
  let Φa : S.Lam →ₐ[PowerSeries S.k] S.Lam :=
    { Φ with commutes' := fun r => hΦC' r }
  exact ⟨AlgEquiv.ofBijective Φa hbij, fun i => hΦX i⟩

end Setting

end LimitLemma

end LargeCharacteristic

end
