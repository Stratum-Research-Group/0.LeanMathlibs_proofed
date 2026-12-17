import LargeCharacteristic.Invariant.Defs

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ τ ρ k κ K : Type*} [Fintype σ] [Fintype τ] [Fintype ρ] [Field k] [Field κ] [Field K]

def specUnivOrderIdeal (ρ K : Type*) [Field K] (N : ℕ) : Ideal (MvPowerSeries ρ K) where
  carrier := {f | (N : ℕ∞) ≤ f.order}
  add_mem' := fun {f g} hf hg => le_trans (le_min hf hg) min_order_le_add
  zero_mem' := by simp [order_zero]
  smul_mem' := fun c f hf => le_trans (le_trans hf le_add_self) le_order_mul

theorem specUniv_mem_orderIdeal {N : ℕ} {f : MvPowerSeries ρ K} :
    f ∈ specUnivOrderIdeal ρ K N ↔ (N : ℕ∞) ≤ f.order := Iff.rfl

theorem specUniv_orderIdeal_mul (a b : ℕ) :
    specUnivOrderIdeal ρ K a * specUnivOrderIdeal ρ K b ≤ specUnivOrderIdeal ρ K (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg
  rw [specUniv_mem_orderIdeal] at hf hg ⊢
  push_cast
  exact le_trans (add_le_add hf hg) le_order_mul

theorem specUniv_orderIdeal_one :
    specUnivOrderIdeal ρ K 1 = seriesMaximalIdeal ρ K := by
  ext f
  rw [specUniv_mem_orderIdeal, mem_seriesMaximalIdeal, ← order_ne_zero_iff_constCoeff_eq_zero]
  simp [Order.one_le_iff_ne_zero]

theorem specUniv_pow_le (N : ℕ) :
    seriesMaximalIdeal ρ K ^ N ≤ specUnivOrderIdeal ρ K N := by
  induction N with
  | zero =>
    intro f _
    show ((0 : ℕ) : ℕ∞) ≤ f.order
    simp
  | succ N ih =>
    rw [pow_succ]
    exact le_trans (Ideal.mul_mono ih specUniv_orderIdeal_one.ge) (specUniv_orderIdeal_mul N 1)

theorem specUniv_eq_zero_of_forall {f : MvPowerSeries ρ K}
    (h : ∀ N, f ∈ specUnivOrderIdeal ρ K N) : f = 0 := by
  ext d
  rw [coeff_zero]
  apply coeff_of_lt_order
  have := (specUniv_mem_orderIdeal).mp (h (d.degree + 1))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) this

theorem specUniv_isUnit_of_constantCoeff {f : MvPowerSeries ρ K} (hf : constantCoeff f ≠ 0) :
    IsUnit f := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  exact hf.isUnit

theorem specUniv_exists (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (rh : MvPowerSeries σ k →+* MvPowerSeries ρ K) (hq : ∀ g ∈ q, rh g ∈ seriesMaximalIdeal ρ K)
    (hu : ∀ g ∉ q, constantCoeff (rh g) ≠ 0) :
    ∃ β : MvPowerSeries τ κ →+* MvPowerSeries ρ K, β.comp θ = rh ∧
      (∀ y ∈ seriesMaximalIdeal τ κ, β y ∈ seriesMaximalIdeal ρ K) ∧
      seriesMaximalIdeal τ κ = Ideal.map θ q := by
  classical
  obtain ⟨hcomap, hθn⟩ := hθ
  have hunit : ∀ s ∉ q, IsUnit (rh s) := fun s hs => specUniv_isUnit_of_constantCoeff (hu s hs)
  have hprime : ∀ s s', s ∉ q → s' ∉ q → s * s' ∉ q := fun s s' hs hs' h =>
    (Ideal.IsPrime.mem_or_mem ‹q.IsPrime› h).elim hs hs'
  have hone : (1 : MvPowerSeries σ k) ∉ q := (Ideal.ne_top_iff_one q).mp (Ideal.IsPrime.ne_top ‹_›)
  have hqN : ∀ N, ∀ g ∈ q ^ N, rh g ∈ specUnivOrderIdeal ρ K N := by
    intro N g hg
    have h1 : Ideal.map rh q ≤ seriesMaximalIdeal ρ K :=
      Ideal.map_le_iff_le_comap.mpr (fun g hg => hq g hg)
    have h2 : Ideal.map rh (q ^ N) ≤ specUnivOrderIdeal ρ K N := by
      rw [Ideal.map_pow]; exact (Ideal.pow_right_mono h1 N).trans (specUniv_pow_le N)
    exact h2 (Ideal.mem_map_of_mem rh hg)
  choose A Sx hSx hAS using fun N (y : MvPowerSeries τ κ) => (hθn N).1 y
  let app : MvPowerSeries σ k → MvPowerSeries σ k → MvPowerSeries ρ K :=
    fun a s => rh a * Ring.inverse (rh s)
  have hwd : ∀ N y a s a' s', s ∉ q → θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ N → s' ∉ q →
      θ s' * y - θ a' ∈ seriesMaximalIdeal τ κ ^ N →
      app a s - app a' s' ∈ specUnivOrderIdeal ρ K N := by
    intro N y a s a' s' hs h hs' h'
    have h1 : θ (s' * a - s * a') ∈ seriesMaximalIdeal τ κ ^ N := by
      have : θ (s' * a - s * a') = θ s * (θ s' * y - θ a') - θ s' * (θ s * y - θ a) := by
        rw [map_sub, map_mul, map_mul]; ring
      rw [this]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_left _ _ h)
    obtain ⟨t, ht, htq⟩ := ((hθn N).2 _).mp h1
    have h2 : rh t * rh (s' * a - s * a') ∈ specUnivOrderIdeal ρ K N := by
      rw [← map_mul]; exact hqN N _ htq
    have h3 : rh (s' * a - s * a') ∈ specUnivOrderIdeal ρ K N := by
      have := Ideal.mul_mem_left (specUnivOrderIdeal ρ K N) (Ring.inverse (rh t)) h2
      rwa [← mul_assoc, Ring.inverse_mul_cancel _ (hunit t ht), one_mul] at this
    have e1 := Ring.mul_inverse_cancel _ (hunit s hs)
    have e2 := Ring.mul_inverse_cancel _ (hunit s' hs')
    have h4 : app a s - app a' s' =
        Ring.inverse (rh s) * Ring.inverse (rh s') * rh (s' * a - s * a') := by
      simp only [app, map_sub, map_mul]
      linear_combination (-(Ring.inverse (rh s) * rh a)) * e2 + (Ring.inverse (rh s') * rh a') * e1
    rw [h4]; exact Ideal.mul_mem_left _ _ h3
  let β0 : MvPowerSeries τ κ → MvPowerSeries ρ K := fun y d =>
    coeff d (app (A (d.degree + 1) y) (Sx (d.degree + 1) y))
  have hspec : ∀ N y a s, s ∉ q → θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ N →
      β0 y - app a s ∈ specUnivOrderIdeal ρ K N := by
    intro N y a s hs h
    rw [specUniv_mem_orderIdeal]
    apply nat_le_order
    intro d hd
    have hle : d.degree + 1 ≤ N := hd
    have hw := hwd (d.degree + 1) y _ _ a s (hSx _ y) (hAS _ y) hs (Ideal.pow_le_pow_right hle h)
    have := coeff_of_lt_order (f := app (A (d.degree + 1) y) (Sx (d.degree + 1) y) - app a s)
      (d := d) (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _)
        ((specUniv_mem_orderIdeal).mp hw))
    rw [map_sub] at this ⊢
    exact this
  have hsmall : ∀ y : MvPowerSeries τ κ, θ 1 * y - θ (0 : MvPowerSeries σ k) ∈
      seriesMaximalIdeal τ κ ^ 0 := fun y => by simp
  let β : MvPowerSeries τ κ →+* MvPowerSeries ρ K :=
    { toFun := β0
      map_one' := by
        apply sub_eq_zero.mp
        apply specUniv_eq_zero_of_forall
        intro N
        have := hspec N 1 1 1 hone (by simp)
        simpa [app, Ring.inverse_one] using this
      map_mul' := fun y y' => by
        apply sub_eq_zero.mp
        apply specUniv_eq_zero_of_forall
        intro N
        have hss := hprime _ _ (hSx N y) (hSx N y')
        have hv : θ (Sx N y * Sx N y') * (y * y') - θ (A N y * A N y') ∈
            seriesMaximalIdeal τ κ ^ N := by
          have : θ (Sx N y * Sx N y') * (y * y') - θ (A N y * A N y') =
              θ (Sx N y') * y' * (θ (Sx N y) * y - θ (A N y)) +
                θ (A N y) * (θ (Sx N y') * y' - θ (A N y')) := by
            rw [map_mul, map_mul]; ring
          rw [this]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hAS N y)) (Ideal.mul_mem_left _ _ (hAS N y'))
        have e := hspec N (y * y') _ _ hss hv
        have e1 := hspec N y _ _ (hSx N y) (hAS N y)
        have e2 := hspec N y' _ _ (hSx N y') (hAS N y')
        have hid : app (A N y * A N y') (Sx N y * Sx N y') = app (A N y) (Sx N y) * app (A N y') (Sx N y') := by
          have f1 := Ring.mul_inverse_cancel _ (hunit _ (hSx N y))
          have f2 := Ring.mul_inverse_cancel _ (hunit _ (hSx N y'))
          have f3 := Ring.mul_inverse_cancel _ (hunit _ hss)
          simp only [app, map_mul] at f3 ⊢
          linear_combination
            (-(rh (A N y) * rh (A N y') * Ring.inverse (rh (Sx N y) * rh (Sx N y')))) * f1 -
            (rh (A N y) * rh (A N y') * Ring.inverse (rh (Sx N y) * rh (Sx N y')) * rh (Sx N y) *
              Ring.inverse (rh (Sx N y))) * f2 +
            (rh (A N y) * rh (A N y') * Ring.inverse (rh (Sx N y)) * Ring.inverse (rh (Sx N y'))) * f3
        have : β0 (y * y') - β0 y * β0 y' =
            (β0 (y * y') - app (A N y * A N y') (Sx N y * Sx N y')) -
              ((β0 y - app (A N y) (Sx N y)) * β0 y' +
                app (A N y) (Sx N y) * (β0 y' - app (A N y') (Sx N y'))) := by
          rw [hid]; ring
        rw [this]
        exact sub_mem e (add_mem (Ideal.mul_mem_right _ _ e1) (Ideal.mul_mem_left _ _ e2))
      map_zero' := by
        apply specUniv_eq_zero_of_forall
        intro N
        have := hspec N 0 0 1 hone (by simp)
        simpa [app] using this
      map_add' := fun y y' => by
        apply sub_eq_zero.mp
        apply specUniv_eq_zero_of_forall
        intro N
        have hss := hprime _ _ (hSx N y) (hSx N y')
        have hv : θ (Sx N y * Sx N y') * (y + y') -
            θ (A N y * Sx N y' + A N y' * Sx N y) ∈ seriesMaximalIdeal τ κ ^ N := by
          have : θ (Sx N y * Sx N y') * (y + y') - θ (A N y * Sx N y' + A N y' * Sx N y) =
              θ (Sx N y') * (θ (Sx N y) * y - θ (A N y)) +
                θ (Sx N y) * (θ (Sx N y') * y' - θ (A N y')) := by
            rw [map_mul, map_add, map_mul, map_mul]; ring
          rw [this]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hAS N y)) (Ideal.mul_mem_left _ _ (hAS N y'))
        have e := hspec N (y + y') _ _ hss hv
        have e1 := hspec N y _ _ (hSx N y) (hAS N y)
        have e2 := hspec N y' _ _ (hSx N y') (hAS N y')
        have hid : app (A N y * Sx N y' + A N y' * Sx N y) (Sx N y * Sx N y') =
            app (A N y) (Sx N y) + app (A N y') (Sx N y') := by
          have f1 := Ring.mul_inverse_cancel _ (hunit _ (hSx N y))
          have f2 := Ring.mul_inverse_cancel _ (hunit _ (hSx N y'))
          have f3 := Ring.mul_inverse_cancel _ (hunit _ hss)
          simp only [app, map_mul, map_add] at f3 ⊢
          linear_combination
            (rh (A N y) * Ring.inverse (rh (Sx N y))) * f3 -
            (rh (A N y) * rh (Sx N y') * Ring.inverse (rh (Sx N y) * rh (Sx N y'))) * f1 +
            (rh (A N y') * Ring.inverse (rh (Sx N y'))) * f3 -
            (rh (A N y') * rh (Sx N y) * Ring.inverse (rh (Sx N y) * rh (Sx N y'))) * f2
        have : β0 (y + y') - (β0 y + β0 y') =
            (β0 (y + y') - app (A N y * Sx N y' + A N y' * Sx N y) (Sx N y * Sx N y')) -
              (β0 y - app (A N y) (Sx N y)) - (β0 y' - app (A N y') (Sx N y')) := by
          rw [hid]; ring
        rw [this]
        exact sub_mem (sub_mem e e1) e2 }
  have hβ : ∀ y, β y = β0 y := fun _ => rfl
  refine ⟨β, ?_, ?_, ?_⟩
  · refine RingHom.ext fun g => sub_eq_zero.mp (specUniv_eq_zero_of_forall fun N => ?_)
    have := hspec N (θ g) g 1 hone (by simp)
    show β0 (θ g) - rh g ∈ _
    simpa [app, Ring.inverse_one] using this
  · intro y hy
    have hA1 := hAS 1 y
    rw [pow_one] at hA1
    have ha : A 1 y ∈ q := by
      rw [← hcomap]
      show θ (A 1 y) ∈ seriesMaximalIdeal τ κ
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (θ (Sx 1 y)) hy) hA1
      simpa using this
    have h1 := hspec 1 y (A 1 y) (Sx 1 y) (hSx 1 y) (hAS 1 y)
    have h2 : app (A 1 y) (Sx 1 y) ∈ specUnivOrderIdeal ρ K 1 := by
      rw [specUniv_orderIdeal_one]; exact Ideal.mul_mem_right _ _ (hq _ ha)
    rw [← specUniv_orderIdeal_one, hβ]
    have := add_mem h1 h2
    simpa using this
  · apply le_antisymm
    · apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (I := seriesMaximalIdeal τ κ)
      · intro x hx
        rw [Ideal.mem_jacobson_bot]
        intro y
        apply specUniv_isUnit_of_constantCoeff
        rw [mem_seriesMaximalIdeal] at hx
        simp [hx]
      · intro y hy
        have hA2 := hAS 2 y
        have hθs : IsUnit (θ (Sx 2 y)) := by
          apply specUniv_isUnit_of_constantCoeff
          intro h
          apply hSx 2 y
          rw [← hcomap]
          exact (mem_seriesMaximalIdeal).mpr h
        have ha : A 2 y ∈ q := by
          rw [← hcomap]
          show θ (A 2 y) ∈ seriesMaximalIdeal τ κ
          have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (θ (Sx 2 y)) hy)
            (Ideal.pow_le_self two_ne_zero hA2)
          simpa using this
        obtain ⟨v, hv⟩ := hθs
        have hy' : y = ↑v⁻¹ * θ (A 2 y) + ↑v⁻¹ * (θ (Sx 2 y) * y - θ (A 2 y)) := by
          rw [← hv, mul_sub, ← mul_assoc, Units.inv_mul, one_mul]; ring
        rw [hy']
        apply Submodule.add_mem_sup
        · exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem θ ha)
        · rw [Ideal.smul_eq_mul, ← pow_two]
          exact Ideal.mul_mem_left _ _ hA2
    · rw [Ideal.map_le_iff_le_comap, hcomap]

def specLamFun (R : Type*) [CommRing R] (n : ℕ) (g : MvPowerSeries (Fin n) (PowerSeries R)) :
    MvPowerSeries (Option (Fin n)) R :=
  fun d => PowerSeries.coeff (d none) (coeff d.some g)

def specLamInv (R : Type*) [CommRing R] (n : ℕ) (b : MvPowerSeries (Option (Fin n)) R) :
    MvPowerSeries (Fin n) (PowerSeries R) :=
  fun x => PowerSeries.mk fun m => coeff (x.optionElim m) b

theorem specLam_coeff_fun {R : Type*} [CommRing R] {n : ℕ}
    (g : MvPowerSeries (Fin n) (PowerSeries R)) (d : Option (Fin n) →₀ ℕ) :
    coeff d (specLamFun R n g) = PowerSeries.coeff (d none) (coeff d.some g) := rfl

theorem specLam_coeff_inv {R : Type*} [CommRing R] {n : ℕ}
    (b : MvPowerSeries (Option (Fin n)) R) (x : Fin n →₀ ℕ) (m : ℕ) :
    PowerSeries.coeff m (coeff x (specLamInv R n b)) = coeff (x.optionElim m) b := by
  show PowerSeries.coeff m (PowerSeries.mk fun m => coeff (x.optionElim m) b) = _
  rw [PowerSeries.coeff_mk]

theorem specLam_fun_mul {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPowerSeries (Fin n) (PowerSeries R)) :
    specLamFun R n (f * g) = specLamFun R n f * specLamFun R n g := by
  classical
  ext d
  simp only [specLam_coeff_fun, coeff_mul, PowerSeries.coeff_mul, map_sum, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun y _ ↦ ⟨(y.1.some, y.2.some), (y.1 none, y.2 none)⟩) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    rw [← hy]
    exact ⟨by ext i; simp, by simp⟩
  · intro y _ y' _ h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    ext t <;> cases t
    all_goals simp_all [Finsupp.ext_iff]
  · rintro ⟨⟨u, v⟩, ⟨m, m'⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    refine ⟨(u.optionElim m, v.optionElim m'), ?_, ?_⟩
    · simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      obtain ⟨h1, h2⟩ := h
      ext t
      cases t with
      | none => simpa using h2
      | some i => simpa using congrArg (fun f => f i) h1
    · simp
  · intro y _
    rfl

theorem specLam_exists_equiv (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : MvPowerSeries (Fin n) (PowerSeries R) ≃+* MvPowerSeries (Option (Fin n)) R,
      ∀ (g : MvPowerSeries (Fin n) (PowerSeries R)) (d : Option (Fin n) →₀ ℕ),
        coeff d (e g) = PowerSeries.coeff (d none) (coeff d.some g) :=
  ⟨{ toFun := specLamFun R n
     invFun := specLamInv R n
     left_inv := fun g => by
       ext x m
       rw [specLam_coeff_inv, specLam_coeff_fun]
       simp
     right_inv := fun b => by
       ext d
       rw [specLam_coeff_fun, specLam_coeff_inv]
       have hd : Finsupp.optionElim (d none) d.some = d := by
         ext t
         cases t <;> simp
       rw [hd]
     map_mul' := specLam_fun_mul
     map_add' := fun f g => by
       ext d
       simp [specLam_coeff_fun] }, fun _ _ => rfl⟩

end LargeCharacteristic
