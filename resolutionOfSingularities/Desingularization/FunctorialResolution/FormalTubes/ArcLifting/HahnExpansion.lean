import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ArcLifting

open IsLocalRing Polynomial

section

variable {κ V : Type u} [Field κ] [CommRing V] [IsDomain V] [Algebra κ V]

def IsExpansion (w v : V) (f : PowerSeries κ) : Prop :=
  ∀ n : ℕ, w ^ n ∣ v - aeval w (PowerSeries.trunc n f)

variable {w : V}

lemma isExpansion_add {v v' : V} {f g : PowerSeries κ} (h : IsExpansion w v f) (h' : IsExpansion w v' g) :
    IsExpansion w (v + v') (f + g) := fun n => by
  have := dvd_add (h n) (h' n)
  rwa [sub_add_sub_comm, ← map_add, ← map_add] at this

lemma isExpansion_zero : IsExpansion (κ := κ) w 0 0 := fun n => by simp

lemma pow_dvd_aeval_sub_aeval_trunc (p : κ[X]) (n : ℕ) :
    w ^ n ∣ aeval w p - aeval w (PowerSeries.trunc n (p : PowerSeries κ)) := by
  obtain ⟨r, hr⟩ : X ^ n ∣ p - PowerSeries.trunc n (p : PowerSeries κ) :=
    X_pow_dvd_iff.2 fun d hd => by simp [PowerSeries.coeff_trunc, hd]
  rw [← map_sub, hr, map_mul, map_pow, aeval_X]
  exact dvd_mul_right _ _

lemma isExpansion_mul {v v' : V} {f g : PowerSeries κ} (h : IsExpansion w v f) (h' : IsExpansion w v' g) :
    IsExpansion w (v * v') (f * g) := fun n => by
  have h1 : w ^ n ∣ v * v' - aeval w (PowerSeries.trunc n f) * aeval w (PowerSeries.trunc n g) := by
    have e : v * v' - aeval w (PowerSeries.trunc n f) * aeval w (PowerSeries.trunc n g) =
        v * (v' - aeval w (PowerSeries.trunc n g)) + (v - aeval w (PowerSeries.trunc n f)) *
          aeval w (PowerSeries.trunc n g) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (h' n) _) (dvd_mul_of_dvd_left (h n) _)
  have h2 := pow_dvd_aeval_sub_aeval_trunc (w := w) (PowerSeries.trunc n f * PowerSeries.trunc n g) n
  rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc, map_mul] at h2
  have := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at this

lemma isExpansion_one : IsExpansion (κ := κ) w 1 1 := fun n => by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.trunc_one, map_one, sub_self]; exact dvd_zero _

lemma isExpansion_C (c : κ) : IsExpansion w (algebraMap κ V c) (PowerSeries.C c) := fun n => by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.trunc_C, aeval_C, sub_self]; exact dvd_zero _

lemma dvd_of_pow_succ_dvd_mul_pow (hw : Irreducible w) {x : V} {i : ℕ} (h : w ^ (i + 1) ∣ x * w ^ i) : w ∣ x := by
  have hw0 : w ≠ 0 := hw.ne_zero
  rw [pow_succ'] at h
  exact (mul_dvd_mul_iff_right (pow_ne_zero i hw0)).1 h

lemma isExpansion_unique (hw : Irreducible w) {v : V} {f g : PowerSeries κ} (h : IsExpansion w v f) (h' : IsExpansion w v g) :
    f = g := by
  have hd : ∀ n, w ^ n ∣ aeval w (PowerSeries.trunc n (f - g)) := fun n => by
    have := dvd_sub (h' n) (h n)
    rwa [sub_sub_sub_cancel_left, ← map_sub, ← map_sub] at this
  have hc : ∀ i, PowerSeries.coeff i (f - g) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      set c := PowerSeries.coeff i (f - g)
      have ht : PowerSeries.trunc (i + 1) (f - g) = monomial i c := by
        ext d
        rw [PowerSeries.coeff_trunc, Polynomial.coeff_monomial_apply]
        by_cases hdi : d = i
        · subst hdi; simp [c]
        · rw [if_neg (Ne.symm hdi)]
          split_ifs with hlt
          · exact ih d (lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt) hdi)
          · rfl
      have h1 := hd (i + 1)
      rw [ht, aeval_monomial] at h1
      have h2 := dvd_of_pow_succ_dvd_mul_pow hw h1
      by_contra hc0
      have hu : IsUnit (algebraMap κ V c) := (IsUnit.mk0 c hc0).map _
      exact hw.not_isUnit (isUnit_of_dvd_unit h2 hu)
  exact sub_eq_zero.1 (PowerSeries.ext fun i => by rw [hc i, map_zero])

end

section

variable {κ V : Type u} [Field κ] [CommRing V] [IsDomain V] [Algebra κ V]
variable (σ : V →ₐ[κ] κ) (w : V) (hq : ∀ v, ∃ u, v - algebraMap κ V (σ v) = w * u)

noncomputable def quotientStep (v : V) : V := Classical.choose (hq v)

lemma sub_residue_eq_mul_quotientStep (v : V) : v - algebraMap κ V (σ v) = w * quotientStep σ w hq v := Classical.choose_spec (hq v)

noncomputable def digits (v : V) : PowerSeries κ := PowerSeries.mk fun n => σ ((quotientStep σ w hq)^[n] v)

lemma trunc_succ_mk (c : ℕ → κ) (n : ℕ) :
    PowerSeries.trunc (n + 1) (PowerSeries.mk c) =
      Polynomial.C (c 0) + X * PowerSeries.trunc n (PowerSeries.mk fun i => c (i + 1)) := by
  ext d
  rcases d with _ | d
  · simp [PowerSeries.coeff_trunc]
  · simp [PowerSeries.coeff_trunc, coeff_X_mul]

lemma isExpansion_digits (v : V) : IsExpansion w v (digits σ w hq v) := by
  intro n
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have e : (fun i => σ ((quotientStep σ w hq)^[i + 1] v)) = fun i => σ ((quotientStep σ w hq)^[i] (quotientStep σ w hq v)) := by
      funext i; rw [Function.iterate_succ_apply]
    rw [digits, trunc_succ_mk, e, map_add, aeval_C, map_mul, aeval_X, Function.iterate_zero_apply]
    have e2 : v - (algebraMap κ V (σ v) + w * aeval w (PowerSeries.trunc n (digits σ w hq (quotientStep σ w hq v)))) =
        w * (quotientStep σ w hq v - aeval w (PowerSeries.trunc n (digits σ w hq (quotientStep σ w hq v)))) := by
      rw [mul_sub, ← sub_residue_eq_mul_quotientStep σ w hq v]; ring
    rw [digits] at e2
    rw [e2, pow_succ']
    exact mul_dvd_mul_left w (ih _)

lemma coeff_zero_digits (v : V) : PowerSeries.coeff 0 (digits σ w hq v) = σ v := by
  simp [digits]

variable {w}

noncomputable def digitsAlgHom (hw : Irreducible w) : V →ₐ[κ] PowerSeries κ where
  toFun := digits σ w hq
  map_one' := isExpansion_unique hw (isExpansion_digits σ w hq 1) isExpansion_one
  map_mul' v v' := isExpansion_unique hw (isExpansion_digits σ w hq _) (isExpansion_mul (isExpansion_digits σ w hq v) (isExpansion_digits σ w hq v'))
  map_zero' := isExpansion_unique hw (isExpansion_digits σ w hq 0) isExpansion_zero
  map_add' v v' := isExpansion_unique hw (isExpansion_digits σ w hq _) (isExpansion_add (isExpansion_digits σ w hq v) (isExpansion_digits σ w hq v'))
  commutes' c := isExpansion_unique hw (isExpansion_digits σ w hq _) (isExpansion_C c)

lemma digitsAlgHom_injective [IsDiscreteValuationRing V] (hw : Irreducible w) : Function.Injective (digitsAlgHom σ hq hw) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hE : IsExpansion w v (0 : PowerSeries κ) := by
    have := isExpansion_digits σ w hq v
    have e : digits σ w hq v = 0 := hv
    rwa [e] at this
  by_contra hv0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv0 hw
  have h1 := hE (n + 1)
  rw [map_zero, map_zero, sub_zero] at h1
  exact hw.not_isUnit (isUnit_of_dvd_unit (dvd_of_pow_succ_dvd_mul_pow hw h1) u.isUnit)

end

theorem exists_injective_hahnExpansion {κ V : Type u} [Field κ] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra κ V]
    (σ : V →ₐ[κ] κ) (hσ : ∀ v, v - algebraMap κ V (σ v) ∈ maximalIdeal V) :
    ∃ φ : V →ₐ[κ] HahnRing κ, Function.Injective φ ∧ ∀ v, _root_.Desingularization.FunctorialResolution.FormalTubes.residue (φ v) = σ v := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hq : ∀ v, ∃ u, v - algebraMap κ V (σ v) = w * u := fun v => by
    have := hσ v
    rw [hw.maximalIdeal_eq, Ideal.mem_span_singleton'] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, mul_comm]⟩
  let φ0 : V →+* HahnRing κ := (HahnSeries.ofPowerSeries NNReal κ).comp (digitsAlgHom σ hq hw).toRingHom
  refine ⟨{ φ0 with commutes' := fun c => ?_ }, ?_, fun v => ?_⟩
  · show HahnSeries.ofPowerSeries NNReal κ (digitsAlgHom σ hq hw (algebraMap κ V c)) = _
    rw [AlgHom.commutes]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  · exact (HahnSeries.ofPowerSeries_injective (Γ := NNReal) (R := κ)).comp (digitsAlgHom_injective σ hq hw)
  · show (HahnSeries.ofPowerSeries NNReal κ (digits σ w hq v)).coeff 0 = σ v
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := NNReal) (digits σ w hq v) 0
    rw [Nat.cast_zero] at this
    rw [this, coeff_zero_digits]

end Desingularization.FunctorialResolution.FormalTubes.ArcLifting
