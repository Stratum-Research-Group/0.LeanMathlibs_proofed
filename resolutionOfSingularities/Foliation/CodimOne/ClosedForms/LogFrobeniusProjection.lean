import Mathlib
import Foliation.CodimOne.ClosedForms.InvolutiveModuleStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.FormalInverseFunction
namespace Foliation.CodimOne.ClosedForms end Foliation.CodimOne.ClosedForms

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

section Basic

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem eq_zero_of_forall_mem_pow (f : MvPowerSeries σ K)
    (h : ∀ N : ℕ, f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N) : f = 0 := by
  ext d
  have := coeff_eq_of_sub_mem_maximalIdeal_pow (d.degree + 1) f 0 (by simpa using h (d.degree + 1)) d (by omega)
  simpa using this

theorem mem_maximalIdeal_pow_of_coeff_eq_zero (N : ℕ) (f : MvPowerSeries σ K) (h : ∀ d : σ →₀ ℕ, d.degree < N → coeff d f = 0) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [maximalIdeal_eq_span_X]; exact mem_pow_span_X_of_coeff_eq_zero N f h

def adicSum (g : ℕ → MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => ∑ j ∈ Finset.range (d.degree + 1), coeff d (g j)

theorem coeff_adicSum (g : ℕ → MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (adicSum g) = ∑ j ∈ Finset.range (d.degree + 1), coeff d (g j) := rfl

theorem adicSum_sub_sum_range_mem_pow (g : ℕ → MvPowerSeries σ K)
    (hg : ∀ j, g j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j) (N : ℕ) :
    adicSum g - ∑ j ∈ Finset.range N, g j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  apply LogFrobenius.mem_maximalIdeal_pow_of_coeff_eq_zero
  intro d hd
  rw [map_sub, map_sum, coeff_adicSum, sub_eq_zero]
  have hz : ∀ j, d.degree < j → coeff d (g j) = 0 := fun j hj =>
    coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hj) (le_order_of_mem_maximalIdeal_pow j _ (hg j)))
  apply Finset.sum_subset
  · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
  · intro j hjN hj
    simp only [Finset.mem_range] at hj hjN
    exact hz j (by omega)

theorem eq_adicSum_of_sub_sum_range_mem_pow (g : ℕ → MvPowerSeries σ K)
    (hg : ∀ j, g j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j) (h : MvPowerSeries σ K)
    (hh : ∀ N, h - ∑ j ∈ Finset.range N, g j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N) :
    h = adicSum g := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_pow _ fun N => ?_)
  have := sub_mem (hh N) (adicSum_sub_sum_range_mem_pow g hg N)
  convert this using 1; ring

end Basic

theorem isFreeInvolutiveLogModule_normalize_of_isUnit_apply : TransverseElementIsParameterOfModule.{u, v} := by
  intro K _ _ _ σ _ _ B TT ρ hTT D hD w hw e he
  refine ⟨?_, TT.smul_mem _ hD, ?_⟩
  · intro hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    have hDy : D y ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
      have := derivationMapsPowSuccToPow K (MvPowerSeries σ K) D (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) 1 y
        (by simpa using hy)
      simpa using this
    have hlog : D ∈ coeffFieldLogDerivations K B := hTT.1 hD
    have hDz : D z ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
      obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hz
      rw [map_sum]
      refine Ideal.sum_mem _ fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hXb : (X (b : σ) : MvPowerSeries σ K) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
        PowerSeries.mem_maximalIdeal_of_constantCoeff_eq_zero _ (by simp)
      have h1 : D (X (b : σ)) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
        (Ideal.span_singleton_le_iff_mem _).mpr hXb (hlog b)
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_right _ _ hXb)
    have : D w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
      rw [← hyz, map_add]; exact Ideal.add_mem _ hDy hDz
    rw [he] at this
    exact (IsLocalRing.mem_maximalIdeal _).mp this e.isUnit
  · rw [Derivation.smul_apply, smul_eq_mul, he, Units.inv_mul]

section Phi

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ]
variable (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (w : MvPowerSeries σ K)

def _root_.Foliation.CodimOne.ClosedForms.exponentialFlowTerm (f : MvPowerSeries σ K) (j : ℕ) : MvPowerSeries σ K :=
  C ((j.factorial : K))⁻¹ * ((-w) ^ j * (⇑D)^[j] f)

variable {D w}

theorem exponentialFlowTerm_mem_pow (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (f : MvPowerSeries σ K) (j : ℕ) :
    exponentialFlowTerm D w f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j :=
  Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hw) j))

theorem phiSeries_eq_adicSum (f : MvPowerSeries σ K) : taylorProjection K D w f = adicSum (exponentialFlowTerm D w f) := by
  ext d
  rw [coeff_adicSum]
  show ∑ j ∈ Finset.range (d.support.sum d + 1), coeff d ((-w) ^ j * (⇑D)^[j] f) * ((j.factorial : K))⁻¹ = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exponentialFlowTerm, mul_comm (C _), coeff_mul_C]

theorem phiSeries_sub_sum_range_mem_pow (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (f : MvPowerSeries σ K) (N : ℕ) :
    taylorProjection K D w f - ∑ j ∈ Finset.range N, exponentialFlowTerm D w f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [phiSeries_eq_adicSum]; exact adicSum_sub_sum_range_mem_pow _ (exponentialFlowTerm_mem_pow hw f) N

theorem C_inv_factorial_succ_mul_succ (k : ℕ) :
    (C (((k + 1).factorial : K))⁻¹ : MvPowerSeries σ K) * ((k + 1 : ℕ) : MvPowerSeries σ K) =
      C ((k.factorial : K))⁻¹ := by
  rw [← map_natCast (C (σ := σ) (R := K)), ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have h1 : ((k : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have h2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

theorem apply_sum_range_exponentialFlowTerm (hDw : D w = 1) (f : MvPowerSeries σ K) (N : ℕ) :
    D (∑ j ∈ Finset.range (N + 1), exponentialFlowTerm D w f j) =
      C ((N.factorial : K))⁻¹ * ((-w) ^ N * (⇑D)^[N + 1] f) := by
  induction N with
  | zero =>
    simp [exponentialFlowTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih, exponentialFlowTerm]
    have hC : ∀ (c : K) (y : MvPowerSeries σ K), D (C c * y) = C c * D y := fun c y => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have : D (C c) = 0 := D.map_algebraMap c
      rw [this, MulZeroClass.mul_zero, add_zero]
    rw [hC, Derivation.leibniz, Derivation.leibniz_pow, map_neg, hDw]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Function.iterate_succ_apply']
    have h := C_inv_factorial_succ_mul_succ (K := K) (σ := σ) N
    push_cast at h ⊢
    linear_combination (-((-w) ^ N * D ((⇑D)^[N] f))) * h

theorem apply_phiSeries_eq_zero (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) (f : MvPowerSeries σ K) :
    D (taylorProjection K D w f) = 0 := by
  apply eq_zero_of_forall_mem_pow
  intro N
  have h1 := derivationMapsPowSuccToPow K (MvPowerSeries σ K) D (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) N _
    (phiSeries_sub_sum_range_mem_pow (D := D) hw f (N + 1))
  rw [map_sub, apply_sum_range_exponentialFlowTerm hDw] at h1
  have h2 : C ((N.factorial : K))⁻¹ * ((-w) ^ N * (⇑D)^[N + 1] f) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N :=
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hw) N))
  have := add_mem h1 h2
  simpa using this

theorem phiSeries_sub_self_mem_span (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    taylorProjection K D w f - f ∈ Ideal.span {w} := by
  set g : ℕ → MvPowerSeries σ K := fun j => C (-(((j + 1).factorial : K))⁻¹) * ((-w) ^ j * (⇑D)^[j + 1] f)
    with hgdef
  have hg : ∀ j, g j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j := fun j =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hw) j))
  have key : taylorProjection K D w f - f = w * adicSum g := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_pow _ fun N => ?_)
    have hmid : ∑ j ∈ Finset.range (N + 1), exponentialFlowTerm D w f j - f = w * ∑ j ∈ Finset.range N, g j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have h0 : exponentialFlowTerm D w f 0 = f := by simp [exponentialFlowTerm]
      rw [h0, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [exponentialFlowTerm, hgdef, map_neg]
      ring
    have h1 := phiSeries_sub_sum_range_mem_pow (D := D) hw f (N + 1)
    have h1' : taylorProjection K D w f - ∑ j ∈ Finset.range (N + 1), exponentialFlowTerm D w f j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := Ideal.pow_le_pow_right (by omega) h1
    have h2 : w * (adicSum g - ∑ j ∈ Finset.range N, g j) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N :=
      Ideal.mul_mem_left _ _ (adicSum_sub_sum_range_mem_pow g hg N)
    have := sub_mem h1' h2
    convert this using 1
    linear_combination hmid
  rw [key]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self w)

theorem mul_apply_pow_of_apply_eq_one (hDw : D w = 1) (N : ℕ) : w * D (w ^ N) = (N : MvPowerSeries σ K) * w ^ N := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow, hDw, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, _root_.mul_one, pow_succ]
    ring

theorem C_inv_natCast_succ_mul (N : ℕ) :
    (C (((N : K) + 1))⁻¹ : MvPowerSeries σ K) * ((N : MvPowerSeries σ K) + 1) = 1 := by
  have : ((N : MvPowerSeries σ K) + 1) = C ((N : K) + 1) := by simp [map_add, map_natCast]
  rw [this, ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero N), map_one]

theorem ne_zero_of_apply_eq_one (hDw : D w = 1) : w ≠ 0 := by
  rintro rfl; rw [map_zero] at hDw; exact zero_ne_one hDw

theorem eq_zero_of_apply_eq_zero_of_mem_span (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1)
    (a : MvPowerSeries σ K) (hDa : D a = 0) (ha : a ∈ Ideal.span {w}) : a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hw0 := ne_zero_of_apply_eq_one hDw
  have key : ∀ N : ℕ, w ^ N ∣ b := by
    intro N
    induction N with
    | zero => exact one_dvd _
    | succ N ih =>
      obtain ⟨c, rfl⟩ := ih
      rw [Derivation.leibniz, Derivation.leibniz, hDw, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hDa
      have hE := mul_apply_pow_of_apply_eq_one hDw N
      have h1 : w ^ N * (((N : MvPowerSeries σ K) + 1) * c + w * D c) = 0 := by
        linear_combination hDa - c * hE
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (pow_ne_zero N hw0)
      · refine ⟨C (((N : K) + 1))⁻¹ * -(D c), ?_⟩
        have hinv := C_inv_natCast_succ_mul (K := K) (σ := σ) N
        rw [pow_succ]
        linear_combination (w ^ N * C (((N : K) + 1))⁻¹) * h - (w ^ N * c) * hinv
  have hb : b = 0 := eq_zero_of_forall_mem_pow b fun N => by
    obtain ⟨c, hc⟩ := key N
    rw [hc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw N)
  rw [hb, MulZeroClass.zero_mul]

theorem eq_phiSeries_of_apply_eq_zero (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1)
    (a f : MvPowerSeries σ K) (hDa : D a = 0) (haf : a - f ∈ Ideal.span {w}) : a = taylorProjection K D w f := by
  refine sub_eq_zero.mp (eq_zero_of_apply_eq_zero_of_mem_span hw hDw _ (by rw [map_sub, hDa, apply_phiSeries_eq_zero hw hDw, sub_zero]) ?_)
  have := sub_mem haf (phiSeries_sub_self_mem_span (D := D) hw f)
  convert this using 1; ring

def _root_.Foliation.CodimOne.ClosedForms.exponentialFlowAlgHom (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) :
    MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K where
  toFun := taylorProjection K D w
  map_one' := (eq_phiSeries_of_apply_eq_zero hw hDw 1 1 D.map_one_eq_zero (by simp)).symm
  map_mul' f g := by
    refine (eq_phiSeries_of_apply_eq_zero hw hDw _ _ ?_ ?_).symm
    · rw [Derivation.leibniz, apply_phiSeries_eq_zero hw hDw, apply_phiSeries_eq_zero hw hDw, smul_zero, smul_zero, add_zero]
    · have h1 := phiSeries_sub_self_mem_span (D := D) hw f
      have h2 := phiSeries_sub_self_mem_span (D := D) hw g
      have := Ideal.add_mem _ (Ideal.mul_mem_right (taylorProjection K D w g) _ h1) (Ideal.mul_mem_left _ f h2)
      convert this using 1; ring
  map_zero' := (eq_phiSeries_of_apply_eq_zero hw hDw 0 0 D.map_zero (by simp)).symm
  map_add' f g := by
    refine (eq_phiSeries_of_apply_eq_zero hw hDw _ _ ?_ ?_).symm
    · rw [map_add, apply_phiSeries_eq_zero hw hDw, apply_phiSeries_eq_zero hw hDw, add_zero]
    · have := Ideal.add_mem _ (phiSeries_sub_self_mem_span (D := D) hw f) (phiSeries_sub_self_mem_span (D := D) hw g)
      convert this using 1; ring
  commutes' c := (eq_phiSeries_of_apply_eq_zero hw hDw _ _ (D.map_algebraMap c) (by simp)).symm

theorem exponentialFlowAlgHom_apply (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1)
    (f : MvPowerSeries σ K) : exponentialFlowAlgHom hw hDw f = taylorProjection K D w f := rfl

theorem phiSeries_of_apply_eq_zero (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1)
    (f : MvPowerSeries σ K) (hf : D f = 0) : taylorProjection K D w f = f :=
  (eq_phiSeries_of_apply_eq_zero hw hDw f f hf (by simp)).symm

theorem phiSeries_self (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) :
    taylorProjection K D w w = 0 :=
  (eq_phiSeries_of_apply_eq_zero hw hDw 0 w D.map_zero (by simpa using neg_mem (Ideal.mem_span_singleton_self w))).symm

theorem phiSeries_eq_zero_iff (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1)
    (f : MvPowerSeries σ K) : taylorProjection K D w f = 0 ↔ f ∈ Ideal.span {w} := by
  constructor
  · intro h
    have := phiSeries_sub_self_mem_span (D := D) hw f
    rw [h, zero_sub] at this
    simpa using neg_mem this
  · intro h
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [← exponentialFlowAlgHom_apply hw hDw, map_mul, exponentialFlowAlgHom_apply, exponentialFlowAlgHom_apply, phiSeries_self hw hDw, MulZeroClass.mul_zero]

theorem mul_mem_span_pow_succ_of_apply_mem (hDw : D w = 1) (G' : MvPowerSeries σ K) (N : ℕ)
    (h : D (G' * w) ∈ Ideal.span {w} ^ N) : G' * w ∈ Ideal.span {w} ^ (N + 1) := by
  have hw0 := ne_zero_of_apply_eq_one hDw
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  have key : ∀ k, k ≤ N → w ^ k ∣ G' := by
    intro k
    induction k with
    | zero => intro _; exact one_dvd _
    | succ k ih =>
      intro hk
      obtain ⟨u, rfl⟩ := ih (by omega)
      have hE := mul_apply_pow_of_apply_eq_one hDw k
      have hD : D (w ^ k * u * w) = w ^ k * (((k : MvPowerSeries σ K) + 1) * u + w * D u) := by
        rw [Derivation.leibniz, Derivation.leibniz, hDw, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        linear_combination u * hE
      have h2 : w ^ (k + 1) ∣ w ^ k * (((k : MvPowerSeries σ K) + 1) * u + w * D u) :=
        hD ▸ (pow_dvd_pow w hk).trans h
      rw [pow_succ] at h2
      have h3 : w ∣ ((k : MvPowerSeries σ K) + 1) * u + w * D u :=
        (mul_dvd_mul_iff_left (pow_ne_zero k hw0)).mp h2
      have h4 : w ∣ ((k : MvPowerSeries σ K) + 1) * u := (dvd_add_left (dvd_mul_right w (D u))).mp h3
      have h5 : w ∣ u := by
        have := dvd_mul_of_dvd_right h4 (C (((k : K) + 1))⁻¹)
        rwa [← _root_.mul_assoc, C_inv_natCast_succ_mul, _root_.one_mul] at this
      rw [pow_succ]
      exact mul_dvd_mul_left _ h5
  obtain ⟨c, hc⟩ := key N le_rfl
  exact ⟨c, by rw [hc, pow_succ]; ring⟩

theorem sub_taylorSum_phiSeries_mem_span_pow (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) (N : ℕ) :
    ∀ f : MvPowerSeries σ K, f - ∑ j ∈ Finset.range N, taylorProjection K D w ((⇑D)^[j] f) * w ^ j *
      algebraMap K (MvPowerSeries σ K) ((j.factorial : K))⁻¹ ∈ Ideal.span {w} ^ N := by
  induction N with
  | zero => intro f; simp
  | succ N ih =>
    intro f
    set G := f - ∑ j ∈ Finset.range (N + 1), taylorProjection K D w ((⇑D)^[j] f) * w ^ j *
      algebraMap K (MvPowerSeries σ K) ((j.factorial : K))⁻¹ with hG

    have hDG : D G = D f - ∑ j ∈ Finset.range N, taylorProjection K D w ((⇑D)^[j] (D f)) * w ^ j *
        algebraMap K (MvPowerSeries σ K) ((j.factorial : K))⁻¹ := by
      rw [hG, map_sub, map_sum, Finset.sum_range_succ']
      congr 1
      have h0 : D (taylorProjection K D w ((⇑D)^[0] f) * w ^ 0 *
          algebraMap K (MvPowerSeries σ K) ((Nat.factorial 0 : K))⁻¹) = 0 := by
        simp only [pow_zero, _root_.mul_one, Nat.factorial_zero, Nat.cast_one, inv_one, map_one]
        exact apply_phiSeries_eq_zero hw hDw _
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, apply_phiSeries_eq_zero hw hDw, Derivation.leibniz_pow, hDw,
        ← Function.iterate_succ_apply, smul_zero, smul_zero, add_zero, zero_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, _root_.mul_one]
      have h := C_inv_factorial_succ_mul_succ (K := K) (σ := σ) k
      have ha : ∀ c : K, algebraMap K (MvPowerSeries σ K) c = C c := fun _ => rfl
      rw [ha, ha]
      push_cast at h ⊢
      linear_combination (taylorProjection K D w ((⇑D)^[k + 1] f) * w ^ k) * h
    have hDGmem : D G ∈ Ideal.span {w} ^ N := by rw [hDG]; exact ih (D f)

    have hPG : taylorProjection K D w G = 0 := by
      rw [← exponentialFlowAlgHom_apply hw hDw, hG, map_sub, map_sum, Finset.sum_range_succ']
      simp only [map_mul, map_pow, AlgHom.commutes, exponentialFlowAlgHom_apply, phiSeries_self hw hDw]
      have hk : ∀ k : ℕ, taylorProjection K D w (taylorProjection K D w ((⇑D)^[k + 1] f)) * 0 ^ (k + 1) *
          algebraMap K (MvPowerSeries σ K) (((k + 1).factorial : K))⁻¹ = 0 := fun k => by
        rw [zero_pow (Nat.succ_ne_zero k)]; ring
      simp only [hk, Finset.sum_const_zero, zero_add, pow_zero, _root_.mul_one, Nat.factorial_zero, Nat.cast_one,
        inv_one, map_one, Function.iterate_zero, id]
      rw [phiSeries_of_apply_eq_zero hw hDw _ (apply_phiSeries_eq_zero hw hDw f), sub_self]
    obtain ⟨G', hG'⟩ := Ideal.mem_span_singleton'.mp ((phiSeries_eq_zero_iff hw hDw G).mp hPG)
    rw [← hG'] at hDGmem ⊢
    exact mul_mem_span_pow_succ_of_apply_mem hDw G' N hDGmem

end Phi

theorem phiSeries_spec_of_coeffFieldLogDerivations : TaylorProjectionPropertiesLog.{u, v} := by
  intro K _ _ _ σ _ _ B D _ w hw hDw
  exact ⟨⟨exponentialFlowAlgHom hw hDw, rfl⟩, apply_phiSeries_eq_zero hw hDw, phiSeries_of_apply_eq_zero hw hDw, phiSeries_eq_zero_iff hw hDw,
    fun f N => sub_taylorSum_phiSeries_mem_span_pow hw hDw N f⟩

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
