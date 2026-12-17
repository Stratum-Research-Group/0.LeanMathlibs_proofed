import Foliation.AllRanks.Local.GoodLocus.PowerSeriesValuativeCriterion
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u v

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries CodimOne.PowerSeries CodimOne.ClosedForms Statement.RationalCharts

section WO

variable {K : Type u} [Field K] {σ : Type v} [DecidableEq σ]

theorem coeff_X_mul_pderiv (v : σ) (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (X v * MvPowerSeries.pderiv (R := K) v f) = (d v : K) * coeff d f := by
  classical
  rw [show (X v : MvPowerSeries σ K) = monomial (Finsupp.single v 1) 1 from rfl, coeff_monomial_mul, coeff_pderiv]
  split_ifs with h
  · rw [tsub_add_cancel_of_le h, _root_.one_mul, mul_comm]
    congr 1
    have h1 := h v
    simp only [Finsupp.single_eq_same] at h1
    have : (d - Finsupp.single v 1 : σ →₀ ℕ) v + 1 = d v := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [← this]; push_cast; ring
  · have : d v = 0 := by
      by_contra hne
      exact h (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))
    simp [this]

theorem weightedOrder_le_X_mul_pderiv (w : σ → ℕ) (v : σ) (f : MvPowerSeries σ K) :
    f.weightedOrder w ≤ (X v * MvPowerSeries.pderiv (R := K) v f).weightedOrder w := by
  apply le_weightedOrder
  intro d hd
  rw [coeff_X_mul_pderiv, coeff_eq_zero_of_lt_weightedOrder w hd, MulZeroClass.mul_zero]

theorem le_weightedOrder_pderiv (w : σ → ℕ) (v : σ) (f : MvPowerSeries σ K) (n : ℕ)
    (h : ((n + w v : ℕ) : ℕ∞) ≤ f.weightedOrder w) : (n : ℕ∞) ≤ (MvPowerSeries.pderiv (R := K) v f).weightedOrder w := by
  apply nat_le_weightedOrder
  intro d hd
  rw [coeff_pderiv, coeff_eq_zero_of_lt_weightedOrder w, MulZeroClass.zero_mul]
  refine lt_of_lt_of_le ?_ h
  have : Finsupp.weight w (d + Finsupp.single v 1) = Finsupp.weight w d + w v := by
    rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    simp
  rw [this]
  exact_mod_cast (by omega : Finsupp.weight w d + w v < n + w v)

theorem le_weightedOrder_sum (w : σ → ℕ) {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ K) (n : ℕ∞)
    (h : ∀ i ∈ s, n ≤ (g i).weightedOrder w) : n ≤ (∑ i ∈ s, g i).weightedOrder w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedOrder_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      (min_weightedOrder_le_add w)

end WO

section Div

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [IsDomain A] [Algebra K A]

theorem exists_derivation_mul_eq (D : Derivation K A A) (a : A) (ha : a ≠ 0) (hD : ∀ f, D f ∈ Ideal.span {a}) :
    ∃ D' : Derivation K A A, ∀ f, a * D' f = D f := by
  choose g hg using fun f => Ideal.mem_span_singleton'.1 (hD f)
  have hg' : ∀ f, a * g f = D f := fun f => by rw [mul_comm]; exact hg f
  have cancel : ∀ x y : A, a * x = a * y → x = y := fun x y h => mul_left_cancel₀ ha h
  let L : A →ₗ[K] A :=
    { toFun := g
      map_add' := fun x y => cancel _ _ (by rw [_root_.mul_add, hg', hg', hg', map_add])
      map_smul' := fun c x => cancel _ _ (by
        rw [hg', D.map_smul, RingHom.id_apply, ← hg', Algebra.smul_def, Algebra.smul_def]; ring) }
  refine ⟨Derivation.mk' L (fun x y => cancel _ _ ?_), fun f => hg' f⟩
  show a * g (x * y) = a * (x • g y + y • g x)
  rw [hg', Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hg', ← hg']
  ring

end Div

section Val

variable {K : Type u} [Field K] {σ : Type v}

noncomputable def enatToWithTopInt (t : ℕ∞) : WithTop ℤ := if t = ⊤ then ⊤ else (((t.toNat : ℕ) : ℤ) : WithTop ℤ)

@[simp] theorem enatToWithTopInt_top : enatToWithTopInt ⊤ = ⊤ := by simp [enatToWithTopInt]
@[simp] theorem enatToWithTopInt_coe (c : ℕ) : enatToWithTopInt (c : ℕ∞) = (((c : ℕ) : ℤ) : WithTop ℤ) := by simp [enatToWithTopInt]

theorem enatToWithTopInt_add (s t : ℕ∞) : enatToWithTopInt (s + t) = enatToWithTopInt s + enatToWithTopInt t := by
  induction s using ENat.recTopCoe with
  | top => simp
  | coe s =>
    induction t using ENat.recTopCoe with
    | top => simp
    | coe t => rw [← Nat.cast_add, enatToWithTopInt_coe, enatToWithTopInt_coe, enatToWithTopInt_coe]; push_cast; rfl

theorem enatToWithTopInt_mono : Monotone enatToWithTopInt := by
  intro s t h
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t =>
    induction s using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe s => rw [enatToWithTopInt_coe, enatToWithTopInt_coe]; exact_mod_cast (by exact_mod_cast h : s ≤ t)

theorem enatToWithTopInt_nonneg (t : ℕ∞) : 0 ≤ enatToWithTopInt t := by
  have := enatToWithTopInt_mono (show ((0 : ℕ) : ℕ∞) ≤ t from bot_le)
  rwa [enatToWithTopInt_coe] at this

noncomputable def weightedOrderAddValuation (w : σ → ℕ) : AddValuation (MvPowerSeries σ K) (WithTop ℤ) :=
  AddValuation.of (fun f => enatToWithTopInt (f.weightedOrder w))
    (by simp [weightedOrder_zero])
    (by rw [weightedOrder_one]; simp [enatToWithTopInt])
    (fun f g => by
      rw [← enatToWithTopInt_mono.map_min]
      exact enatToWithTopInt_mono (min_weightedOrder_le_add w))
    (fun f g => by rw [weightedOrder_mul, enatToWithTopInt_add])

theorem weightedOrderAddValuation_apply (w : σ → ℕ) (f : MvPowerSeries σ K) : weightedOrderAddValuation w f = enatToWithTopInt (f.weightedOrder w) := rfl

abbrev WeightedOrderValueGroup := Multiplicative (WithTop ℤ)ᵒᵈ

theorem nonZeroDivisors_le_weightedOrder_primeCompl (w : σ → ℕ) : nonZeroDivisors (MvPowerSeries σ K) ≤
    (show Valuation (MvPowerSeries σ K) WeightedOrderValueGroup from weightedOrderAddValuation (K := K) w).supp.primeCompl := by
  intro s hs hsupp
  have h0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have : weightedOrderAddValuation (K := K) w s = ⊤ := (AddValuation.mem_supp_iff _ s).1 hsupp
  rw [weightedOrderAddValuation_apply] at this
  have hne : s.weightedOrder w ≠ ⊤ := by
    rw [ne_eq, weightedOrder_eq_top_iff]; exact h0
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hc, enatToWithTopInt_coe] at this
  exact WithTop.coe_ne_top this

noncomputable def weightedOrderValuationFrac (w : σ → ℕ) : Valuation (FormalMeromorphic K σ) WeightedOrderValueGroup :=
  (show Valuation (MvPowerSeries σ K) WeightedOrderValueGroup from weightedOrderAddValuation (K := K) w).extendToLocalization (nonZeroDivisors_le_weightedOrder_primeCompl w) (FormalMeromorphic K σ)

noncomputable def weightedOrderAddValuationFrac (w : σ → ℕ) : AddValuation (FormalMeromorphic K σ) (WithTop ℤ) := weightedOrderValuationFrac w

theorem weightedOrderAddValuationFrac_algebraMap (w : σ → ℕ) (f : MvPowerSeries σ K) :
    weightedOrderAddValuationFrac w (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f) = enatToWithTopInt (f.weightedOrder w) :=
  Valuation.extendToLocalization_apply_map_apply (show Valuation (MvPowerSeries σ K) WeightedOrderValueGroup from weightedOrderAddValuation (K := K) w)
    (nonZeroDivisors_le_weightedOrder_primeCompl w) (FormalMeromorphic K σ) f

end Val

section Main

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem weightedOrder_X_eq (w : σ → ℕ) (s : σ) : (X s : MvPowerSeries σ K).weightedOrder w = w s := by
  rw [show (X s : MvPowerSeries σ K) = monomial (Finsupp.single s 1) 1 from rfl,
    weightedOrder_monomial_of_ne_zero w one_ne_zero, Finsupp.weight_single, one_smul]

theorem weightedOrder_X_pow_eq (w : σ → ℕ) (s : σ) (b : ℕ) : ((X s : MvPowerSeries σ K) ^ b).weightedOrder w = (b * w s : ℕ) := by
  rw [X_pow_eq, weightedOrder_monomial_of_ne_zero w one_ne_zero, Finsupp.weight_single, smul_eq_mul]

theorem derivation_eq_sum_pderiv (Θ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    Θ f = ∑ v, Θ (X v) * MvPowerSeries.pderiv (R := K) v f := by
  have h := derivation_eq_zero_of_X (Θ - ∑ j, Θ (X j) • MvPowerSeries.pderiv (R := K) j)
    (fun i => by rw [Derivation.sub_apply, sum_smul_pderiv_X, sub_self])
  have h2 := congrArg (fun D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) => D f) (sub_eq_zero.mp h)
  rw [h2, CodimOne.PowerSeries.derivation_sum_apply]
  rfl

theorem mvPowerSeries_X_ne_zero (s : σ) : (X s : MvPowerSeries σ K) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single s 1)) h
  rw [coeff_X, if_pos rfl, map_zero] at this
  exact one_ne_zero this

theorem enatToWithTopInt_le_iff (s t : ℕ∞) : enatToWithTopInt s ≤ enatToWithTopInt t ↔ s ≤ t := by
  refine ⟨fun h => ?_, fun h => enatToWithTopInt_mono h⟩
  induction t using ENat.recTopCoe with
  | top => exact le_top
  | coe t =>
    induction s using ENat.recTopCoe with
    | top => simp at h
    | coe s =>
      rw [enatToWithTopInt_coe, enatToWithTopInt_coe] at h
      have : (s : ℤ) ≤ t := by exact_mod_cast h
      exact_mod_cast (by omega : s ≤ t)

theorem one_le_weightedOrder_of_constantCoeff (w : σ → ℕ) (hw : ∀ v, 1 ≤ w v) (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    (1 : ℕ∞) ≤ f.weightedOrder w := by
  have := nat_le_weightedOrder w (f := f) (n := 1) (fun d hd => ?_)
  · exact_mod_cast this
  have hd0 : d = 0 := by
    ext v
    by_contra hne
    have h1 : d v * w v ≤ Finsupp.weight w d := by
      classical
      rw [Finsupp.weight_apply, Finsupp.sum]
      by_cases hv : v ∈ d.support
      · exact Finset.single_le_sum (f := fun i => d i • w i) (fun i _ => Nat.zero_le _) hv
      · simp [Finsupp.notMem_support_iff.1 hv] at hne
    have := hw v
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
    have : 1 ≤ d v * w v := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hne (by omega))
    omega
  rw [hd0]
  simpa using hf

end Main

section Thm

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem saturation_powerSeries [IsAlgClosed K] [CharZero K] (B : Finset σ)
    (TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))
    (ρ : ℕ) (hTT : IsFreeInvolutiveLogModule K B TT ρ) (hSG : IsStronglyGood TT)
    (δ : Fin ρ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hδ : IsBasisOfDerivationSubmodule K TT δ)
    (i0 : σ) (hi0 : i0 ∈ B) (b : ℕ) (hb : 1 ≤ b) (c : Fin ρ → MvPowerSeries σ K)
    (hY : ∀ f, (∑ j, c j • δ j) f ∈ Ideal.span {(X i0 : MvPowerSeries σ K) ^ b})
    (hYB : ∀ v ∈ B, (∑ j, c j • δ j) (X v) ∈ Ideal.span {(X i0 : MvPowerSeries σ K) ^ b * X v}) :
    ∀ j, c j ∈ Ideal.span {(X i0 : MvPowerSeries σ K)} := by
  classical
  set Y := ∑ j, c j • δ j with hYdef
  have hXb : (X i0 : MvPowerSeries σ K) ^ b ≠ 0 := pow_ne_zero _ (mvPowerSeries_X_ne_zero i0)
  obtain ⟨Θ, hΘ⟩ := exists_derivation_mul_eq Y _ hXb hY
  have hΘB : ∀ v ∈ B, ∃ h, Θ (X v) = X v * h := by
    intro v hv
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (hYB v hv)
    exact ⟨h, mul_left_cancel₀ hXb (by rw [hΘ, ← hh]; ring)⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  have hdx : ∃ d : σ →₀ ℕ, d i0 = 0 ∧ coeff d (c j0) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hj0 (Ideal.mem_span_singleton.2 (X_dvd_iff.2 hn))
  obtain ⟨d, hd0, hdc⟩ := hdx
  set N := d.degree + 2 with hN
  set w : σ → ℕ := fun v => if v = i0 then N else 1 with hw
  have hw1 : ∀ v, 1 ≤ w v := by intro v; simp only [hw]; split_ifs <;> omega
  have hwv : ∀ v, v ≠ i0 → w v = 1 := fun v hv => by simp [hw, hv]
  have hwi0 : w i0 = N := by simp [hw]
  have hwd : Finsupp.weight w d = d.degree := by
    rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = i0
    · subst hv; simp [hd0]
    · rw [hwv v hv, smul_eq_mul, _root_.mul_one]
  have hc0 : (c j0).weightedOrder w ≤ d.degree := by rw [← hwd]; exact weightedOrder_le w hdc

  have hterm : ∀ v ∈ B, ∀ f, f.weightedOrder w ≤ (Θ (X v) * MvPowerSeries.pderiv (R := K) v f).weightedOrder w := by
    intro v hv f
    obtain ⟨h, hh⟩ := hΘB v hv
    rw [hh, mul_comm (X v) h, _root_.mul_assoc]
    exact le_trans (weightedOrder_le_X_mul_pderiv w v f) (le_trans le_add_self (le_weightedOrder_mul w))

  let v0 : MvPowerSeries σ K := if h : ∃ w', w' ∉ B then X h.choose else 1
  have hv0 : v0.weightedOrder w ≤ 1 := by
    by_cases h : ∃ w', w' ∉ B
    · have e : v0 = X h.choose := dif_pos h
      rw [e, weightedOrder_X_eq, hwv _ (fun h' => h.choose_spec (by rw [h']; exact hi0))]
      simp
    · have e : v0 = 1 := dif_neg h
      rw [e, weightedOrder_one]; exact zero_le_one
  have hlow : ∀ f, f.weightedOrder w ≤ (v0 * Θ f).weightedOrder w := by
    intro f
    by_cases h : ∃ w', w' ∉ B
    · have e : v0 = X h.choose := dif_pos h
      rw [e, weightedOrder_mul, weightedOrder_X_eq, hwv _ (fun h' => h.choose_spec (by rw [h']; exact hi0))]
      induction hf : f.weightedOrder w using ENat.recTopCoe with
      | top =>
        rw [weightedOrder_eq_top_iff] at hf
        rw [hf, map_zero, weightedOrder_zero]; simp
      | coe m =>
        rcases m with _ | n
        · exact bot_le
        · have hn : (n : ℕ∞) ≤ (Θ f).weightedOrder w := by
            rw [derivation_eq_sum_pderiv]
            refine le_weightedOrder_sum w _ _ _ fun v _ => ?_
            by_cases hvB : v ∈ B
            · exact le_trans (by rw [hf]; exact_mod_cast Nat.le_succ n) (hterm v hvB f)
            · have hvi : v ≠ i0 := fun h' => hvB (by rw [h']; exact hi0)
              have h1 := le_weightedOrder_pderiv w v f n (by rw [hf, hwv v hvi])
              exact le_trans h1 (by rw [mul_comm]; exact le_trans le_self_add (le_weightedOrder_mul w))
          calc ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by push_cast; ring
            _ ≤ ((1 : ℕ) : ℕ∞) + (Θ f).weightedOrder w := by push_cast; exact add_le_add_right hn 1
    · have e : v0 = 1 := dif_neg h
      rw [e, _root_.one_mul, derivation_eq_sum_pderiv]
      push Not at h
      exact le_weightedOrder_sum w _ _ _ fun v _ => hterm v (h v) f

  set μ := weightedOrderAddValuationFrac (K := K) w with hμ
  have hpos0 : ∀ f : MvPowerSeries σ K, 0 ≤ μ (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f) := fun f => by
    rw [hμ, weightedOrderAddValuationFrac_algebraMap]; exact enatToWithTopInt_nonneg _
  have hpos1 : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      0 < μ (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f) := by
    intro f hf
    have hcc : constantCoeff f = 0 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not] at hf
      exact hf
    rw [hμ, weightedOrderAddValuationFrac_algebraMap]
    have := enatToWithTopInt_mono (one_le_weightedOrder_of_constantCoeff w hw1 f hcc)
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, enatToWithTopInt_coe] at this
    exact lt_of_lt_of_le (by exact_mod_cast (zero_lt_one : (0 : ℤ) < 1)) this
  set alg := algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) with halg
  have hXb' : alg (X i0 ^ b) ≠ 0 := by
    rw [halg]; exact (IsFractionRing.injective (MvPowerSeries σ K) (FormalMeromorphic K σ)).ne_iff.2 hXb |>.trans_eq (map_zero _)
  set cc : Fin ρ → FormalMeromorphic K σ := fun j => alg (v0 * c j) / alg (X i0 ^ b) with hccdef
  have hineq : ∀ f : MvPowerSeries σ K, μ (alg f) ≤ μ (∑ j, cc j * fractionRingDerivation (δ j) (alg f)) := by
    intro f
    have e : ∑ j, cc j * fractionRingDerivation (δ j) (alg f) = alg (v0 * Θ f) := by
      have e1 : ∀ j, cc j * fractionRingDerivation (δ j) (alg f) = alg (v0 * (c j * δ j f)) / alg (X i0 ^ b) := by
        intro j
        rw [hccdef, halg, fractionRingDerivation_algebraMap, div_mul_eq_mul_div, ← map_mul, _root_.mul_assoc]
      rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_div, ← map_sum, ← Finset.mul_sum]
      have e2 : ∑ j, c j * δ j f = Y f := by
        rw [hYdef, CodimOne.PowerSeries.derivation_sum_apply]; rfl
      rw [e2, ← hΘ, div_eq_iff hXb', ← map_mul]
      congr 1; ring
    rw [e, hμ, weightedOrderAddValuationFrac_algebraMap, weightedOrderAddValuationFrac_algebraMap]
    exact enatToWithTopInt_mono (hlow f)
  have key := GoodLocus.valuation_coeffs_nonneg_powerSeries K σ B TT ρ hTT hSG δ hδ μ hpos0 hpos1 cc hineq j0
  have e2 : cc j0 * alg (X i0 ^ b) = alg (v0 * c j0) := div_mul_cancel₀ _ hXb'
  have e3 := congrArg μ e2
  rw [AddValuation.map_mul, hμ, weightedOrderAddValuationFrac_algebraMap, weightedOrderAddValuationFrac_algebraMap, weightedOrder_X_pow_eq, weightedOrder_mul, enatToWithTopInt_add] at e3
  have h4 : enatToWithTopInt ((b * w i0 : ℕ) : ℕ∞) ≤ enatToWithTopInt (v0.weightedOrder w) + enatToWithTopInt ((c j0).weightedOrder w) := by
    rw [← e3]; exact le_add_of_nonneg_left key
  rw [← enatToWithTopInt_add, enatToWithTopInt_le_iff] at h4
  have h5 : ((b * N : ℕ) : ℕ∞) ≤ ((1 + d.degree : ℕ) : ℕ∞) := by
    rw [← hwi0]
    refine le_trans h4 ?_
    push_cast
    exact add_le_add hv0 hc0
  have h6 : b * N ≤ 1 + d.degree := by exact_mod_cast h5
  have h7 : N ≤ b * N := Nat.le_mul_of_pos_left N hb
  omega

end Thm

end Foliation.AllRanks.Local.TerminalCase
