import Mathlib
import Foliation.AllRanks.Local.GoodLocus.ArcNonvanishingStatements
import Foliation.AllRanks.Local.TerminalCase.SaturationPowerSeries
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesValuativeCriterion

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries Statement.RationalCharts CodimOne.PowerSeries CodimOne.ClosedForms TerminalCase

variable {K : Type u} [Field K]

theorem mem_span_X_of_coeff_eq_zero {σ : Type*} [DecidableEq σ] (S : Finset σ) (f : MvPowerSeries σ K)
    (h : ∀ d : σ →₀ ℕ, (∀ s ∈ S, d s = 0) → coeff d f = 0) :
    f ∈ Ideal.span ((fun s => (X s : MvPowerSeries σ K)) '' (S : Set σ)) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have : f = 0 := by ext d; simpa using h d (by simp)
    rw [this]; exact zero_mem _
  | insert s S hs ih =>
    let g : MvPowerSeries σ K := fun m => if m s = 0 then coeff m f else 0
    have hg : ∀ m, coeff m g = if m s = 0 then coeff m f else 0 := fun _ => rfl
    obtain ⟨q, hq⟩ : (X s : MvPowerSeries σ K) ∣ f - g := X_dvd_iff.2 fun m hm => by
      rw [map_sub, hg, if_pos hm, sub_self]
    have h1 : g ∈ Ideal.span ((fun s => (X s : MvPowerSeries σ K)) '' (S : Set σ)) := ih g fun d hd => by
      rw [hg]; split_ifs with h0
      · exact h d fun s' hs' => by
          rcases Finset.mem_insert.1 hs' with rfl | h'
          · exact h0
          · exact hd s' h'
      · rfl
    have h2 : f = X s * q + g := by rw [← hq]; ring
    rw [h2]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, by simp, rfl⟩)) (Ideal.span_mono ?_ h1)
    exact Set.image_mono (by simp)

theorem exists_coeff_ne_zero_of_notMem_curveIdeal {n : ℕ} (a : MvPowerSeries (Option (Fin n)) K) (ha : a ∉ curveIdeal K n) :
    ∃ d : Option (Fin n) →₀ ℕ, (∀ i, d (some i) = 0) ∧ coeff d a ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  refine ha ?_
  have := mem_span_X_of_coeff_eq_zero (Finset.univ.image some) a fun d hd => hn d fun i => hd _ (by simp)
  refine (Ideal.span_mono ?_) this
  rintro _ ⟨_, hs, rfl⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨i, rfl⟩

theorem noTriangularNormalVanishingOnCurve : NoTriangularNormalVanishingOnCurve.{u} := by
  classical
  intro K _ _ _ n ρ TT hTT hSG δ hδ hδt a Lm ⟨j0, hj0⟩ hY hLm
  set I := curveIdeal K n with hIdef
  set Y := ∑ j, a j • δ j with hYdef
  obtain ⟨d0, hd0, hc0⟩ := exists_coeff_ne_zero_of_notMem_curveIdeal (a j0) hj0
  set c := d0 none with hc
  set L := c + 1 with hL
  set N := n * L with hN
  set w : Option (Fin n) → ℕ := fun v => v.elim 1 (fun i => N + (i.val + 1) * L) with hw
  have hw1 : ∀ v, 1 ≤ w v := by
    intro v; cases v with
    | none => simp [hw]
    | some i => simp only [hw, Option.elim]; nlinarith
  have hwn : w none = 1 := rfl
  have hws : ∀ i : Fin n, w (some i) = N + (i.val + 1) * L := fun _ => rfl
  have hwd0 : Finsupp.weight w d0 = c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; simp), Fintype.sum_option]
    simp [hd0, hwn, hc]
  have ha0 : (a j0).weightedOrder w ≤ c := by rw [← hwd0]; exact weightedOrder_le w hc0

  have hI1 : ∀ f ∈ I, ((N + L : ℕ) : ℕ∞) ≤ f.weightedOrder w := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [weightedOrder_X_eq, hws]; exact_mod_cast (by nlinarith : N + L ≤ N + (i.val + 1) * L)
    | zero => simp [weightedOrder_zero]
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (min_weightedOrder_le_add w)
    | smul r x _ hx => exact le_trans hx (le_trans le_add_self (le_weightedOrder_mul w))
  have hI2 : ∀ f ∈ I ^ 2, ((2 * (N + L) : ℕ) : ℕ∞) ≤ f.weightedOrder w := by
    intro f hf
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y hx hy => le_trans (le_min hx hy) (min_weightedOrder_le_add w)
    refine le_trans ?_ (le_weightedOrder_mul w)
    refine le_trans (le_of_eq ?_) (add_le_add (hI1 x hx) (hI1 y hy))
    push_cast; ring

  have hYx : ∀ i : Fin n, ((w (some i) + L : ℕ) : ℕ∞) ≤ (Y (X (some i))).weightedOrder w := by
    intro i
    have e : Y (X (some i)) = ∑ l, Lm i l * X (some l) + (Y (X (some i)) - ∑ l, Lm i l * X (some l)) := by ring
    rw [e]
    refine le_trans (le_min (le_weightedOrder_sum w _ _ _ fun l _ => ?_) ?_) (min_weightedOrder_le_add w)
    · refine le_trans ?_ (le_weightedOrder_mul w)
      rw [weightedOrder_X_eq, hws]
      by_cases hli : l ≤ i
      · have h1 := hI1 _ (hLm i l hli)
        refine le_trans ?_ (add_le_add h1 le_rfl)
        rw [hws]; push_cast
        have : (i.val : ℕ) ≤ n := i.isLt.le
        have hl : (l.val : ℕ) + 0 ≤ l.val := le_refl _
        exact_mod_cast (by nlinarith : N + (i.val + 1) * L + L ≤ N + L + (N + (l.val + 1) * L))
      · push Not at hli
        refine le_trans ?_ le_add_self
        rw [hws]
        have : i.val + 1 ≤ l.val := hli
        exact_mod_cast (by nlinarith : N + (i.val + 1) * L + L ≤ N + (l.val + 1) * L)
    · refine le_trans ?_ (hI2 _ (hY i))
      rw [hws]
      have : (i.val : ℕ) < n := i.isLt
      exact_mod_cast (by nlinarith : N + (i.val + 1) * L + L ≤ 2 * (N + L))
  have hYt : Y (X none) = 0 := by
    rw [hYdef, CodimOne.PowerSeries.derivation_sum_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [Derivation.smul_apply, hδt, smul_zero]
  have hterm : ∀ (g h : MvPowerSeries (Option (Fin n)) K) (v : Option (Fin n)),
      ((w v + L : ℕ) : ℕ∞) ≤ g.weightedOrder w → h.weightedOrder w + L ≤ (g * MvPowerSeries.pderiv (R := K) v h).weightedOrder w := by
    intro g h v hg
    refine le_trans ?_ (le_weightedOrder_mul w)
    induction hh : h.weightedOrder w using ENat.recTopCoe with
    | top =>
      rw [weightedOrder_eq_top_iff] at hh
      rw [hh, map_zero, weightedOrder_zero]; simp
    | coe m =>
      by_cases hm : w v ≤ m
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        have := le_weightedOrder_pderiv w v h r (by rw [hh]; push_cast; rw [add_comm])
        refine le_trans (le_of_eq ?_) (add_le_add hg this)
        push_cast; ring
      · push Not at hm
        exact le_trans (by exact_mod_cast (by omega : m + L ≤ w v + L)) (le_trans hg le_self_add)
  have hYf : ∀ f : MvPowerSeries (Option (Fin n)) K, f.weightedOrder w + L ≤ (Y f).weightedOrder w := by
    intro f
    rw [derivation_eq_sum_pderiv]
    refine le_weightedOrder_sum w _ _ _ fun v _ => ?_
    cases v with
    | none => rw [hYt, MulZeroClass.zero_mul, weightedOrder_zero]; exact le_top
    | some i => exact hterm _ _ _ (hYx i)

  set μ := weightedOrderAddValuationFrac (K := K) w with hμ
  have hpos0 : ∀ f : MvPowerSeries (Option (Fin n)) K, 0 ≤ μ (algebraMap _ (FormalMeromorphic K (Option (Fin n))) f) := fun f => by
    rw [hμ, weightedOrderAddValuationFrac_algebraMap]; exact enatToWithTopInt_nonneg _
  have hpos1 : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Option (Fin n)) K),
      0 < μ (algebraMap _ (FormalMeromorphic K (Option (Fin n))) f) := by
    intro f hf
    have hcc : constantCoeff f = 0 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not] at hf
      exact hf
    rw [hμ, weightedOrderAddValuationFrac_algebraMap]
    have := enatToWithTopInt_mono (one_le_weightedOrder_of_constantCoeff w hw1 f hcc)
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, enatToWithTopInt_coe] at this
    exact lt_of_lt_of_le (by exact_mod_cast (zero_lt_one : (0 : ℤ) < 1)) this
  set alg := algebraMap (MvPowerSeries (Option (Fin n)) K) (FormalMeromorphic K (Option (Fin n))) with halg
  set T : MvPowerSeries (Option (Fin n)) K := X none ^ L with hT
  have hT0 : alg T ≠ 0 := by
    rw [halg]; exact (IsFractionRing.injective (MvPowerSeries _ K) (FormalMeromorphic K _)).ne_iff.2
      (pow_ne_zero _ (TerminalCase.mvPowerSeries_X_ne_zero none)) |>.trans_eq (map_zero _)
  have hμT : μ (alg T) = ((L : ℤ) : WithTop ℤ) := by
    rw [hμ, halg, weightedOrderAddValuationFrac_algebraMap, hT, weightedOrder_X_pow_eq, hwn, _root_.mul_one, enatToWithTopInt_coe]
  set cc : Fin ρ → FormalMeromorphic K (Option (Fin n)) := fun j => alg (a j) / alg T with hccdef
  have hsum : ∀ f, (∑ j, cc j * fractionRingDerivation (δ j) (alg f)) * alg T = alg (Y f) := by
    intro f
    have e1 : ∀ j, cc j * fractionRingDerivation (δ j) (alg f) = alg (a j * δ j f) / alg T := by
      intro j; rw [hccdef, halg, fractionRingDerivation_algebraMap, div_mul_eq_mul_div, ← map_mul]
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_div, ← map_sum, div_mul_cancel₀ _ hT0]
    congr 1
    rw [hYdef, CodimOne.PowerSeries.derivation_sum_apply]; rfl
  have hineq : ∀ f, μ (alg f) ≤ μ (∑ j, cc j * fractionRingDerivation (δ j) (alg f)) := by
    intro f
    have e := congrArg μ (hsum f)
    rw [AddValuation.map_mul, hμT] at e
    have h1 : μ (alg f) + ((L : ℤ) : WithTop ℤ) ≤ μ (alg (Y f)) := by
      rw [hμ, halg, weightedOrderAddValuationFrac_algebraMap, weightedOrderAddValuationFrac_algebraMap]
      have := enatToWithTopInt_mono (hYf f)
      rwa [enatToWithTopInt_add, enatToWithTopInt_coe] at this
    rw [← e] at h1
    exact (WithTop.add_le_add_iff_right (WithTop.coe_ne_top)).1 h1
  have key := valuation_coeffs_nonneg_powerSeries K (Option (Fin n)) ∅ TT ρ hTT hSG δ hδ μ hpos0 hpos1 cc hineq j0
  have e2 : cc j0 * alg T = alg (a j0) := div_mul_cancel₀ _ hT0
  have e3 := congrArg μ e2
  rw [AddValuation.map_mul, hμT, hμ, halg, weightedOrderAddValuationFrac_algebraMap] at e3
  have h4 : ((L : ℤ) : WithTop ℤ) ≤ enatToWithTopInt ((a j0).weightedOrder w) := by
    rw [← e3]; exact le_add_of_nonneg_left key
  have h5 : enatToWithTopInt ((a j0).weightedOrder w) ≤ enatToWithTopInt (c : ℕ∞) := enatToWithTopInt_mono ha0
  rw [enatToWithTopInt_coe] at h5
  have h6 : ((L : ℤ) : WithTop ℤ) ≤ ((c : ℤ) : WithTop ℤ) := le_trans h4 h5
  have h7 : (L : ℤ) ≤ c := by exact_mod_cast h6
  omega

end Foliation.AllRanks.Local.GoodLocus
