import Mathlib
import Foliation.Algebra.KurschakStatement

universe u

namespace Foliation.Algebra

open Polynomial IsLocalRing

theorem valuationRingHenselianOfAlgClosed : ValuationRingHenselianOfAlgClosed.{u} := by
  intro K _ _ A
  refine { is_henselian := ?_ }
  intro f hf a₀ h₀ _
  set g := f.map (algebraMap A K) with hg
  have hgm : g.Monic := hf.map _
  have hcard : g.roots.card = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod : (g.roots.map fun a => X - C a).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgm hcard
  have heval : g.eval (a₀ : K) = (g.roots.map fun r => (a₀ : K) - r).prod := by
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hv0 : A.valuation (g.eval (a₀ : K)) < 1 := by
    have := (A.valuation_lt_one_iff (f.eval a₀)).mp h₀
    rwa [hg, eval_map, ← ValuationSubring.algebraMap_apply, eval₂_at_apply]
  rw [heval, _root_.map_multiset_prod, Multiset.map_map] at hv0
  obtain ⟨r, hr, hrv⟩ : ∃ r ∈ g.roots, A.valuation ((a₀ : K) - r) < 1 := by
    by_contra hcon
    push Not at hcon
    apply (not_le.mpr hv0)
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact hcon r hr
  have hroot : g.IsRoot r := (mem_roots hgm.ne_zero).mp hr
  have hint : IsIntegral A r := ⟨f, hf, by rw [← eval_map]; exact hroot⟩
  have hI : A.valuation.Integers A :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun x => A.valuation_le_one x
      exists_of_le_one := fun r hr => ⟨⟨r, (A.valuation_le_one_iff r).mp hr⟩, rfl⟩ }
  have hrA : r ∈ A := (A.valuation_le_one_iff r).mp (hI.isIntegral_iff_v_le_one.mp hint)
  obtain ⟨y, rfl⟩ : ∃ y : A, algebraMap A K y = r := ⟨⟨r, hrA⟩, rfl⟩
  refine ⟨y, ?_, ?_⟩
  · apply hI.hom_inj
    rw [_root_.map_zero, ← eval₂_at_apply, ← eval_map]
    exact hroot
  · rw [A.valuation_lt_one_iff]
    rw [ValuationSubring.algebraMap_apply] at hrv
    have e : ((y - a₀ : A) : K) = (y : K) - (a₀ : K) := rfl
    rw [e, Valuation.map_sub_swap]
    exact hrv

section Complete

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

variable (K) in

noncomputable abbrev normLeOneValuationSubring : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring

theorem mem_normLeOneValuationSubring_iff (x : K) : x ∈ (normLeOneValuationSubring K) ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

theorem norm_le_one_of_normLeOneValuationSubring (a : (normLeOneValuationSubring K)) : ‖(a : K)‖ ≤ 1 := (mem_normLeOneValuationSubring_iff (a : K)).mp a.2

theorem isUnit_normLeOneValuationSubring_iff (a : (normLeOneValuationSubring K)) : IsUnit a ↔ ‖(a : K)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : (normLeOneValuationSubring K)) : K) * ((u⁻¹ : (normLeOneValuationSubring K)ˣ) : (normLeOneValuationSubring K)) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one] at h2
    have ha := norm_le_one_of_normLeOneValuationSubring (u : (normLeOneValuationSubring K))
    have hb := norm_le_one_of_normLeOneValuationSubring ((u⁻¹ : (normLeOneValuationSubring K)ˣ) : (normLeOneValuationSubring K))
    by_contra hne
    have hlt : ‖((u : (normLeOneValuationSubring K)) : K)‖ < 1 := lt_of_le_of_ne ha hne
    have : ‖((u : (normLeOneValuationSubring K)) : K)‖ * ‖(((u⁻¹ : (normLeOneValuationSubring K)ˣ) : (normLeOneValuationSubring K)) : K)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb) hlt
    linarith
  · intro h
    have hne : (a : K) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hmem : (a : K)⁻¹ ∈ (normLeOneValuationSubring K) := by
      rw [mem_normLeOneValuationSubring_iff, norm_inv, h, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    change (a : K) * (a : K)⁻¹ = 1
    exact mul_inv_cancel₀ hne

theorem mem_maximalIdeal_normLeOneValuationSubring_iff (a : (normLeOneValuationSubring K)) : a ∈ maximalIdeal (normLeOneValuationSubring K) ↔ ‖(a : K)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_normLeOneValuationSubring_iff]
  exact ⟨fun h => lt_of_le_of_ne (norm_le_one_of_normLeOneValuationSubring a) h, fun h => h.ne⟩

noncomputable def henselNewtonStep (f : (normLeOneValuationSubring K)[X]) (x : (normLeOneValuationSubring K)) : (normLeOneValuationSubring K) :=
  x - f.eval x * Ring.inverse (f.derivative.eval x)

theorem henselNewtonStep_spec (f : (normLeOneValuationSubring K)[X]) (x : (normLeOneValuationSubring K)) (hd : ‖((f.derivative.eval x : (normLeOneValuationSubring K)) : K)‖ = 1)
    (hx : ‖((f.eval x : (normLeOneValuationSubring K)) : K)‖ < 1) :
    ‖((f.derivative.eval (henselNewtonStep f x) : (normLeOneValuationSubring K)) : K)‖ = 1 ∧
    ‖((f.eval (henselNewtonStep f x) : (normLeOneValuationSubring K)) : K)‖ ≤ ‖((f.eval x : (normLeOneValuationSubring K)) : K)‖ ^ 2 ∧
    ‖((henselNewtonStep f x : (normLeOneValuationSubring K)) : K) - (x : K)‖ ≤ ‖((f.eval x : (normLeOneValuationSubring K)) : K)‖ := by
  have hu : IsUnit (f.derivative.eval x) := (isUnit_normLeOneValuationSubring_iff _).mpr hd
  set d := f.derivative.eval x with hdd
  set i := Ring.inverse d with hi
  have hdi : d * i = 1 := Ring.mul_inverse_cancel d hu
  have hni : ‖(i : K)‖ = 1 := by
    have h2 := congrArg (fun z : (normLeOneValuationSubring K) => ‖(z : K)‖) hdi
    simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h2
    rwa [hd, one_mul] at h2
  set h : (normLeOneValuationSubring K) := -(f.eval x * i) with hh
  have hnh : ‖(h : K)‖ = ‖((f.eval x : (normLeOneValuationSubring K)) : K)‖ := by
    simp [hh, hni]
  have hstep : henselNewtonStep f x = x + h := by
    simp only [henselNewtonStep, hh, ← hi, ← hdd]; ring
  obtain ⟨k, hk⟩ := binomExpansion f x h
  obtain ⟨z, hz⟩ := evalSubFactor f.derivative (x + h) x
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep]
    have hdiff : f.derivative.eval (x + h) = d + z * h := by
      rw [hdd]; linear_combination hz
    rw [hdiff, AddMemClass.coe_add]
    have hlt : ‖((z * h : (normLeOneValuationSubring K)) : K)‖ < ‖(d : K)‖ := by
      rw [MulMemClass.coe_mul, norm_mul, hd]
      calc ‖(z : K)‖ * ‖(h : K)‖ ≤ 1 * ‖(h : K)‖ :=
            mul_le_mul_of_nonneg_right (norm_le_one_of_normLeOneValuationSubring z) (norm_nonneg _)
        _ < 1 := by rw [one_mul, hnh]; exact hx
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hd]
  · rw [hstep]
    have hval : f.eval (x + h) = k * h ^ 2 := by
      rw [hk, hh]
      linear_combination (-(f.eval x)) * hdi
    rw [hval, MulMemClass.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow, hnh]
    exact mul_le_of_le_one_left (by positivity) (norm_le_one_of_normLeOneValuationSubring k)
  · rw [hstep, AddMemClass.coe_add, add_sub_cancel_left, hnh]

noncomputable def henselNewtonSeq (f : (normLeOneValuationSubring K)[X]) (a₀ : (normLeOneValuationSubring K)) : ℕ → (normLeOneValuationSubring K)
  | 0 => a₀
  | n + 1 => henselNewtonStep f (henselNewtonSeq f a₀ n)

theorem henselNewtonSeq_spec (f : (normLeOneValuationSubring K)[X]) (a₀ : (normLeOneValuationSubring K)) (hd : ‖((f.derivative.eval a₀ : (normLeOneValuationSubring K)) : K)‖ = 1)
    (hc : ‖((f.eval a₀ : (normLeOneValuationSubring K)) : K)‖ < 1) (n : ℕ) :
    ‖((f.derivative.eval (henselNewtonSeq f a₀ n) : (normLeOneValuationSubring K)) : K)‖ = 1 ∧
    ‖((f.eval (henselNewtonSeq f a₀ n) : (normLeOneValuationSubring K)) : K)‖ ≤ ‖((f.eval a₀ : (normLeOneValuationSubring K)) : K)‖ ^ (2 ^ n) ∧
    ‖((henselNewtonSeq f a₀ n : (normLeOneValuationSubring K)) : K) - (a₀ : K)‖ ≤ ‖((f.eval a₀ : (normLeOneValuationSubring K)) : K)‖ := by
  set c := ‖((f.eval a₀ : (normLeOneValuationSubring K)) : K)‖ with hcdef
  have hc0 : 0 ≤ c := norm_nonneg _
  induction n with
  | zero => simp [henselNewtonSeq, hd, hcdef]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hpow : c ^ (2 ^ n) ≤ c :=
      pow_le_of_le_one hc0 hc.le (pow_ne_zero _ two_ne_zero)
    have hlt : ‖((f.eval (henselNewtonSeq f a₀ n) : (normLeOneValuationSubring K)) : K)‖ < 1 := lt_of_le_of_lt (ih2.trans hpow) hc
    obtain ⟨s1, s2, s3⟩ := henselNewtonStep_spec f _ ih1 hlt
    refine ⟨s1, ?_, ?_⟩
    · calc _ ≤ ‖((f.eval (henselNewtonSeq f a₀ n) : (normLeOneValuationSubring K)) : K)‖ ^ 2 := s2
        _ ≤ (c ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ih2 2
        _ = c ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]
    · calc ‖((henselNewtonSeq f a₀ (n + 1) : (normLeOneValuationSubring K)) : K) - (a₀ : K)‖
          = ‖(((henselNewtonSeq f a₀ (n + 1) : (normLeOneValuationSubring K)) : K) - (henselNewtonSeq f a₀ n : K)) +
              ((henselNewtonSeq f a₀ n : K) - (a₀ : K))‖ := by rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ c := max_le (s3.trans (ih2.trans hpow)) ih3

variable [CompleteSpace K]

theorem henselianLocalRing_normLeOneValuationSubring : HenselianLocalRing (normLeOneValuationSubring K) := by
  refine { is_henselian := ?_ }
  intro f _ a₀ h₀ hu
  have hd : ‖((f.derivative.eval a₀ : (normLeOneValuationSubring K)) : K)‖ = 1 := (isUnit_normLeOneValuationSubring_iff _).mp hu
  have hc : ‖((f.eval a₀ : (normLeOneValuationSubring K)) : K)‖ < 1 := (mem_maximalIdeal_normLeOneValuationSubring_iff _).mp h₀
  set c := ‖((f.eval a₀ : (normLeOneValuationSubring K)) : K)‖ with hcdef
  have hc0 : 0 ≤ c := norm_nonneg _
  set u : ℕ → K := fun n => (henselNewtonSeq f a₀ n : K) with hudef
  have hspec := henselNewtonSeq_spec f a₀ hd hc
  have hfu : ∀ n, ‖((f.eval (henselNewtonSeq f a₀ n) : (normLeOneValuationSubring K)) : K)‖ ≤ c ^ n := fun n =>
    (hspec n).2.1.trans (pow_le_pow_of_le_one hc0 hc.le (Nat.lt_two_pow_self).le)
  have hdist : ∀ n, dist (u n) (u (n + 1)) ≤ 1 * c ^ n := by
    intro n
    rw [one_mul, dist_comm, dist_eq_norm]
    have hs := henselNewtonStep_spec f (henselNewtonSeq f a₀ n) (hspec n).1
      (lt_of_le_of_lt ((hspec n).2.1.trans
        (pow_le_of_le_one hc0 hc.le (pow_ne_zero _ two_ne_zero))) hc)
    exact hs.2.2.trans (hfu n)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c 1 hc hdist)
  have hLO : ‖L‖ ≤ 1 :=
    le_of_tendsto' hL.norm fun n => norm_le_one_of_normLeOneValuationSubring (henselNewtonSeq f a₀ n)
  have hLa : ‖L - (a₀ : K)‖ ≤ c :=
    le_of_tendsto' (hL.sub_const (a₀ : K)).norm fun n => (hspec n).2.2
  set F := f.map (algebraMap (normLeOneValuationSubring K) K) with hF
  have hFu : ∀ n, F.eval (u n) = ((f.eval (henselNewtonSeq f a₀ n) : (normLeOneValuationSubring K)) : K) := by
    intro n
    rw [hF, eval_map, hudef]
    exact eval₂_at_apply (algebraMap (normLeOneValuationSubring K) K) (henselNewtonSeq f a₀ n)
  have hlim1 : Filter.Tendsto (fun n => F.eval (u n)) Filter.atTop (nhds (F.eval L)) :=
    (F.continuous.tendsto L).comp hL
  have hlim0 : Filter.Tendsto (fun n => F.eval (u n)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n => c ^ n) (fun n => norm_nonneg _) (fun n => by rw [hFu]; exact hfu n) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc
  have hFL : F.eval L = 0 := tendsto_nhds_unique hlim1 hlim0
  refine ⟨⟨L, (mem_normLeOneValuationSubring_iff L).mpr hLO⟩, ?_, ?_⟩
  · apply Subtype.ext
    change ((f.eval ⟨L, _⟩ : (normLeOneValuationSubring K)) : K) = 0
    rw [← hFL, hF, eval_map]
    exact (eval₂_at_apply (algebraMap (normLeOneValuationSubring K) K) _).symm
  · rw [mem_maximalIdeal_normLeOneValuationSubring_iff]
    exact lt_of_le_of_lt hLa hc

end Complete

theorem unitBallHenselianOfComplete : UnitBallHenselianOfComplete.{u} := by
  intro K _ _ _
  exact henselianLocalRing_normLeOneValuationSubring

end Foliation.Algebra
