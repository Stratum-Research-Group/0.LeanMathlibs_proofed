import Foliation.Algebra.OstrowskiAlgClosedStatement
import Foliation.Algebra.HenselNonMonic

open Polynomial IsLocalRing

universe u w

namespace Foliation.Algebra

section Basic

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem valuationSubring_val_coe_le_one (a : v.valuationSubring) : v (a : K) ≤ 1 := a.2

theorem valuationSubring_isUnit_iff_val_eq_one (a : v.valuationSubring) : IsUnit a ↔ v (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : v.valuationSubring) : K) * (((u⁻¹ : (v.valuationSubring)ˣ) :
        v.valuationSubring) : K) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    have h2 := congrArg v h
    rw [_root_.map_mul, _root_.map_one] at h2
    refine le_antisymm (valuationSubring_val_coe_le_one v _) ?_
    calc (1 : Γ) = _ := h2.symm
      _ ≤ v ((u : v.valuationSubring) : K) := mul_le_of_le_one_right' (valuationSubring_val_coe_le_one v _)
  · intro ha
    have ha0 : (a : K) ≠ 0 := by
      intro h; rw [h, _root_.map_zero] at ha; exact zero_ne_one ha
    have hb : (a : K)⁻¹ ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, ha, inv_one]
    refine IsUnit.of_mul_eq_one ⟨_, hb⟩ (Subtype.ext ?_)
    change (a : K) * (a : K)⁻¹ = 1
    exact mul_inv_cancel₀ ha0

theorem valuationSubring_residue_eq_zero_iff (a : v.valuationSubring) :
    residue v.valuationSubring a = 0 ↔ v (a : K) < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, valuationSubring_isUnit_iff_val_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (valuationSubring_val_coe_le_one v a) h, fun h => h.ne⟩

theorem valuationSubring_coe_eval (p : (v.valuationSubring)[X]) (z : v.valuationSubring) :
    ((p.eval z : v.valuationSubring) : K) =
      (p.map (algebraMap v.valuationSubring K)).eval (z : K) := by
  rw [eval_map]
  exact (eval₂_at_apply (algebraMap v.valuationSubring K) z).symm

end Basic

section Main

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem valuationSubring_natCast_isUnit [CharZero (ResidueField v.valuationSubring)] (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : v.valuationSubring) := by
  rw [← residue_ne_zero_iff_isUnit, _root_.map_natCast]
  exact Nat.cast_ne_zero.2 hn

theorem exists_root_of_residue_rootMultiplicity
    [HenselianLocalRing v.valuationSubring] [CharZero (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (hdiv : ∀ x : K, x ≠ 0 → ∀ n : ℕ, 0 < n → ∃ y : K, v y ^ n = v x) (m : ℕ) :
    ∀ (p : (v.valuationSubring)[X]) (σ : ResidueField v.valuationSubring),
      p.map (residue v.valuationSubring) ≠ 0 →
      (p.map (residue v.valuationSubring)).rootMultiplicity σ = m → 1 ≤ m →
      ∃ a, p.IsRoot a := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  classical
  intro p σ hP hmult hm1
  set P := p.map (residue v.valuationSubring) with hPdef
  obtain ⟨a₀, rfl⟩ := residue_surjective σ

  have hroot : (derivative^[m-1] P).IsRoot (residue v.valuationSubring a₀) :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  have hnroot : ¬ (derivative^[m] P).IsRoot (residue v.valuationSubring a₀) := by
    intro h
    have : m < P.rootMultiplicity (residue v.valuationSubring a₀) := by
      rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative hP]
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact isRoot_iterate_derivative_of_lt_rootMultiplicity (hmult ▸ hj)
      · exact h
    omega
  set D := derivative^[m-1] p with hD
  have hDbar : D.map (residue v.valuationSubring) = derivative^[m-1] P := (iterate_derivative_map p _ _).symm
  obtain ⟨a, haD, ha⟩ := exists_root_of_henselian_nonmonic D a₀
    (by rw [← residue_eq_zero_iff, ← eval₂_at_apply, ← eval_map, hDbar]; exact hroot)
    (by
      rw [← residue_ne_zero_iff_isUnit, ← eval₂_at_apply, ← eval_map, ← derivative_map, hDbar,
        ← Function.iterate_succ_apply' derivative, Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
      exact hnroot)
  have hares : residue v.valuationSubring a = residue v.valuationSubring a₀ := by
    rw [← sub_eq_zero, ← _root_.map_sub]; exact (residue_eq_zero_iff _).2 ha
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm : m = 1 := by omega
    subst hm
    exact ⟨a, by simpa [hD] using haD⟩

  set p₁ := taylor a p with hp₁
  have hp₁bar : p₁.map (residue v.valuationSubring) = taylor (residue v.valuationSubring a₀) P := by rw [hp₁, map_taylor, hares]
  have htd : (p₁.map (residue v.valuationSubring)).natTrailingDegree = m := by
    rw [hp₁bar, taylor_apply, ← rootMultiplicity_eq_natTrailingDegree, hmult]
  have hp₁bar0 : p₁.map (residue v.valuationSubring) ≠ 0 := by
    rw [hp₁bar]; intro h
    apply hP
    have := congrArg (taylor (-(residue v.valuationSubring a₀))) h
    rwa [taylor_taylor, neg_add_cancel, taylor_zero, _root_.map_zero] at this
  have hlow : ∀ j < m, v (p₁.coeff j : K) < 1 := fun j hj => by
    rw [← valuationSubring_residue_eq_zero_iff, ← coeff_map]
    exact coeff_eq_zero_of_lt_natTrailingDegree (htd ▸ hj)
  have hmid : v (p₁.coeff m : K) = 1 := by
    rw [← valuationSubring_isUnit_iff_val_eq_one, ← residue_ne_zero_iff_isUnit, ← coeff_map, ← htd]
    exact trailingCoeff_nonzero_iff_nonzero.2 hp₁bar0
  have hbm1 : p₁.coeff (m-1) = 0 := by
    have h1 : D.eval a = (m-1).factorial • p₁.coeff (m-1) := by
      have := congrFun (factorial_smul_hasseDeriv (R := v.valuationSubring) (m-1)) p
      rw [hD, ← this, LinearMap.smul_apply, eval_smul, hp₁, taylor_coeff]
    rw [haD.eq_zero, nsmul_eq_mul] at h1
    exact ((valuationSubring_natCast_isUnit v _ (Nat.factorial_ne_zero _)).mul_right_eq_zero).1 h1.symm
  by_cases hb0 : p₁.coeff 0 = 0
  · refine ⟨a, ?_⟩
    have : p₁.eval 0 = p.eval (0 + a) := taylor_eval _ _ _
    rw [zero_add, ← coeff_zero_eq_eval_zero, hb0] at this
    exact this.symm

  set B : ℕ → K := fun j => (p₁.coeff j : K) with hB
  set S := (Finset.range m).filter (fun j => B j ≠ 0) with hS
  have hyex : ∀ j ∈ S, ∃ y : K, v y ^ (m - j) = v (B j) := by
    intro j hj
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hj
    exact hdiv _ hj.2 _ (by omega)
  choose! y hy using hyex
  have h0S : 0 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_range, hB]
    exact ⟨by omega, by exact_mod_cast hb0⟩
  obtain ⟨j0, hj0S, hj0max⟩ := S.exists_max_image (fun j => v (y j)) ⟨0, h0S⟩
  have hj0 := hj0S
  simp only [hS, Finset.mem_filter, Finset.mem_range] at hj0
  set c := y j0 with hc
  have hcpow : v c ^ (m - j0) = v (B j0) := hy j0 hj0S
  have hvc0 : v c ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hcpow
    exact hj0.2 ((Valuation.zero_iff v).1 hcpow.symm)
  have hc0 : c ≠ 0 := fun h => hvc0 (by rw [h, _root_.map_zero])
  have hvc1 : v c < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := m - j0) h
    rw [hcpow] at this
    exact absurd (hlow j0 hj0.1) (not_lt.2 this)
  have hbound : ∀ j < m, v (B j) ≤ v c ^ (m - j) := by
    intro j hj
    by_cases hBj : B j = 0
    · rw [hBj, _root_.map_zero]; exact zero_le
    · have hjS : j ∈ S := by simp [hS, hj, hBj]
      rw [← hy j hjS]
      exact pow_le_pow_left₀ zero_le (hj0max j hjS) _

  set Q : K[X] := C ((c ^ m)⁻¹) * (p₁.map (algebraMap v.valuationSubring K)).comp (C c * X) with hQ
  have hQcoeff : ∀ j, Q.coeff j = (c ^ m)⁻¹ * (B j * c ^ j) := by
    intro j
    rw [hQ, coeff_C_mul, comp_C_mul_X_coeff, coeff_map]
    rfl
  have hcm : v c ^ m ≠ 0 := pow_ne_zero _ hvc0
  have hcmpos : 0 < v c ^ m := zero_lt_iff.2 hcm
  have hQval : ∀ j, v (Q.coeff j) * v c ^ m = v (B j) * v c ^ j := by
    intro j
    rw [hQcoeff, _root_.map_mul, map_inv₀, _root_.map_mul, _root_.map_pow, _root_.map_pow, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hcm, one_mul]
  have hQge : ∀ j, m ≤ j → v (Q.coeff j) = v (B j) * v c ^ (j - m) := by
    intro j hj
    apply mul_right_cancel₀ hcm
    rw [hQval, mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have hQle : ∀ j, v (Q.coeff j) ≤ 1 := by
    intro j
    rcases lt_or_ge j m with hj | hj
    · have h2 : v (B j) * v c ^ j ≤ 1 * v c ^ m :=
        calc v (B j) * v c ^ j ≤ v c ^ (m - j) * v c ^ j := mul_le_mul_left (hbound j hj) _
          _ = 1 * v c ^ m := by rw [← pow_add, Nat.sub_add_cancel hj.le, one_mul]
      rw [← hQval] at h2
      exact (mul_le_mul_iff_of_pos_right hcmpos).1 h2
    · rw [hQge j hj]
      exact mul_le_one' (valuationSubring_val_coe_le_one v _) (pow_le_one₀ zero_le hvc1.le)
  have hQhigh : ∀ j, m < j → v (Q.coeff j) < 1 := by
    intro j hj
    rw [hQge j hj.le, mul_comm]
    exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le hvc1 (by omega)) (valuationSubring_val_coe_le_one v _)
  have hQm : v (Q.coeff m) = 1 := by
    rw [hQge m le_rfl, Nat.sub_self, pow_zero, mul_one]; exact hmid
  have hQj0 : v (Q.coeff j0) = 1 := by
    apply mul_right_cancel₀ hcm
    rw [hQval, ← hcpow, ← pow_add, Nat.sub_add_cancel hj0.1.le, one_mul]
  have hQm1 : Q.coeff (m-1) = 0 := by
    rw [hQcoeff]
    have : B (m-1) = 0 := by simp [hB, hbm1]
    rw [this, zero_mul, mul_zero]

  obtain ⟨q, hq⟩ := (mem_lifts Q).1 ((lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring K) Q).2
    (fun n => ⟨⟨Q.coeff n, hQle n⟩, rfl⟩))
  have hqc : ∀ j, ((q.coeff j : v.valuationSubring) : K) = Q.coeff j := by
    intro j; rw [← hq, coeff_map]; rfl
  set Qb := q.map (residue v.valuationSubring) with hQb
  have hQbc : ∀ j, Qb.coeff j = 0 ↔ v (Q.coeff j) < 1 := by
    intro j; rw [hQb, coeff_map, valuationSubring_residue_eq_zero_iff, hqc]
  have hQb_m : Qb.coeff m ≠ 0 := by rw [Ne, hQbc, hQm]; exact lt_irrefl _
  have hQb_j0 : Qb.coeff j0 ≠ 0 := by rw [Ne, hQbc, hQj0]; exact lt_irrefl _
  have hQb_m1 : Qb.coeff (m-1) = 0 := by
    rw [hQbc, hQm1, _root_.map_zero]; exact zero_lt_one
  have hQb_deg : Qb.natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hQb_m
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (hQbc j).2 (hQhigh j hj)
  have hQb0 : Qb ≠ 0 := fun h => hQb_m (by rw [h, coeff_zero])
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root Qb (by
    rw [degree_eq_natDegree hQb0, hQb_deg]; exact_mod_cast (by omega : m ≠ 0))
  set m' := Qb.rootMultiplicity τ with hm'
  have hm'pos : 1 ≤ m' := (rootMultiplicity_pos hQb0).2 hτ
  have hm'lt : m' < m := by
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨g, hg⟩ := (pow_dvd_pow (X - C τ) hge).trans (pow_rootMultiplicity_dvd Qb τ)
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hQb0 hg
    have hdeg := congrArg natDegree hg
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero τ)) hg0, natDegree_pow, natDegree_X_sub_C,
      mul_one, hQb_deg] at hdeg
    have hg' : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hu : g.coeff 0 ≠ 0 := fun h => hg0 (by rw [hg', h, _root_.map_zero])
    have hnext : Qb.nextCoeff = 0 := by
      rw [nextCoeff_of_natDegree_pos (by omega), hQb_deg]; exact hQb_m1
    rw [hg, hg', mul_comm, nextCoeff_C_mul, (monic_X_sub_C τ).nextCoeff_pow, nextCoeff_X_sub_C]
      at hnext
    have hτ0 : τ = 0 := by
      rcases mul_eq_zero.1 hnext with h | h
      · exact absurd h hu
      · rcases smul_eq_zero.1 h with h | h
        · omega
        · exact neg_eq_zero.1 h
    apply hQb_j0
    rw [hg, hg', hτ0, _root_.map_zero, sub_zero, mul_comm, coeff_C_mul_X_pow, if_neg (by omega)]
  obtain ⟨z, hz⟩ := ih m' hm'lt q τ hQb0 rfl hm'pos

  set c' : v.valuationSubring := ⟨c, hvc1.le⟩ with hc'
  refine ⟨c' * z + a, ?_⟩
  have hQz : Q.eval (z : K) = 0 := by
    rw [← hq, ← valuationSubring_coe_eval, hz.eq_zero]; rfl
  rw [hQ, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X] at hQz
  have hp1 : (p₁.map (algebraMap v.valuationSubring K)).eval (c * z) = 0 := by
    rcases mul_eq_zero.1 hQz with h | h
    · exact absurd h (inv_ne_zero (pow_ne_zero _ hc0))
    · exact h
  have hp2 : p₁.eval (c' * z) = 0 := by
    apply Subtype.ext
    rw [valuationSubring_coe_eval]
    exact hp1
  show p.eval (c' * z + a) = 0
  rw [← taylor_eval, ← hp₁]
  exact hp2

theorem algClosedOfHenselianDivisibleAlgClosedResidue : AlgClosedOfHenselianDivisibleAlgClosedResidue.{u, w} := by
  intro K _ Γ _ v hH hC hA hdiv
  refine IsAlgClosed.of_exists_root _ (fun p hmon hirr => ?_)
  set n := p.natDegree with hn
  have hnpos : 0 < n := Irreducible.natDegree_pos hirr
  obtain ⟨i0, hi0, hmax⟩ := (Finset.range (n+1)).exists_max_image (fun i => v (p.coeff i))
    ⟨n, by simp⟩
  have hge1 : 1 ≤ v (p.coeff i0) := by
    have := hmax n (by simp)
    rwa [hmon.coeff_natDegree, _root_.map_one] at this
  set d := (p.coeff i0)⁻¹ with hd
  have hpi0 : p.coeff i0 ≠ 0 := by
    intro h; rw [h, _root_.map_zero] at hge1; exact absurd hge1 (not_le.2 zero_lt_one)
  have hd0 : d ≠ 0 := inv_ne_zero hpi0
  have hvd : v d ≤ 1 := by rw [hd, map_inv₀]; exact inv_le_one_of_one_le₀ hge1
  have hdp : ∀ i, v (d * p.coeff i) ≤ 1 := by
    intro i
    by_cases hi : i ≤ n
    · rw [_root_.map_mul, hd, map_inv₀, mul_comm]
      exact mul_inv_le_one_of_le₀ (hmax i (by simp; omega)) zero_le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, _root_.map_zero]; exact zero_le
  set Q := p.scaleRoots d with hQ
  have hQn : Q.coeff n = 1 := by
    rw [hQ, coeff_scaleRoots, ← hn, Nat.sub_self, pow_zero, mul_one, hmon.coeff_natDegree]
  have hQhi : ∀ i, n < i → Q.coeff i = 0 := by
    intro i hi
    rw [hQ, coeff_scaleRoots, coeff_eq_zero_of_natDegree_lt hi, zero_mul]
  have hQle : ∀ i, v (Q.coeff i) ≤ 1 := by
    intro i
    rcases lt_or_ge i n with hi | hi
    · have : p.coeff i * d ^ (n - i) = (d * p.coeff i) * d ^ (n - i - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
      rw [hQ, coeff_scaleRoots, ← hn, this, _root_.map_mul, _root_.map_pow]
      exact mul_le_one' (hdp i) (pow_le_one₀ zero_le hvd)
    · rcases eq_or_lt_of_le hi with h | h
      · rw [← h, hQn, _root_.map_one]
      · rw [hQhi i h, _root_.map_zero]; exact zero_le
  obtain ⟨q, hq⟩ := (mem_lifts Q).1 ((lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring K) Q).2
    (fun k => ⟨⟨Q.coeff k, hQle k⟩, rfl⟩))
  have hqc : ∀ j, ((q.coeff j : v.valuationSubring) : K) = Q.coeff j := by
    intro j; rw [← hq, coeff_map]; rfl
  set Qb := q.map (residue v.valuationSubring) with hQb
  have hQb_n : Qb.coeff n ≠ 0 := by
    rw [hQb, coeff_map, Ne, valuationSubring_residue_eq_zero_iff, hqc, hQn, _root_.map_one]; exact lt_irrefl _
  have hQb_deg : Qb.natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hQb_n
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hQb, coeff_map, valuationSubring_residue_eq_zero_iff, hqc, hQhi j hj, _root_.map_zero]; exact zero_lt_one
  have hQb0 : Qb ≠ 0 := fun h => hQb_n (by rw [h, coeff_zero])
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root Qb (by
    rw [degree_eq_natDegree hQb0, hQb_deg]; exact_mod_cast hnpos.ne')
  obtain ⟨z, hz⟩ := exists_root_of_residue_rootMultiplicity v hdiv (Qb.rootMultiplicity τ) q τ hQb0 rfl
    ((rootMultiplicity_pos hQb0).2 hτ)
  have hQz : Q.eval (z : K) = 0 := by
    rw [← hq, ← valuationSubring_coe_eval, hz.eq_zero]; rfl
  refine ⟨(z : K) / d, ?_⟩
  have h := scaleRoots_eval_mul p ((z : K) / d) d
  rw [mul_div_cancel₀ _ hd0, ← hQ, hQz] at h
  rcases mul_eq_zero.1 h.symm with h' | h'
  · exact absurd h' (pow_ne_zero _ hd0)
  · exact h'

end Main

end Foliation.Algebra
