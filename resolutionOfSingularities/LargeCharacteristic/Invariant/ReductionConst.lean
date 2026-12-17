import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.LimitLemma.SettingFacts

noncomputable section

namespace LargeCharacteristic

open Polynomial LimitLemma

theorem reductionConst_map_eq_pow {σ K : Type*} [Fintype σ] [Field K] (v : Centre σ K)
    {P : (MvPowerSeries σ K)[X]} (hP : P.Monic) {μ : ℕ} (hdeg : P.natDegree = μ)
    (c : MvPowerSeries σ K)
    (h : ∀ l, 1 ≤ l → l ≤ μ → (taylor c P).coeff (μ - l) ∈ v.ideal l) :
    P.map MvPowerSeries.constantCoeff = (X - C (MvPowerSeries.constantCoeff c)) ^ μ := by
  have hcomp : P = (taylor c P).comp (X - C c) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hT : (taylor c P).map MvPowerSeries.constantCoeff = X ^ μ := by
    ext m
    rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy m μ with hm | rfl | hm
    · rw [if_neg hm.ne]
      have hl := h (μ - m) (by omega) (by omega)
      rw [show μ - (μ - m) = m by omega] at hl
      have hmem := v.ideal_le_seriesMaximalIdeal (Nat.cast_pos.mpr (by omega)) hl
      exact mem_seriesMaximalIdeal.1 hmem
    · rw [if_pos rfl, ← hdeg, coeff_taylor_natDegree, hP.leadingCoeff, map_one]
    · rw [if_neg hm.ne', coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor, hdeg]),
        map_zero]
  conv_lhs => rw [hcomp]
  rw [map_comp, hT, X_pow_comp]
  simp

theorem reductionConst_isIntegral_of_eq_pow {O K : Type*} [CommRing O] [Field K] [Algebra O K]
    {c₀ : K} {μ : ℕ} (hμ : 0 < μ) {Q : K[X]} (hQ : Q = (X - C c₀) ^ μ)
    (hint : ∀ n, IsIntegral O (Q.coeff n)) : IsIntegral O c₀ := by
  have hl : Q ∈ lifts (algebraMap (integralClosure O K) K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨Q.coeff n, hint n⟩, rfl⟩
  have hmon : Q.Monic := by
    rw [hQ]
    exact (monic_X_sub_C c₀).pow μ
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hmon
  have h1 : IsIntegral (integralClosure O K) c₀ :=
    ⟨q, hqm, by rw [← eval_map, hq, hQ]; simp [hμ.ne']⟩
  exact isIntegral_trans c₀ h1

variable {p m : ℕ} {ι : Type*}

theorem reductionConst_isIntegral (S : Setting p m) (F : MonicSystem S.Lam ι) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff (c i)) := by
  have hQ := reductionConst_map_eq_pow S.centre ((F.map S.io).monic i)
    ((F.map S.io).natDegree_eq i) (c i) (fun l h1 h2 => hadm.2 i l h1 h2)
  refine reductionConst_isIntegral_of_eq_pow F.deg_pos hQ fun n => ?_
  rw [coeff_map, MonicSystem.map_f, coeff_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact S.io_isExpansion.isIntegral_coeff _ 0

theorem reductionConst_eq_C_add_sum {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPowerSeries (Fin n) R) :
    ∃ h : Fin n → MvPowerSeries (Fin n) R,
      f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) + ∑ s, MvPowerSeries.X s * h s := by
  classical
  let A : Fin n → (Fin n →₀ ℕ) → Prop := fun s m => 0 < m s ∧ ∀ t < s, m t = 0
  let g : Fin n → MvPowerSeries (Fin n) R := fun s m => if A s m then MvPowerSeries.coeff m f else 0
  have hdvd : ∀ s, (MvPowerSeries.X s : MvPowerSeries (Fin n) R) ∣ g s := fun s =>
    MvPowerSeries.X_dvd_iff.2 fun m hm => by
      change (if A s m then _ else _) = 0
      rw [if_neg]
      exact fun h => (Nat.lt_irrefl 0 (hm ▸ h.1))
  choose h hh using hdvd
  refine ⟨h, ?_⟩
  ext m
  rw [map_add, MvPowerSeries.coeff_C, map_sum]
  simp_rw [← hh]
  change _ = _ + ∑ s, (if A s m then MvPowerSeries.coeff m f else 0)
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [Finset.sum_eq_zero fun s _ => if_neg fun h => by have h1 := h.1; simp at h1, add_zero]
  · rw [if_neg hm, zero_add]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
    set s₀ := m.support.min' hne
    have hs₀ : A s₀ m := by
      refine ⟨Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (m.support.min'_mem hne)), fun t ht => ?_⟩
      by_contra hne'
      exact absurd (m.support.min'_le t (Finsupp.mem_support_iff.2 hne')) (not_le.2 ht)
    rw [Finset.sum_eq_single s₀ (fun s _ hs => if_neg fun hA => ?_) (fun h => absurd
      (Finset.mem_univ _) h), if_pos hs₀]
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact (Nat.lt_irrefl 0) (by simpa [hs₀.2 s hlt] using hA.1)
    · exact (Finsupp.mem_support_iff.1 (m.support.min'_mem hne)) (hA.2 s₀ hgt)

theorem reductionConst_X_mul_ne_one {k K' : Type*} [Field k] [Field K']
    [Algebra (PowerSeries k) K'] [Algebra (LaurentSeries k) K']
    [IsScalarTower (PowerSeries k) (LaurentSeries k) K'] (v : K')
    (hv : IsIntegral (PowerSeries k) v) :
    algebraMap (PowerSeries k) K' PowerSeries.X * v ≠ 1 := by
  intro h1
  set xK := algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X
  have hxK : xK ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))]
    exact PowerSeries.X_ne_zero
  have hv' : v = algebraMap (LaurentSeries k) K' xK⁻¹ := by
    rw [map_inv₀]
    refine eq_inv_of_mul_eq_one_right ?_
    rwa [← IsScalarTower.algebraMap_apply]
  rw [hv', isIntegral_algebraMap_iff] at hv
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hv
  have hXw : PowerSeries.X * w = 1 := by
    apply IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
    rw [map_mul, hw, map_one]
    exact mul_inv_cancel₀ hxK
  have hu : IsUnit (PowerSeries.X : PowerSeries k) := ⟨⟨PowerSeries.X, w, hXw, by rw [mul_comm]; exact hXw⟩, rfl⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hu
  exact not_isUnit_zero hu

theorem reductionConst_ev_nonunit (S : Setting p m) (g : S.Lam)
    (hg : PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff g) = 0)
    (y : S.K') (hy : IsIntegral (PowerSeries S.k) y) : S.ev g * y ≠ 1 := by
  classical
  have := S.integralClosure_isDiscreteValuationRing.1
  let E : S.Lam →+* S.K' := MvPowerSeries.constantCoeff.comp S.io
  have hE : ∀ a, S.ev a = E a := fun a => rfl
  have hint : ∀ a, IsIntegral (PowerSeries S.k) (E a) := fun a => by
    rw [← hE, Setting.ev, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact S.io_isExpansion.isIntegral_coeff a 0
  obtain ⟨h, hh⟩ := reductionConst_eq_C_add_sum g
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.2 hg
  have hEg : E g = algebraMap (PowerSeries S.k) S.K' PowerSeries.X *
      algebraMap (PowerSeries S.k) S.K' u + ∑ s, S.xi s * E (h s) := by
    conv_lhs => rw [hh]
    simp only [E, map_add, map_sum, map_mul, RingHom.comp_apply, S.io_isExpansion.apply_C,
      S.io_isExpansion.apply_X, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X,
      add_zero, hu]
  set O' := integralClosure (PowerSeries S.k) S.K'
  have hX : algebraMap (PowerSeries S.k) O' PowerSeries.X ∈ IsLocalRing.maximalIdeal O' := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu'
    obtain ⟨v, hv⟩ := hu'.exists_right_inv
    apply reductionConst_X_mul_ne_one (v : S.K') v.2
    have := congrArg Subtype.val hv
    simpa using this
  have hxi : ∀ s, (⟨S.xi s, S.xi_isIntegral s⟩ : O') ∈ IsLocalRing.maximalIdeal O' := by
    intro s
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu'
    obtain ⟨v, hv⟩ := hu'.exists_right_inv
    exact S.xi_nonunit s v v.2 (congrArg Subtype.val hv)
  have hEq : (⟨E g, hint g⟩ : O') = algebraMap (PowerSeries S.k) O' PowerSeries.X *
      algebraMap (PowerSeries S.k) O' u + ∑ s, (⟨S.xi s, S.xi_isIntegral s⟩ : O') * ⟨E (h s), hint _⟩ := by
    apply Subtype.ext
    simpa using hEg
  have hmax : (⟨E g, hint g⟩ : O') ∈ IsLocalRing.maximalIdeal O' := by
    rw [hEq]
    exact add_mem (Ideal.mul_mem_right _ _ hX)
      (Ideal.sum_mem _ fun s _ => Ideal.mul_mem_right _ _ (hxi s))
  intro h1
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmax
  exact hmax ⟨⟨⟨E g, hint g⟩, ⟨y, hy⟩, Subtype.ext (by simpa [hE] using h1),
    Subtype.ext (by simpa [hE, mul_comm] using h1)⟩, rfl⟩

theorem reductionConst_nonunit [Fact p.Prime] (S : Setting p m) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (y : S.K')
    (hy : IsIntegral (PowerSeries S.k) y) :
    MvPowerSeries.constantCoeff (c i) * y ≠ 1 := by
  intro h1
  have hQ := reductionConst_map_eq_pow S.centre ((F.map S.io).monic i)
    ((F.map S.io).natDegree_eq i) (c i) (fun l h1 h2 => hadm.2 i l h1 h2)
  set a₀ := (F.f i).coeff 0
  have hev : S.ev a₀ = (-MvPowerSeries.constantCoeff (c i)) ^ F.deg := by
    have := congrArg (fun P : S.K'[X] => P.coeff 0) hQ
    simp only [coeff_map, MonicSystem.map_f, MonicSystem.map_deg] at this
    rw [Setting.ev, this, coeff_zero_eq_eval_zero]
    simp
  have hred : PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff a₀) = 0 := by
    have := congrArg (fun P : S.k[X] => P.coeff 0) (hW i)
    simp only [coeff_map, MonicSystem.map_f, coeff_X_pow, MonicSystem.map_deg,
      if_neg F.deg_pos.ne] at this
    simpa [Setting.red, a₀] using this
  refine reductionConst_ev_nonunit S a₀ hred ((-y) ^ F.deg) (hy.neg.pow _) ?_
  rw [hev, ← mul_pow, neg_mul_neg, h1, one_pow]

end LargeCharacteristic

end
