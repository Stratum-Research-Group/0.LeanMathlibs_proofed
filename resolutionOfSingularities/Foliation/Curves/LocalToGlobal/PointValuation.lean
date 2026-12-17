import Foliation.Compat.Torification.ToricLogRegularity
import Mathlib

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels

noncomputable def negLog (t : ℝ) : WithTop ℝ := by
  classical exact if t = 0 then ⊤ else ((-Real.log t : ℝ) : WithTop ℝ)

theorem negLog_zero : negLog 0 = ⊤ := by simp [negLog]

theorem negLog_one : negLog 1 = 0 := by simp [negLog]

theorem negLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : negLog (a * b) = negLog a + negLog b := by
  classical
  by_cases h0 : a = 0
  · simp [negLog, h0]
  by_cases h1 : b = 0
  · simp [negLog, h1]
  have hab : a * b ≠ 0 := mul_ne_zero h0 h1
  simp only [negLog, h0, h1, hab, if_false]
  rw [← WithTop.coe_add, Real.log_mul h0 h1]; congr 1; ring

theorem negLog_le_negLog {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : negLog b ≤ negLog a := by
  classical
  by_cases h0 : a = 0
  · simp [negLog, h0]
  have hb0 : b ≠ 0 := by intro hb; rw [hb] at hab; exact h0 (le_antisymm hab ha)
  simp only [negLog, h0, hb0, if_false]
  exact WithTop.coe_le_coe.mpr (neg_le_neg (Real.log_le_log (lt_of_le_of_ne ha (Ne.symm h0)) hab))

theorem min_negLog_le_negLog_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min (negLog a) (negLog b) ≤ negLog (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact min_le_right _ _
  · rw [max_eq_left h]; exact min_le_left _ _

theorem negLog_eq_top {a : ℝ} : negLog a = ⊤ ↔ a = 0 := by
  classical
  by_cases h : a = 0 <;> simp [negLog, h]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_iff_isUnitIn (R : Subalgebra k K) (x : R) : IsUnit x ↔ IsUnitIn R (x : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.1.2, ?_, ?_⟩
    · intro h
      have : ((u.1 * u.2 : R) : K) = 1 := by rw [u.3]; rfl
      rw [Subalgebra.coe_mul, h, zero_mul] at this; exact zero_ne_one this
    · have h1 : ((u.1 : R) : K) * ((u.2 : R) : K) = 1 := by
        rw [← Subalgebra.coe_mul, u.3]; rfl
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact (u.2 : R).2
  · rintro ⟨-, h0, hi⟩
    refine IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext ?_)
    show (x : K) * (x : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0

theorem pt_v_zero (w : SeminormPoint k K) : w.v 0 = 0 := by
  have h := (w.supp 0 w.R.zero_mem).mpr (fun h => h.2.1 rfl)
  exact h

theorem pt_isLocalRing (w : SeminormPoint k K) : IsLocalRing w.R := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  simp only [mem_nonunits_iff, isUnit_iff_isUnitIn] at ha hb ⊢
  have ha' : w.v a = 0 := (w.supp a a.2).mpr ha
  have hb' : w.v b = 0 := (w.supp b b.2).mpr hb
  have hab := w.add a a.2 b b.2
  rw [ha', hb', max_self] at hab
  have : w.v ((a + b : w.R) : K) = 0 := le_antisymm hab (w.nonneg _)
  exact (w.supp _ (a + b).2).mp this

theorem pt_v_eq_of_v_sub_eq_zero (w : SeminormPoint k K) {a b : K} (ha : a ∈ w.R) (hb : b ∈ w.R) (hab : w.v (a - b) = 0) :
    w.v a = w.v b := by
  have hs : a - b ∈ w.R := w.R.sub_mem ha hb
  apply le_antisymm
  · have h := w.add b hb (a - b) hs
    rw [add_sub_cancel, hab] at h
    exact h.trans (max_le le_rfl (w.nonneg b))
  · have h := w.add a ha (-(a - b)) (w.R.neg_mem hs)
    have hn : w.v (-(a - b)) = 0 := by
      have h2 := w.supp (a - b) hs
      have h3 := w.supp (-(a - b)) (w.R.neg_mem hs)
      rw [h3]; intro hu; apply (h2.mp hab)
      refine ⟨hs, fun h0 => hu.2.1 (by rw [h0, neg_zero]), ?_⟩
      have := w.R.neg_mem hu.2.2
      rwa [inv_neg, neg_neg] at this
    rw [show a + -(a - b) = b by ring, hn] at h
    exact h.trans (max_le le_rfl (w.nonneg a))

section ResVal

variable (w : SeminormPoint k K)

attribute [local instance] pt_isLocalRing

noncomputable def residueNegLogFun : IsLocalRing.ResidueField w.R → WithTop ℝ := fun y =>
  negLog (w.v ((Function.surjInv (IsLocalRing.residue_surjective (R := w.R)) y : w.R) : K))

theorem residueNegLogFun_residue (x : w.R) : residueNegLogFun w (IsLocalRing.residue w.R x) = negLog (w.v x) := by
  unfold residueNegLogFun
  congr 1
  set y := Function.surjInv (IsLocalRing.residue_surjective (R := w.R)) (IsLocalRing.residue w.R x)
  have hy : IsLocalRing.residue w.R y = IsLocalRing.residue w.R x :=
    Function.surjInv_eq (IsLocalRing.residue_surjective (R := w.R)) _
  have hy' : y - x ∈ IsLocalRing.maximalIdeal w.R := Ideal.Quotient.eq.mp hy
  have hm : ¬ IsUnit (y - x) := (IsLocalRing.mem_maximalIdeal _).mp hy'
  rw [isUnit_iff_isUnitIn] at hm
  have h0 : w.v ((y - x : w.R) : K) = 0 := (w.supp _ (y - x).2).mpr hm
  exact pt_v_eq_of_v_sub_eq_zero w y.2 x.2 h0

theorem pt_v_mul (x y : w.R) : w.v ((x * y : w.R) : K) = w.v x * w.v y := w.mul x x.2 y y.2

noncomputable def residueNegLogAddValuation : AddValuation (IsLocalRing.ResidueField w.R) (WithTop ℝ) :=
  AddValuation.of (residueNegLogFun w)
    (by
      rw [show (0 : IsLocalRing.ResidueField w.R) = IsLocalRing.residue w.R 0 from (map_zero _).symm,
        residueNegLogFun_residue]
      show negLog (w.v 0) = ⊤
      rw [pt_v_zero, negLog_zero])
    (by
      rw [show (1 : IsLocalRing.ResidueField w.R) = IsLocalRing.residue w.R 1 from (map_one _).symm,
        residueNegLogFun_residue]
      show negLog (w.v 1) = 0
      rw [w.one, negLog_one])
    (by
      intro a b
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective b
      rw [← map_add, residueNegLogFun_residue, residueNegLogFun_residue, residueNegLogFun_residue]
      have h := w.add x x.2 y y.2
      calc min (negLog (w.v x)) (negLog (w.v y)) ≤ negLog (max (w.v x) (w.v y)) :=
            min_negLog_le_negLog_max (w.nonneg _) (w.nonneg _)
        _ ≤ negLog (w.v ((x + y : w.R) : K)) := negLog_le_negLog (w.nonneg _) h)
    (by
      intro a b
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective b
      rw [← map_mul, residueNegLogFun_residue, residueNegLogFun_residue, residueNegLogFun_residue, pt_v_mul,
        negLog_mul (w.nonneg _) (w.nonneg _)])

theorem residueNegLogAddValuation_residue (x : w.R) : residueNegLogAddValuation w (IsLocalRing.residue w.R x) = negLog (w.v x) :=
  residueNegLogFun_residue w x

end ResVal

section TopVal

variable (w : SeminormPoint k K) (hR : w.R = ⊤)

noncomputable def negLogAddValuation : AddValuation K (WithTop ℝ) :=
  AddValuation.of (fun a => negLog (w.v a))
    (by show negLog (w.v 0) = ⊤; rw [pt_v_zero, negLog_zero])
    (by show negLog (w.v 1) = 0; rw [w.one, negLog_one])
    (by
      intro a b
      have h := w.add a (hR ▸ Algebra.mem_top) b (hR ▸ Algebra.mem_top)
      exact (min_negLog_le_negLog_max (w.nonneg _) (w.nonneg _)).trans (negLog_le_negLog (w.nonneg _) h))
    (by
      intro a b
      show negLog (w.v (a * b)) = negLog (w.v a) + negLog (w.v b)
      rw [w.mul a (hR ▸ Algebra.mem_top) b (hR ▸ Algebra.mem_top), negLog_mul (w.nonneg _) (w.nonneg _)])

theorem negLogAddValuation_apply (a : K) : negLogAddValuation w hR a = negLog (w.v a) := rfl

theorem negLogAddValuation_algebraMap_eq_zero (c : k) (hc : c ≠ 0) : negLogAddValuation w hR (algebraMap k K c) = 0 := by
  have h1 := w.triv c
  have h2 := w.triv c⁻¹
  have hm := w.mul (algebraMap k K c) (hR ▸ Algebra.mem_top) (algebraMap k K c⁻¹) (hR ▸ Algebra.mem_top)
  rw [← map_mul, mul_inv_cancel₀ hc, map_one, w.one] at hm
  have hv : w.v (algebraMap k K c) = 1 := by
    nlinarith [w.nonneg (algebraMap k K c), w.nonneg (algebraMap k K c⁻¹)]
  rw [negLogAddValuation_apply, hv, negLog_one]

end TopVal

end Foliation.Curves.LocalToGlobal
