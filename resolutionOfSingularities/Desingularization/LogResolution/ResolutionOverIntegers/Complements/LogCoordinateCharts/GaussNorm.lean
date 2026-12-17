import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_iff_isUnit {R : Subalgebra k K} (a : R) : IsUnitIn R (a : K) ↔ IsUnit a := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    refine ⟨⟨a, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
      exact mul_inv_cancel₀ h0
    · apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
      exact inv_mul_cancel₀ h0
  · rintro ⟨u, rfl⟩
    refine ⟨u.1.2, fun h => ?_, ?_⟩
    · have h1 : ((u.1 * u.inv : R) : K) = 1 := by rw [u.val_inv]; rfl
      rw [Subalgebra.coe_mul, h, zero_mul] at h1
      exact zero_ne_one h1
    · have h1 : ((u.1 * u.inv : R) : K) = 1 := by rw [u.val_inv]; rfl
      rw [Subalgebra.coe_mul] at h1
      rw [inv_eq_of_mul_eq_one_right h1]
      exact u.inv.2

section
variable (w : LocalSeminorm k K)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h := w.mul (-1) (neg_mem w.R.one_mem) (-1) (neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h := w.mul (-1) (neg_mem w.R.one_mem) x hx
  rw [neg_one_mul, toFun_neg_one, one_mul] at h
  exact h

theorem toFun_add_eq_of_toFun_eq_zero {x m : K} (hx : x ∈ w.R) (hm : m ∈ w.R) (h0 : w.v m = 0) : w.v (x + m) = w.v x := by
  apply le_antisymm
  · calc w.v (x + m) ≤ max (w.v x) (w.v m) := w.add x hx m hm
      _ = w.v x := by rw [h0]; exact max_eq_left (w.nonneg x)
  · have h := w.add (x + m) (add_mem hx hm) (-m) (neg_mem hm)
    rw [add_neg_cancel_right, toFun_neg w hm, h0] at h
    exact h.trans (max_eq_left (w.nonneg _)).le

variable [IsLocalRing w.R]

theorem toFun_eq_zero_iff (a : w.R) : w.v (a : K) = 0 ↔ a ∈ IsLocalRing.maximalIdeal w.R := by
  rw [w.supp _ a.2, isUnitIn_iff_isUnit, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

noncomputable def residueValue (x : IsLocalRing.ResidueField w.R) : ℝ :=
  w.v ((IsLocalRing.residue_surjective x).choose : K)

theorem residueValue_residue (a : w.R) : residueValue w (IsLocalRing.residue w.R a) = w.v (a : K) := by
  unfold residueValue
  set b := (IsLocalRing.residue_surjective (IsLocalRing.residue w.R a)).choose with hb
  have hb' : IsLocalRing.residue w.R b = IsLocalRing.residue w.R a :=
    (IsLocalRing.residue_surjective (IsLocalRing.residue w.R a)).choose_spec
  have hm : b - a ∈ IsLocalRing.maximalIdeal w.R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hb', sub_self]
  have h0 : w.v ((b - a : w.R) : K) = 0 := (toFun_eq_zero_iff w _).2 hm
  have := toFun_add_eq_of_toFun_eq_zero w a.2 (b - a).2 h0
  rw [← this]
  congr 1
  simp

noncomputable def residueAbsoluteValue : AbsoluteValue (IsLocalRing.ResidueField w.R) ℝ where
  toFun := residueValue w
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    rw [← map_mul, residueValue_residue, residueValue_residue, residueValue_residue, Subalgebra.coe_mul]
    exact w.mul _ a.2 _ b.2
  nonneg' _ := w.nonneg _
  eq_zero' y := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    rw [residueValue_residue, IsLocalRing.residue_eq_zero_iff]; exact toFun_eq_zero_iff w a
  add_le' x y := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    rw [← map_add, residueValue_residue, residueValue_residue, residueValue_residue, Subalgebra.coe_add]
    exact (w.add _ a.2 _ b.2).trans (max_le_add_of_nonneg (w.nonneg _) (w.nonneg _))

theorem residueAbv_residue (a : w.R) : residueAbsoluteValue w (IsLocalRing.residue w.R a) = w.v (a : K) := residueValue_residue w a

theorem isNonarchimedean_residueAbv : IsNonarchimedean (residueAbsoluteValue w) := by
  intro x y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  rw [← map_add, residueAbv_residue, residueAbv_residue, residueAbv_residue, Subalgebra.coe_add]
  exact w.add _ a.2 _ b.2

noncomputable def gaussNormResidue (ρ : ℝ) (P : (w.R)[X]) : ℝ := (P.map (IsLocalRing.residue w.R)).gaussNorm (residueAbsoluteValue w) ρ

variable {w} {ρ : ℝ}

theorem gaussNorm_mul (hρ : 0 < ρ) (P Q : (w.R)[X]) : gaussNormResidue w ρ (P * Q) = gaussNormResidue w ρ P * gaussNormResidue w ρ Q := by
  unfold gaussNormResidue
  rw [Polynomial.map_mul]
  exact Polynomial.gaussNorm_mul (isNonarchimedean_residueAbv w) hρ _ _

theorem gaussNorm_add_le (hρ : 0 < ρ) (P Q : (w.R)[X]) : gaussNormResidue w ρ (P + Q) ≤ max (gaussNormResidue w ρ P) (gaussNormResidue w ρ Q) := by
  unfold gaussNormResidue
  rw [Polynomial.map_add]
  exact isNonarchimedean_gaussNorm (residueAbsoluteValue w) (isNonarchimedean_residueAbv w) hρ.le _ _

theorem gaussNorm_nonneg (hρ : 0 < ρ) (P : (w.R)[X]) : 0 ≤ gaussNormResidue w ρ P := by
  unfold gaussNormResidue
  exact (P.map _).gaussNorm_nonneg _ hρ.le

theorem gaussNorm_C (a : w.R) : gaussNormResidue w ρ (C a) = w.v (a : K) := by
  unfold gaussNormResidue
  rw [Polynomial.map_C, Polynomial.gaussNorm_C, residueAbv_residue]

theorem gaussNorm_one : gaussNormResidue w ρ 1 = 1 := by
  rw [← Polynomial.C_1, gaussNorm_C]
  simpa using w.one

theorem gaussNorm_X : gaussNormResidue w ρ X = ρ := by
  unfold gaussNormResidue
  rw [Polynomial.map_X, ← Polynomial.monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one]

theorem gaussNorm_eq_zero_iff (hρ : 0 < ρ) (P : (w.R)[X]) : gaussNormResidue w ρ P = 0 ↔ P.map (IsLocalRing.residue w.R) = 0 :=
  Polynomial.gaussNorm_eq_zero_iff _ _ (fun x hx => (AbsoluteValue.eq_zero _).1 hx) hρ

theorem exists_toFun_coeff_ne_zero_of_gaussNorm_ne_zero (hρ : 0 < ρ) {P : (w.R)[X]} (h : gaussNormResidue w ρ P ≠ 0) : ∃ i, w.v (P.coeff i : K) ≠ 0 := by
  rw [Ne, gaussNorm_eq_zero_iff hρ] at h
  obtain ⟨i, hi⟩ := Polynomial.ext_iff.not.1 h |> not_forall.1
  refine ⟨i, fun h0 => hi ?_⟩
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, IsLocalRing.residue_eq_zero_iff]
  exact (toFun_eq_zero_iff w _).1 h0

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
