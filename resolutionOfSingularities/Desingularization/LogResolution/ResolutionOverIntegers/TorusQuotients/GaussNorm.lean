import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebraOfPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def supportIdeal (w : LocalSeminorm k K) : Ideal w.R where
  carrier := {x | w.v (x : K) = 0}
  zero_mem' := RadiusTorsor.toFun_zero w
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have := w.add _ a.2 _ b.2
    rw [ha, hb, max_self] at this
    exact le_antisymm (by simpa using this) (w.nonneg _)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [Subalgebra.coe_mul, w.mul _ c.2 _ a.2, ha, mul_zero]

theorem mem_supportIdeal_iff (w : LocalSeminorm k K) (x : w.R) : x ∈ supportIdeal w ↔ w.v (x : K) = 0 := Iff.rfl

theorem apply_eq_of_apply_sub_eq_zero (w : LocalSeminorm k K) {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) (h : w.v (x - y) = 0) :
    w.v x = w.v y := by
  have hxy : x - y ∈ w.R := sub_mem hx hy
  have h1 : w.v x ≤ w.v y := by
    have := w.add _ hy _ hxy
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (w.nonneg _))
  have h2 : w.v y ≤ w.v x := by
    have hyx : y - x ∈ w.R := sub_mem hy hx
    have h' : w.v (y - x) = 0 := by rw [← neg_sub, RadiusTorsor.toFun_neg w hxy, h]
    have := w.add _ hx _ hyx
    rw [add_sub_cancel, h'] at this
    exact this.trans (max_le le_rfl (w.nonneg _))
  exact le_antisymm h1 h2

instance instIsMaximalSupportIdeal (w : LocalSeminorm k K) : (supportIdeal w).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hxJ hx => ?_⟩
  · have : w.v ((1 : w.R) : K) = 0 := h
    simp [w.one] at this
  · have hv : w.v (x : K) ≠ 0 := hxJ
    have hu : IsUnitIn w.R (x : K) := by
      by_contra hn
      exact hv ((w.supp _ x.2).2 hn)
    have hinv : ((x : K)⁻¹) ∈ w.R := hu.2.2
    have : (⟨(x : K)⁻¹, hinv⟩ : w.R) * x = 1 := by
      ext
      simp [inv_mul_cancel₀ hu.2.1]
    rw [← this]
    exact J.mul_mem_left _ hx

abbrev residueField (w : LocalSeminorm k K) := w.R ⧸ supportIdeal w

noncomputable instance instFieldResidueField (w : LocalSeminorm k K) : Field (residueField w) := Ideal.Quotient.field _

noncomputable def residueRepresentative (w : LocalSeminorm k K) (q : residueField w) : w.R := (Ideal.Quotient.mk_surjective q).choose

theorem apply_residueRepresentative_mk (w : LocalSeminorm k K) (x : w.R) : w.v (residueRepresentative w (Ideal.Quotient.mk _ x) : K) = w.v (x : K) := by
  have h := (Ideal.Quotient.mk_surjective (I := supportIdeal w) (Ideal.Quotient.mk _ x)).choose_spec
  have h' : residueRepresentative w (Ideal.Quotient.mk _ x) - x ∈ supportIdeal w := Ideal.Quotient.eq.1 h
  exact apply_eq_of_apply_sub_eq_zero w (residueRepresentative w _).2 x.2 (by simpa [mem_supportIdeal_iff] using h')

noncomputable def residueAbsoluteValue (w : LocalSeminorm k K) : AbsoluteValue (residueField w) ℝ where
  toFun q := w.v (residueRepresentative w q : K)
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, apply_residueRepresentative_mk, apply_residueRepresentative_mk, apply_residueRepresentative_mk]
    exact w.mul _ x.2 _ y.2
  nonneg' q := w.nonneg _
  eq_zero' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [apply_residueRepresentative_mk, Ideal.Quotient.eq_zero_iff_mem, mem_supportIdeal_iff]
  add_le' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, apply_residueRepresentative_mk, apply_residueRepresentative_mk, apply_residueRepresentative_mk]
    have := w.add _ x.2 _ y.2
    have h1 := w.nonneg (x : K)
    have h2 := w.nonneg (y : K)
    exact this.trans (max_le (by linarith) (by linarith))

theorem residueAbsoluteValue_mk (w : LocalSeminorm k K) (x : w.R) : residueAbsoluteValue w (Ideal.Quotient.mk _ x) = w.v (x : K) := apply_residueRepresentative_mk w x

theorem isNonarchimedean_residueAbsoluteValue (w : LocalSeminorm k K) : IsNonarchimedean (residueAbsoluteValue w) := by
  intro a b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, residueAbsoluteValue_mk, residueAbsoluteValue_mk, residueAbsoluteValue_mk]
  exact w.add _ x.2 _ y.2

noncomputable def gaussNorm (w : LocalSeminorm k K) (t : ℝ) (P : (w.R)[X]) : ℝ :=
  (P.map (Ideal.Quotient.mk (supportIdeal w))).gaussNorm (residueAbsoluteValue w) t

theorem gaussNorm_mul (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) (P Q : (w.R)[X]) : gaussNorm w t (P * Q) = gaussNorm w t P * gaussNorm w t Q := by
  unfold gaussNorm
  rw [Polynomial.map_mul]
  exact Polynomial.gaussNorm_mul (isNonarchimedean_residueAbsoluteValue w) ht _ _

theorem gaussNorm_add_le (w : LocalSeminorm k K) {t : ℝ} (ht : 0 ≤ t) (P Q : (w.R)[X]) :
    gaussNorm w t (P + Q) ≤ max (gaussNorm w t P) (gaussNorm w t Q) := by
  unfold gaussNorm
  rw [Polynomial.map_add]
  exact Polynomial.isNonarchimedean_gaussNorm (residueAbsoluteValue w) (isNonarchimedean_residueAbsoluteValue w) ht _ _

theorem gaussNorm_nonneg (w : LocalSeminorm k K) {t : ℝ} (ht : 0 ≤ t) (P : (w.R)[X]) : 0 ≤ gaussNorm w t P :=
  Polynomial.gaussNorm_nonneg _ _ ht

theorem gaussNorm_C (w : LocalSeminorm k K) (t : ℝ) (a : w.R) : gaussNorm w t (C a) = w.v (a : K) := by
  unfold gaussNorm
  rw [Polynomial.map_C, Polynomial.gaussNorm_C, residueAbsoluteValue_mk]

theorem gaussNorm_X (w : LocalSeminorm k K) (t : ℝ) : gaussNorm w t X = t := by
  unfold gaussNorm
  rw [Polynomial.map_X, ← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial, map_one,
    one_mul, pow_one]

theorem gaussNorm_eq_zero_iff (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) (P : (w.R)[X]) :
    gaussNorm w t P = 0 ↔ ∀ i, w.v (P.coeff i : K) = 0 := by
  unfold gaussNorm
  rw [Polynomial.gaussNorm_eq_zero_iff _ _ (fun x hx => (AbsoluteValue.eq_zero _).1 hx) ht]
  constructor
  · intro h i
    have := congrArg (fun p => Polynomial.coeff p i) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  · intro h
    ext i
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h i

theorem gaussNorm_one (w : LocalSeminorm k K) (t : ℝ) : gaussNorm w t 1 = 1 := by
  rw [← Polynomial.C_1, gaussNorm_C]
  simpa using w.one

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
