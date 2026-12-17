import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra

variable {n : ℕ}

def monomialUnits {Λ : Type*} [CommRing Λ] (s : Fin n → Λˣ) : Multiplicative (Fin n → ℤ) →* Λ where
  toFun m := ((∏ a, s a ^ (Multiplicative.toAdd m a) : Λˣ) : Λ)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

def evalUnits {Λ : Type*} [CommRing Λ] (s : Fin n → Λˣ) : AddMonoidAlgebra Λ (Fin n → ℤ) →ₐ[Λ] Λ :=
  AddMonoidAlgebra.lift Λ Λ (Fin n → ℤ) (monomialUnits s)

theorem evalUnits_single {Λ : Type*} [CommRing Λ] (s : Fin n → Λˣ) (m : Fin n → ℤ) (c : Λ) :
    evalUnits s (single m c) = c * ((∏ a, s a ^ m a : Λˣ) : Λ) := by
  simp [evalUnits, monomialUnits]

theorem map_evalUnits {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (s : Fin n → Λˣ)
    (F : AddMonoidAlgebra Λ (Fin n → ℤ)) :
    f (evalUnits s F) = evalUnits (fun a => Units.map (f : Λ →* Λ') (s a)) (mapRingHom _ f F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    rw [mapRingHom_single, evalUnits_single, evalUnits_single, map_mul]
    have hprod : (∏ a, Units.map (f : Λ →* Λ') (s a) ^ m a) = Units.map (f : Λ →* Λ') (∏ a, s a ^ m a) := by
      simp only [map_prod, map_zpow]
    rw [hprod, Units.coe_map]
    rfl

def oneAddXUnit (Λ : Type*) [CommRing Λ] (n : ℕ) (a : Fin n) : (MvPowerSeries (Fin n) Λ)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)  :
    IsUnit (1 + MvPowerSeries.X a : MvPowerSeries (Fin n) Λ)).unit

theorem oneAddXUnit_val (Λ : Type*) [CommRing Λ] (a : Fin n) :
    ((oneAddXUnit Λ n a : (MvPowerSeries (Fin n) Λ)ˣ) : MvPowerSeries (Fin n) Λ) = 1 + MvPowerSeries.X a := rfl

def toNatFinsupp (m : Fin n → ℤ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (m a).toNat

private theorem toNatFinsupp_apply (m : Fin n → ℤ) (a : Fin n) : toNatFinsupp m a = (m a).toNat := rfl

theorem toNatFinsupp_inj_of_nonneg {m m' : Fin n → ℤ} (hm : 0 ≤ m) (hm' : 0 ≤ m') (h : toNatFinsupp m = toNatFinsupp m') : m = m' := by
  funext a
  have h1 := DFunLike.congr_fun h a
  rw [toNatFinsupp_apply, toNatFinsupp_apply] at h1
  have ha : 0 ≤ m a := hm a
  have ha' : 0 ≤ m' a := hm' a
  omega

theorem evalUnits_eq_sum {Λ : Type*} [CommRing Λ] (s : Fin n → Λˣ) (F : AddMonoidAlgebra Λ (Fin n → ℤ)) :
    evalUnits s F = ∑ m ∈ F.coeff.support, F.coeff m * ((∏ a, s a ^ m a : Λˣ) : Λ) := by
  rw [evalUnits, lift_apply, Finsupp.sum]
  simp [monomialUnits, smul_eq_mul]

def shiftByOne (Λ : Type*) [CommRing Λ] (n : ℕ) : MvPolynomial (Fin n) Λ →+* MvPowerSeries (Fin n) Λ :=
  (MvPolynomial.coeToMvPowerSeries.ringHom).comp
    (MvPolynomial.aeval fun a : Fin n => 1 + MvPolynomial.X a : MvPolynomial (Fin n) Λ →ₐ[Λ] MvPolynomial (Fin n) Λ).toRingHom

theorem shiftByOne_injective (Λ : Type*) [CommRing Λ] (n : ℕ) : Function.Injective (shiftByOne Λ n) := by
  intro p q h
  have hcomp : (MvPolynomial.aeval fun a : Fin n => MvPolynomial.X a - 1 :
      MvPolynomial (Fin n) Λ →ₐ[Λ] MvPolynomial (Fin n) Λ).comp
      (MvPolynomial.aeval fun a : Fin n => 1 + MvPolynomial.X a) = AlgHom.id Λ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have h2 : (MvPolynomial.aeval fun a : Fin n => 1 + MvPolynomial.X a :
      MvPolynomial (Fin n) Λ →ₐ[Λ] MvPolynomial (Fin n) Λ) p =
      MvPolynomial.aeval (fun a : Fin n => 1 + MvPolynomial.X a) q := by
    apply MvPolynomial.coe_injective
    exact h
  have h3 := congrArg (MvPolynomial.aeval fun a : Fin n => MvPolynomial.X a - 1 :
      MvPolynomial (Fin n) Λ →ₐ[Λ] MvPolynomial (Fin n) Λ) h2
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp] at h3
  simpa using h3

theorem shiftByOne_monomial (Λ : Type*) [CommRing Λ] (e : Fin n →₀ ℕ) (c : Λ) :
    shiftByOne Λ n (MvPolynomial.monomial e c) = MvPowerSeries.C c * ∏ a, (1 + MvPowerSeries.X a) ^ e a := by
  simp only [shiftByOne, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp), map_mul, map_prod]
  simp

theorem eq_zero_of_evalUnits_oneAddX_of_nonneg {Λ : Type*} [CommRing Λ] (F : AddMonoidAlgebra Λ (Fin n → ℤ))
    (hF : ∀ m ∈ F.coeff.support, 0 ≤ m)
    (h : evalUnits (oneAddXUnit Λ n) (mapRingHom _ (MvPowerSeries.C : Λ →+* MvPowerSeries (Fin n) Λ) F) = 0) : F = 0 := by
  classical
  have hunit : ∀ m ∈ F.coeff.support,
      ((∏ a, oneAddXUnit Λ n a ^ m a : (MvPowerSeries (Fin n) Λ)ˣ) : MvPowerSeries (Fin n) Λ)
        = ∏ a, (1 + MvPowerSeries.X a) ^ (toNatFinsupp m a) := by
    intro m hm
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    have ha : 0 ≤ m a := hF m hm a
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le ha
    rw [toNatFinsupp_apply, hj, zpow_natCast, Units.val_pow_eq_pow_val, oneAddXUnit_val, Int.toNat_natCast]
  have hh : evalUnits (oneAddXUnit Λ n) (mapRingHom _ (MvPowerSeries.C : Λ →+* MvPowerSeries (Fin n) Λ) F)
      = ∑ m ∈ F.coeff.support, MvPowerSeries.C (F.coeff m) * ∏ a, (1 + MvPowerSeries.X a) ^ (toNatFinsupp m a) := by
    conv_lhs => rw [← sum_coeff_single F]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mapRingHom_single, evalUnits_single, hunit m hm]
  have hP : shiftByOne Λ n (∑ m ∈ F.coeff.support, MvPolynomial.monomial (toNatFinsupp m) (F.coeff m)) =
      shiftByOne Λ n 0 := by
    rw [map_zero, ← h, hh, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [shiftByOne_monomial]
  have hP0 := shiftByOne_injective Λ n hP
  apply AddMonoidAlgebra.ext
  ext m0
  by_contra hne
  have hm0 : m0 ∈ F.coeff.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hne (by simp [h0])
  have hc := congrArg (MvPolynomial.coeff (toNatFinsupp m0)) hP0
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero_apply, Finset.sum_eq_single m0] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    exact hne (by simp [hc])
  · intro m hm hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    exact hne' (toNatFinsupp_inj_of_nonneg (hF m hm) (hF m0 hm0) heq)
  · intro h'
    exact absurd hm0 h'

theorem eq_zero_of_evalUnits_oneAddX {Λ : Type*} [CommRing Λ] (F : AddMonoidAlgebra Λ (Fin n → ℤ))
    (h : evalUnits (oneAddXUnit Λ n) (mapRingHom _ (MvPowerSeries.C : Λ →+* MvPowerSeries (Fin n) Λ) F) = 0) : F = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Fin n → ℤ, ∀ a, ∀ m ∈ F.coeff.support, |m a| ≤ k a :=
    ⟨fun a => ∑ m ∈ F.coeff.support, |m a|, fun a m hm =>
      Finset.single_le_sum (f := fun m' : Fin n → ℤ => |m' a|) (fun _ _ => abs_nonneg _) hm⟩
  have hG : ∀ m ∈ (single k (1 : Λ) * F).coeff.support, 0 ≤ m := by
    intro m hm
    rw [Finsupp.mem_support_iff, coeff_single_mul_apply, one_mul] at hm
    have hm' : -k + m ∈ F.coeff.support := Finsupp.mem_support_iff.2 hm
    rw [Pi.le_def]
    intro a
    have h1 := (abs_le.mp (hk a _ hm')).1
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h1 ⊢
    linarith
  have hev : evalUnits (oneAddXUnit Λ n)
      (mapRingHom _ (MvPowerSeries.C : Λ →+* MvPowerSeries (Fin n) Λ) (single k (1 : Λ) * F)) = 0 := by
    rw [map_mul, map_mul, h, mul_zero]
  have hG0 := eq_zero_of_evalUnits_oneAddX_of_nonneg _ hG hev
  have hF : F = single (-k) (1 : Λ) * (single k 1 * F) := by
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul, ← one_def, one_mul]
  rw [hF, hG0, mul_zero]

theorem isUnit_single {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] (w : G) {x : R} (hx : IsUnit x) :
    IsUnit (single w x : AddMonoidAlgebra R G) := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨⟨single w (u : R), single (-w) ((u⁻¹ : Rˣ) : R), ?_, ?_⟩, rfl⟩
  · rw [single_mul_single, add_neg_cancel, Units.mul_inv, ← one_def]
  · rw [single_mul_single, neg_add_cancel, Units.inv_mul, ← one_def]

abbrev counit {R : Type*} [CommRing R] (n : ℕ) : AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] R := evalUnits (fun _ => 1)

theorem counit_single {R : Type*} [CommRing R] (m : Fin n → ℤ) (c : R) : counit n (single m c) = c := by
  simp [counit, evalUnits_single]

theorem map_counit {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (F : AddMonoidAlgebra R (Fin n → ℤ)) :
    f (counit n F) = counit n (mapRingHom _ f F) := by
  simp [counit, map_evalUnits]

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
