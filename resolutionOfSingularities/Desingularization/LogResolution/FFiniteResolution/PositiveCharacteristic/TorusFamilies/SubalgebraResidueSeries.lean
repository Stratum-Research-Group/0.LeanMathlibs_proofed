import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_C {c : K} (hc : c ∈ z) : HasCoeffsIn (z : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact z.zero_mem

theorem hasCoeffsIn_one : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  rw [← map_one (C (σ := σ) (R := K))]
  exact hasCoeffsIn_C z z.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : HasCoeffsIn (z : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one z
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul z ih hF

theorem hasCoeffsIn_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ (fun G => HasCoeffsIn (z : Set K) G) (fun _ _ ha hb => hasCoeffsIn_mul z ha hb) (hasCoeffsIn_one z) hF

theorem hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => hF i hi d

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K)

theorem isUnitIn_iff_isUnit (x : z) : IsUnitIn z (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ h0
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have hy' : (x : K) * (y : K) = 1 := by simpa using congrArg Subtype.val hy
    have h0 : (x : K) ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at hy'
      exact zero_ne_one hy'
    refine ⟨x.2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hy']
    exact y.2

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

noncomputable def liftCoeffsOrZero (F : MvPowerSeries σ K) : MvPowerSeries σ z :=
  fun d => by classical exact if h : coeff d F ∈ z then ⟨_, h⟩ else 0

theorem coeff_liftCoeffsOrZero (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (liftCoeffsOrZero z F) = ⟨coeff d F, h⟩ := by
  classical
  show (liftCoeffsOrZero z F) d = _
  unfold liftCoeffsOrZero
  rw [dif_pos h]

theorem coe_coeff_eq_coeff_map_val (P : MvPowerSeries σ z) (d : σ →₀ ℕ) :
    ((coeff d P : z) : K) = coeff d (map z.val.toRingHom P) := by
  rw [coeff_map]
  rfl

theorem map_liftCoeffsOrZero {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : map z.val.toRingHom (liftCoeffsOrZero z F) = F := by
  ext d
  rw [← coe_coeff_eq_coeff_map_val, coeff_liftCoeffsOrZero z F d (hF d)]

theorem map_subtype_injective {P Q : MvPowerSeries σ z} (h : map z.val.toRingHom P = map z.val.toRingHom Q) : P = Q := by
  ext d
  rw [coe_coeff_eq_coeff_map_val, coe_coeff_eq_coeff_map_val, h]

theorem liftCoeffsOrZero_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    liftCoeffsOrZero z (F * G) = liftCoeffsOrZero z F * liftCoeffsOrZero z G := by
  apply map_subtype_injective
  rw [map_mul, map_liftCoeffsOrZero z hF, map_liftCoeffsOrZero z hG, map_liftCoeffsOrZero z (hasCoeffsIn_mul z hF hG)]

theorem liftCoeffsOrZero_C {c : K} (hc : c ∈ z) : liftCoeffsOrZero z (C c : MvPowerSeries σ K) = C (⟨c, hc⟩ : z) := by
  apply map_subtype_injective
  rw [map_liftCoeffsOrZero z (hasCoeffsIn_C z hc), map_C]
  rfl

theorem liftCoeffsOrZero_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : liftCoeffsOrZero z (F ^ n) = liftCoeffsOrZero z F ^ n := by
  apply map_subtype_injective
  rw [map_pow, map_liftCoeffsOrZero z hF, map_liftCoeffsOrZero z (hasCoeffsIn_pow z hF n)]

theorem liftCoeffsOrZero_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftCoeffsOrZero z (∏ i ∈ s, F i) = ∏ i ∈ s, liftCoeffsOrZero z (F i) := by
  apply map_subtype_injective
  rw [map_prod, map_liftCoeffsOrZero z (hasCoeffsIn_prod z s F hF)]
  exact Finset.prod_congr rfl fun i hi => (map_liftCoeffsOrZero z (hF i hi)).symm

theorem liftCoeffsOrZero_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftCoeffsOrZero z (∑ i ∈ s, F i) = ∑ i ∈ s, liftCoeffsOrZero z (F i) := by
  apply map_subtype_injective
  rw [map_sum, map_liftCoeffsOrZero z (hasCoeffsIn_sum z s F hF)]
  exact Finset.sum_congr rfl fun i hi => (map_liftCoeffsOrZero z (hF i hi)).symm

variable [IsLocalRing z]

noncomputable def residueSeries (F : MvPowerSeries σ K) : MvPowerSeries σ (IsLocalRing.ResidueField z) :=
  map (IsLocalRing.residue z) (liftCoeffsOrZero z F)

theorem coeff_residueSeries (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (residueSeries z F) = IsLocalRing.residue z ⟨coeff d F, h⟩ := by
  unfold residueSeries
  rw [coeff_map, coeff_liftCoeffsOrZero z F d h]

theorem residueSeries_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    residueSeries z (F * G) = residueSeries z F * residueSeries z G := by
  unfold residueSeries
  rw [liftCoeffsOrZero_mul z hF hG, map_mul]

theorem residueSeries_C {c : K} (hc : c ∈ z) : residueSeries z (C c : MvPowerSeries σ K) = C (IsLocalRing.residue z ⟨c, hc⟩) := by
  unfold residueSeries
  rw [liftCoeffsOrZero_C z hc, map_C]

theorem residueSeries_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : residueSeries z (F ^ n) = residueSeries z F ^ n := by
  unfold residueSeries
  rw [liftCoeffsOrZero_pow z hF, map_pow]

theorem residueSeries_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    residueSeries z (∏ i ∈ s, F i) = ∏ i ∈ s, residueSeries z (F i) := by
  unfold residueSeries
  rw [liftCoeffsOrZero_prod z s F hF, map_prod]

theorem residueSeries_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    residueSeries z (∑ i ∈ s, F i) = ∑ i ∈ s, residueSeries z (F i) := by
  unfold residueSeries
  rw [liftCoeffsOrZero_sum z s F hF, map_sum]

theorem isUnitIn_iff_residue_ne_zero (x : z) : IsUnitIn z (x : K) ↔ IsLocalRing.residue z x ≠ 0 := by
  rw [isUnitIn_iff_isUnit, ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]

theorem hasUnitCoeff_iff_residueSeries_ne_zero {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : HasUnitCoeff z F ↔ residueSeries z F ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h0
    have := congrArg (coeff d) h0
    rw [coeff_residueSeries z F d (hF d), map_zero] at this
    exact ((isUnitIn_iff_residue_ne_zero z ⟨_, hF d⟩).mp hd) this
  · intro h
    by_contra hn
    apply h
    ext d
    rw [coeff_residueSeries z F d (hF d), map_zero]
    by_contra h'
    exact hn ⟨d, (isUnitIn_iff_residue_ne_zero z ⟨_, hF d⟩).mpr h'⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
