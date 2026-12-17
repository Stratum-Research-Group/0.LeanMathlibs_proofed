import Desingularization.SemistableReduction.SeriesFamilies.RankAndRestrictionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d; rw [coeff_mul]; exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_C {c : K} (hc : c ∈ z) : HasCoeffsIn (z : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact hc
  · exact z.zero_mem

theorem hasCoeffsIn_one : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  rw [← map_one (C (σ := σ) (R := K))]; exact hasCoeffsIn_C z z.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : HasCoeffsIn (z : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one z
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul z ih hF

theorem hasCoeffsIn_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ (fun G => HasCoeffsIn (z : Set K) G) (fun _ _ ha hb => hasCoeffsIn_mul z ha hb) (hasCoeffsIn_one z) hF

theorem hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∑ i ∈ s, F i) := by
  intro d; rw [map_sum]; exact Subalgebra.sum_mem _ fun i hi => hF i hi d

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K)

theorem isUnitIn_iff_isUnit (x : z) : Desingularization.LogRegularModels.IsUnitIn z (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ h0
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have hy' : (x : K) * (y : K) = 1 := by simpa using congrArg Subtype.val hy
    have h0 : (x : K) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hy'; exact zero_ne_one hy'
    refine ⟨x.2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hy']; exact y.2

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

noncomputable def liftCoeffs (F : MvPowerSeries σ K) : MvPowerSeries σ z :=
  fun d => by classical exact if h : coeff d F ∈ z then ⟨_, h⟩ else 0

theorem coeff_liftCoeffs (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (liftCoeffs z F) = ⟨coeff d F, h⟩ := by
  classical
  show (liftCoeffs z F) d = _
  unfold liftCoeffs
  rw [dif_pos h]

theorem coe_coeff_eq_coeff_map (P : MvPowerSeries σ z) (d : σ →₀ ℕ) :
    ((coeff d P : z) : K) = coeff d (map z.val.toRingHom P) := by
  rw [coeff_map]; rfl

theorem map_liftCoeffs {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : map z.val.toRingHom (liftCoeffs z F) = F := by
  ext d; rw [← coe_coeff_eq_coeff_map, coeff_liftCoeffs z F d (hF d)]

theorem map_val_injective {P Q : MvPowerSeries σ z} (h : map z.val.toRingHom P = map z.val.toRingHom Q) : P = Q := by
  ext d; rw [coe_coeff_eq_coeff_map, coe_coeff_eq_coeff_map, h]

theorem liftCoeffs_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    liftCoeffs z (F * G) = liftCoeffs z F * liftCoeffs z G := by
  apply map_val_injective; rw [map_mul, map_liftCoeffs z hF, map_liftCoeffs z hG, map_liftCoeffs z (hasCoeffsIn_mul z hF hG)]

theorem liftCoeffs_C {c : K} (hc : c ∈ z) : liftCoeffs z (C c : MvPowerSeries σ K) = C (⟨c, hc⟩ : z) := by
  apply map_val_injective; rw [map_liftCoeffs z (hasCoeffsIn_C z hc), map_C]; rfl

theorem liftCoeffs_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : liftCoeffs z (F ^ n) = liftCoeffs z F ^ n := by
  apply map_val_injective; rw [map_pow, map_liftCoeffs z hF, map_liftCoeffs z (hasCoeffsIn_pow z hF n)]

theorem liftCoeffs_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftCoeffs z (∏ i ∈ s, F i) = ∏ i ∈ s, liftCoeffs z (F i) := by
  apply map_val_injective; rw [map_prod, map_liftCoeffs z (hasCoeffsIn_prod z s F hF)]
  exact Finset.prod_congr rfl fun i hi => (map_liftCoeffs z (hF i hi)).symm

theorem liftCoeffs_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftCoeffs z (∑ i ∈ s, F i) = ∑ i ∈ s, liftCoeffs z (F i) := by
  apply map_val_injective; rw [map_sum, map_liftCoeffs z (hasCoeffsIn_sum z s F hF)]
  exact Finset.sum_congr rfl fun i hi => (map_liftCoeffs z (hF i hi)).symm

variable [IsLocalRing z]

noncomputable def reduction (F : MvPowerSeries σ K) : MvPowerSeries σ (IsLocalRing.ResidueField z) :=
  map (IsLocalRing.residue z) (liftCoeffs z F)

theorem coeff_reduction (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (reduction z F) = IsLocalRing.residue z ⟨coeff d F, h⟩ := by
  unfold reduction; rw [coeff_map, coeff_liftCoeffs z F d h]

theorem reduction_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    reduction z (F * G) = reduction z F * reduction z G := by
  unfold reduction; rw [liftCoeffs_mul z hF hG, map_mul]

theorem reduction_C {c : K} (hc : c ∈ z) : reduction z (C c : MvPowerSeries σ K) = C (IsLocalRing.residue z ⟨c, hc⟩) := by
  unfold reduction; rw [liftCoeffs_C z hc, map_C]

theorem reduction_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : reduction z (F ^ n) = reduction z F ^ n := by
  unfold reduction; rw [liftCoeffs_pow z hF, map_pow]

theorem reduction_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    reduction z (∏ i ∈ s, F i) = ∏ i ∈ s, reduction z (F i) := by
  unfold reduction; rw [liftCoeffs_prod z s F hF, map_prod]

theorem reduction_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    reduction z (∑ i ∈ s, F i) = ∑ i ∈ s, reduction z (F i) := by
  unfold reduction; rw [liftCoeffs_sum z s F hF, map_sum]

theorem isUnitIn_iff_residue_ne_zero (x : z) : Desingularization.LogRegularModels.IsUnitIn z (x : K) ↔ IsLocalRing.residue z x ≠ 0 := by
  rw [isUnitIn_iff_isUnit, ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem hasUnitCoeff_iff_reduction_ne_zero {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : HasUnitCoeff z F ↔ reduction z F ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h0
    have := congrArg (coeff d) h0
    rw [coeff_reduction z F d (hF d), map_zero] at this
    exact ((isUnitIn_iff_residue_ne_zero z ⟨_, hF d⟩).mp hd) this
  · intro h
    by_contra hn
    apply h
    ext d
    rw [coeff_reduction z F d (hF d), map_zero]
    by_contra h'
    exact hn ⟨d, (isUnitIn_iff_residue_ne_zero z ⟨_, hF d⟩).mpr h'⟩

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
