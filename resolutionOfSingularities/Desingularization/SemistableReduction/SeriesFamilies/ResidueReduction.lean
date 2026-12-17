import Desingularization.SemistableReduction.SeriesFamilies.RankAndRestrictionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ResidueReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

lemma isUnitIn_iff_isUnit (x : z) : Desingularization.LogRegularModels.IsUnitIn z (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, ?_⟩
    apply Subtype.ext
    simp [h0]
  · rintro ⟨u, rfl⟩
    have h1 : ((u : z) : K) * ((u⁻¹ : zˣ) : z) = 1 := by
      have := congrArg (fun y : z => (y : K)) u.mul_inv
      simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using this
    refine ⟨(u : z).2, ?_, ?_⟩
    · intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
    · rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : zˣ) : z).2

noncomputable abbrev valRingHom : z →+* K := (Subalgebra.val z).toRingHom

noncomputable def liftCoeffs (F : MvPowerSeries σ K) : MvPowerSeries σ z :=
  fun d => by classical exact if h : coeff d F ∈ z then ⟨_, h⟩ else 0

variable {z}

lemma coeff_liftCoeffs {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (d : σ →₀ ℕ) :
    ((coeff d (liftCoeffs z F) : z) : K) = coeff d F := by
  classical
  show ((if h : coeff d F ∈ z then (⟨_, h⟩ : z) else 0 : z) : K) = _
  split_ifs with h
  · rfl
  · exact absurd (hF d) h

lemma map_valRingHom_inj {F G : MvPowerSeries σ z} (h : map (valRingHom z) F = map (valRingHom z) G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  simp only [coeff_map] at this
  exact this

lemma map_liftCoeffs {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : map (valRingHom z) (liftCoeffs z F) = F := by
  ext d
  rw [coeff_map]
  exact coeff_liftCoeffs hF d

lemma hasCoeffsIn_map_valRingHom (F : MvPowerSeries σ z) : HasCoeffsIn (z : Set K) (map (valRingHom z) F) := by
  intro d; rw [coeff_map]; exact (coeff d F).2

lemma liftCoeffs_map (F : MvPowerSeries σ z) : liftCoeffs z (map (valRingHom z) F) = F :=
  map_valRingHom_inj (map_liftCoeffs (hasCoeffsIn_map_valRingHom F))

lemma hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  rw [← map_liftCoeffs hF, ← map_liftCoeffs hG, ← map_mul]; exact hasCoeffsIn_map_valRingHom _

variable (z)
variable [IsLocalRing z]

noncomputable def reduction (F : MvPowerSeries σ K) : MvPowerSeries σ (IsLocalRing.ResidueField z) :=
  map (IsLocalRing.residue z) (liftCoeffs z F)

variable {z}

lemma reduction_map (F : MvPowerSeries σ z) : reduction z (map (valRingHom z) F) = map (IsLocalRing.residue z) F := by
  rw [reduction, liftCoeffs_map]

lemma reduction_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    reduction z (F * G) = reduction z F * reduction z G := by
  rw [← map_liftCoeffs hF, ← map_liftCoeffs hG, ← map_mul, reduction_map, reduction_map, reduction_map, map_mul]

lemma reduction_add {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    reduction z (F + G) = reduction z F + reduction z G := by
  rw [← map_liftCoeffs hF, ← map_liftCoeffs hG, ← map_add, reduction_map, reduction_map, reduction_map, map_add]

lemma reduction_C (x : z) : reduction z (C (x : K) : MvPowerSeries σ K) = C (IsLocalRing.residue z x) := by
  have : (C (x : K) : MvPowerSeries σ K) = map (valRingHom z) (C x) := by rw [map_C]; rfl
  rw [this, reduction_map, map_C]

lemma reduction_one : reduction z (1 : MvPowerSeries σ K) = 1 := by
  have : (1 : MvPowerSeries σ K) = map (valRingHom z) 1 := by rw [map_one]
  rw [this, reduction_map, map_one]

lemma reduction_zero : reduction z (0 : MvPowerSeries σ K) = 0 := by
  have : (0 : MvPowerSeries σ K) = map (valRingHom z) 0 := by rw [map_zero]
  rw [this, reduction_map, map_zero]

lemma reduction_ne_zero_iff {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : reduction z F ≠ 0 ↔ HasUnitCoeff z F := by
  rw [← map_liftCoeffs hF, reduction_map]
  constructor
  · intro h
    by_contra hu
    apply h
    ext d
    rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← isUnitIn_iff_isUnit]
    intro hd; exact hu ⟨d, by rw [coeff_map]; exact hd⟩
  · rintro ⟨d, hd⟩ h
    have := congrArg (coeff d) h
    rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← isUnitIn_iff_isUnit] at this
    rw [coeff_map] at hd
    exact this hd

noncomputable def reductionRingHom (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : PreservesCoeffs τ (z : Set K)) :
    z →+* MvPowerSeries σ (IsLocalRing.ResidueField z) where
  toFun f := reduction z (τ f)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact reduction_one
  map_mul' f g := by
    simp only [MulMemClass.coe_mul, map_mul]; exact reduction_mul (hτ _ f.2) (hτ _ g.2)
  map_zero' := by simp only [ZeroMemClass.coe_zero, map_zero]; exact reduction_zero
  map_add' f g := by
    simp only [AddMemClass.coe_add, map_add]; exact reduction_add (hτ _ f.2) (hτ _ g.2)

lemma reductionRingHom_apply (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : PreservesCoeffs τ (z : Set K)) (f : z) :
    reductionRingHom τ hτ f = reduction z (τ f) := rfl

end
end Desingularization.SemistableReduction.BallFamilies.ResidueReduction
