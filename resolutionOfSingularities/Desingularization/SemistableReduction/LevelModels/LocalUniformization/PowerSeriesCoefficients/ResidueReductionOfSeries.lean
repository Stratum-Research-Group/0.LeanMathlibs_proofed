import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (z : Subalgebra vk.integer K) {σ : Type}

lemma isUnitIn_iff_isUnit (x : z) : IsUnitIn z (x : K) ↔ IsUnit x := by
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

noncomputable abbrev subalgebraVal : z →+* K := (Subalgebra.val z).toRingHom

noncomputable def liftToSubalgebra (F : MvPowerSeries σ K) : MvPowerSeries σ z :=
  fun d => by classical exact if h : coeff d F ∈ z then ⟨_, h⟩ else 0

variable {z}

lemma coeff_liftToSubalgebra {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (d : σ →₀ ℕ) :
    ((coeff d (liftToSubalgebra z F) : z) : K) = coeff d F := by
  classical
  show ((if h : coeff d F ∈ z then (⟨_, h⟩ : z) else 0 : z) : K) = _
  split_ifs with h
  · rfl
  · exact absurd (hF d) h

lemma eq_of_map_subalgebraVal_eq {F G : MvPowerSeries σ z} (h : map (subalgebraVal z) F = map (subalgebraVal z) G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  simp only [coeff_map] at this
  exact this

lemma map_liftToSubalgebra {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : map (subalgebraVal z) (liftToSubalgebra z F) = F := by
  ext d
  rw [coeff_map]
  exact coeff_liftToSubalgebra hF d

lemma hasCoeffsIn_map_subalgebraVal (F : MvPowerSeries σ z) : HasCoeffsIn (z : Set K) (map (subalgebraVal z) F) := by
  intro d; rw [coeff_map]; exact (coeff d F).2

lemma liftToSubalgebra_map (F : MvPowerSeries σ z) : liftToSubalgebra z (map (subalgebraVal z) F) = F :=
  eq_of_map_subalgebraVal_eq (map_liftToSubalgebra (hasCoeffsIn_map_subalgebraVal F))

lemma hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  rw [← map_liftToSubalgebra hF, ← map_liftToSubalgebra hG, ← map_mul]; exact hasCoeffsIn_map_subalgebraVal _

variable (z)
variable [IsLocalRing z]

noncomputable def reduceModMaximal (F : MvPowerSeries σ K) : MvPowerSeries σ (IsLocalRing.ResidueField z) :=
  map (IsLocalRing.residue z) (liftToSubalgebra z F)

variable {z}

lemma reduceModMaximal_map (F : MvPowerSeries σ z) : reduceModMaximal z (map (subalgebraVal z) F) = map (IsLocalRing.residue z) F := by
  rw [reduceModMaximal, liftToSubalgebra_map]

lemma reduceModMaximal_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    reduceModMaximal z (F * G) = reduceModMaximal z F * reduceModMaximal z G := by
  rw [← map_liftToSubalgebra hF, ← map_liftToSubalgebra hG, ← map_mul, reduceModMaximal_map, reduceModMaximal_map, reduceModMaximal_map, map_mul]

lemma reduceModMaximal_add {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    reduceModMaximal z (F + G) = reduceModMaximal z F + reduceModMaximal z G := by
  rw [← map_liftToSubalgebra hF, ← map_liftToSubalgebra hG, ← RingHom.map_add, reduceModMaximal_map, reduceModMaximal_map, reduceModMaximal_map, RingHom.map_add]

lemma reduceModMaximal_C (x : z) : reduceModMaximal z (C (x : K) : MvPowerSeries σ K) = C (IsLocalRing.residue z x) := by
  have : (C (x : K) : MvPowerSeries σ K) = map (subalgebraVal z) (C x) := by rw [map_C]; rfl
  rw [this, reduceModMaximal_map, map_C]

lemma reduceModMaximal_one : reduceModMaximal z (1 : MvPowerSeries σ K) = 1 := by
  have : (1 : MvPowerSeries σ K) = map (subalgebraVal z) 1 := by rw [map_one]
  rw [this, reduceModMaximal_map, map_one]

lemma reduceModMaximal_zero : reduceModMaximal z (0 : MvPowerSeries σ K) = 0 := by
  have : (0 : MvPowerSeries σ K) = map (subalgebraVal z) 0 := by rw [map_zero]
  rw [this, reduceModMaximal_map, map_zero]

lemma reduceModMaximal_ne_zero_iff {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : reduceModMaximal z F ≠ 0 ↔ HasUnitCoeff z F := by
  rw [← map_liftToSubalgebra hF, reduceModMaximal_map]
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

noncomputable def reducedSeriesRingHom (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : MapsCoeffsInto τ (z : Set K)) :
    z →+* MvPowerSeries σ (IsLocalRing.ResidueField z) where
  toFun f := reduceModMaximal z (τ f)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact reduceModMaximal_one
  map_mul' f g := by
    simp only [MulMemClass.coe_mul, map_mul]; exact reduceModMaximal_mul (hτ _ f.2) (hτ _ g.2)
  map_zero' := by simp only [ZeroMemClass.coe_zero, map_zero]; exact reduceModMaximal_zero
  map_add' f g := by
    simp only [AddMemClass.coe_add, map_add]; exact reduceModMaximal_add (hτ _ f.2) (hτ _ g.2)

lemma reducedSeriesRingHom_apply (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : MapsCoeffsInto τ (z : Set K)) (f : z) :
    reducedSeriesRingHom τ hτ f = reduceModMaximal z (τ f) := rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
