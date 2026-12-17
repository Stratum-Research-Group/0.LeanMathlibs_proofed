import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (z : Subalgebra vk.integer K) {σ : Type}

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
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (z : Subalgebra vk.integer K) {σ : Type}

noncomputable def liftToSubalgebra (F : MvPowerSeries σ K) : MvPowerSeries σ z :=
  fun d => by classical exact if h : coeff d F ∈ z then ⟨_, h⟩ else 0

theorem coeff_liftToSubalgebra (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (liftToSubalgebra z F) = ⟨coeff d F, h⟩ := by
  classical
  show (liftToSubalgebra z F) d = _
  unfold liftToSubalgebra
  rw [dif_pos h]

theorem coe_coeff_eq_coeff_map (P : MvPowerSeries σ z) (d : σ →₀ ℕ) :
    ((coeff d P : z) : K) = coeff d (map z.val.toRingHom P) := by
  rw [coeff_map]
  rfl

theorem map_liftToSubalgebra {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : map z.val.toRingHom (liftToSubalgebra z F) = F := by
  ext d
  rw [← coe_coeff_eq_coeff_map, coeff_liftToSubalgebra z F d (hF d)]

theorem eq_of_map_val_eq {P Q : MvPowerSeries σ z} (h : map z.val.toRingHom P = map z.val.toRingHom Q) : P = Q := by
  ext d
  rw [coe_coeff_eq_coeff_map, coe_coeff_eq_coeff_map, h]

theorem liftToSubalgebra_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    liftToSubalgebra z (F * G) = liftToSubalgebra z F * liftToSubalgebra z G := by
  apply eq_of_map_val_eq
  rw [map_mul, map_liftToSubalgebra z hF, map_liftToSubalgebra z hG, map_liftToSubalgebra z (hasCoeffsIn_mul z hF hG)]

theorem liftToSubalgebra_C {c : K} (hc : c ∈ z) : liftToSubalgebra z (C c : MvPowerSeries σ K) = C (⟨c, hc⟩ : z) := by
  apply eq_of_map_val_eq
  rw [map_liftToSubalgebra z (hasCoeffsIn_C z hc), map_C]
  rfl

theorem liftToSubalgebra_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : liftToSubalgebra z (F ^ n) = liftToSubalgebra z F ^ n := by
  apply eq_of_map_val_eq
  rw [map_pow, map_liftToSubalgebra z hF, map_liftToSubalgebra z (hasCoeffsIn_pow z hF n)]

theorem liftToSubalgebra_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftToSubalgebra z (∏ i ∈ s, F i) = ∏ i ∈ s, liftToSubalgebra z (F i) := by
  apply eq_of_map_val_eq
  rw [map_prod, map_liftToSubalgebra z (hasCoeffsIn_prod z s F hF)]
  exact Finset.prod_congr rfl fun i hi => (map_liftToSubalgebra z (hF i hi)).symm

theorem liftToSubalgebra_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftToSubalgebra z (∑ i ∈ s, F i) = ∑ i ∈ s, liftToSubalgebra z (F i) := by
  apply eq_of_map_val_eq
  rw [RingHom.map_finsetSum, map_liftToSubalgebra z (hasCoeffsIn_sum z s F hF)]
  exact Finset.sum_congr rfl fun i hi => (map_liftToSubalgebra z (hF i hi)).symm

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
