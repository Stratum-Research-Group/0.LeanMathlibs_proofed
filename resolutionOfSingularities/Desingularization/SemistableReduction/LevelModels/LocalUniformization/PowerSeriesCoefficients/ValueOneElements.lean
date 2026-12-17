import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_C {S : Subalgebra vk.integer K} {x : K} (hx : x ∈ S) :
    HasCoeffsIn (S : Set K) (C x : MvPowerSeries σ K) := by
  intro d
  classical
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact S.zero_mem

theorem hasCoeffsIn_zero {S : Subalgebra vk.integer K} : HasCoeffsIn (S : Set K) (0 : MvPowerSeries σ K) := fun d => by
  rw [map_zero]; exact S.zero_mem

theorem hasCoeffsIn_one {S : Subalgebra vk.integer K} : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_add {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F + G) := fun d => by
  rw [map_add]; exact S.add_mem (hF d) (hG d)

theorem hasCoeffsIn_mul {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_pow {S : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) (n : ℕ) :
    HasCoeffsIn (S : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

theorem hasCoeffsIn_prod {S : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ _ (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one h

theorem hasCoeffsIn_sum {S : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => hasCoeffsIn_add) hasCoeffsIn_zero h

theorem hasCoeffsIn_homogenization {S : Subalgebra vk.integer K} {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ)
    (F G : Fin ρ → MvPowerSeries σ K) (hq : ∀ α, q.coeff α ∈ S) (hF : ∀ i, HasCoeffsIn (S : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (S : Set K) (G i)) : HasCoeffsIn (S : Set K) (homogenization q D F G) :=
  hasCoeffsIn_sum _ _ fun α _ => hasCoeffsIn_mul (hasCoeffsIn_C (hq α))
    (hasCoeffsIn_prod _ _ fun i _ => hasCoeffsIn_mul (hasCoeffsIn_pow (hF i) _) (hasCoeffsIn_pow (hG i) _))

theorem hasCoeffsIn_mono {S T : Subalgebra vk.integer K} (h : S ≤ T) {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (S : Set K) F) : HasCoeffsIn (T : Set K) F := fun d => h (hF d)

theorem homogenization_mul_common_factor {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G Y : Fin ρ → MvPowerSeries σ K)
    (hq : ∀ α ∈ q.support, ∀ i, α i ≤ D) :
    homogenization q D (fun i => Y i * F i) (fun i => Y i * G i) = (∏ i, Y i ^ D) * homogenization q D F G := by
  unfold homogenization
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h : ∀ i, (Y i * F i) ^ α i * (Y i * G i) ^ (D - α i) = Y i ^ D * (F i ^ α i * G i ^ (D - α i)) := by
    intro i
    have hD : D = α i + (D - α i) := by have := hq α hα i; omega
    rw [show Y i ^ D = Y i ^ α i * Y i ^ (D - α i) by rw [← pow_add, ← hD]]
    ring
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib]
  ring

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => isUnitIn_mul) (isUnitIn_one R) h

theorem toFun_eq_one_of_isUnitIn_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R) {x : K} (hx : IsUnitIn R x) : w.v x = 1 := by
  have h := hw.2 x hx.1
  have : ¬ w.v x < 1 := fun h' => h.2.1 h' hx
  linarith [h.1]

theorem toFun_ne_zero_of_isUnitIn {w : SeminormPoint vk K} {x : K} (hx : IsUnitIn w.R x) : w.v x ≠ 0 := fun h => (w.supp x hx.1).1 h hx

theorem isUnitIn_of_toFun_ne_zero {w : SeminormPoint vk K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hn; exact h ((w.supp x hx).2 hn)

def IsValueOneElement (w : SeminormPoint vk K) (x : K) : Prop := x ∈ w.R ∧ w.v x = 1

theorem isValueOneElement_mul {w : SeminormPoint vk K} {x y : K} (hx : IsValueOneElement w x) (hy : IsValueOneElement w y) : IsValueOneElement w (x * y) :=
  ⟨w.R.mul_mem hx.1 hy.1, by rw [w.mul x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩

theorem isValueOneElement_one (w : SeminormPoint vk K) : IsValueOneElement w 1 := ⟨w.R.one_mem, w.one⟩

theorem isValueOneElement_pow {w : SeminormPoint vk K} {x : K} (hx : IsValueOneElement w x) (n : ℕ) : IsValueOneElement w (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isValueOneElement_one w
  | succ n ih => rw [pow_succ]; exact isValueOneElement_mul ih hx

theorem isValueOneElement_prod {w : SeminormPoint vk K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsValueOneElement w (f i)) :
    IsValueOneElement w (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => isValueOneElement_mul) (isValueOneElement_one w) h

theorem gaussNorm_C_mul {w : SeminormPoint vk K} {c : K} (hc : c ∈ w.R) {X : MvPowerSeries σ K}
    (hX : HasCoeffsIn (w.R : Set K) X) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C c * X) = w.v c * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w X := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  rw [Real.mul_iSup_of_nonneg (w.nonneg c)]
  refine iSup_congr fun d => ?_
  rw [coeff_C_mul, w.mul c hc _ (hX d)]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
