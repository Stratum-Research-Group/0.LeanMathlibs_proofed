import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExpandCoeffsAlgHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ τ' : Type}

section
variable {η : SeminormPoint vk K} (hR : η.R = ⊤)

include hR in
theorem mem_support (x : K) : x ∈ η.R := by rw [hR]; trivial

include hR in
theorem toFun_mul (x y : K) : η.v (x * y) = η.v x * η.v y := η.mul x (mem_support hR x) y (mem_support hR y)

include hR in
theorem toFun_add_le {x y : K} {t : ℝ} (hx : η.v x ≤ t) (hy : η.v y ≤ t) : η.v (x + y) ≤ t :=
  (η.add x (mem_support hR x) y (mem_support hR y)).trans (max_le hx hy)

include hR in
theorem toFun_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, η.v (f i) ≤ t) :
    η.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, IsometricAutomorphisms.toFun_zero]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact toFun_add_le hR (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def CoeffNormLeOne (η : SeminormPoint vk K) (G : MvPowerSeries τ' K) : Prop := ∀ e, η.v (coeff e G) ≤ 1

include hR in
theorem coeffNormLeOne_mul {G H : MvPowerSeries τ' K} (hG : CoeffNormLeOne η G) (hH : CoeffNormLeOne η H) : CoeffNormLeOne η (G * H) := by
  intro e
  classical
  rw [coeff_mul]
  refine toFun_sum_le hR _ _ zero_le_one fun p _ => ?_
  rw [toFun_mul hR]
  exact mul_le_one₀ (hG _) (η.nonneg _) (hH _)

theorem coeffNormLeOne_one : CoeffNormLeOne η (1 : MvPowerSeries τ' K) := by
  classical
  intro e
  rw [coeff_one]
  split_ifs
  · rw [η.one]
  · rw [IsometricAutomorphisms.toFun_zero]; exact zero_le_one

theorem coeffNormLeOne_zero : CoeffNormLeOne η (0 : MvPowerSeries τ' K) := by
  intro e
  rw [map_zero, IsometricAutomorphisms.toFun_zero]
  exact zero_le_one

theorem coeffNormLeOne_X (i : τ') : CoeffNormLeOne η (X i : MvPowerSeries τ' K) := by
  classical
  intro e
  rw [coeff_X]
  split_ifs
  · rw [η.one]
  · rw [IsometricAutomorphisms.toFun_zero]; exact zero_le_one

theorem coeffNormLeOne_C {x : K} (hx : η.v x ≤ 1) : CoeffNormLeOne η (C x : MvPowerSeries τ' K) := by
  classical
  intro e
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [IsometricAutomorphisms.toFun_zero]; exact zero_le_one

include hR in
theorem coeffNormLeOne_add {G H : MvPowerSeries τ' K} (hG : CoeffNormLeOne η G) (hH : CoeffNormLeOne η H) : CoeffNormLeOne η (G + H) := by
  intro e
  rw [map_add]
  exact toFun_add_le hR (hG e) (hH e)

include hR in
theorem coeffNormLeOne_pow {G : MvPowerSeries τ' K} (hG : CoeffNormLeOne η G) (n : ℕ) : CoeffNormLeOne η (G ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffNormLeOne_mul hR ih hG

include hR in
theorem coeffNormLeOne_prod {a : σ → MvPowerSeries τ' K} (ha : ∀ s, CoeffNormLeOne η (a s)) (d : σ →₀ ℕ) :
    CoeffNormLeOne η (d.prod fun s e => (a s) ^ e) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (CoeffNormLeOne η) (fun G H hG hH => coeffNormLeOne_mul hR hG hH) coeffNormLeOne_one
    (fun s _ => coeffNormLeOne_pow hR (ha s) _)

include hR in
theorem coeff_subst_le_of_coeffNormLeOne {a : σ → MvPowerSeries τ' K} (ha : HasSubst a) (hU : ∀ s, CoeffNormLeOne η (a s))
    {F : MvPowerSeries σ K} {t : ℝ} (ht : 0 ≤ t) (hF : ∀ d, η.v (coeff d F) ≤ t) (e : τ' →₀ ℕ) :
    η.v (coeff e (subst a F)) ≤ t := by
  rw [coeff_subst ha F e]
  have hfin : (Function.support _).Finite := coeff_subst_finite ha F e
  rw [finsum_eq_sum _ hfin]
  refine toFun_sum_le hR _ _ ht fun d _ => ?_
  rw [smul_eq_mul, toFun_mul hR]
  calc η.v (coeff d F) * η.v (coeff e (d.prod fun s e => (a s) ^ e)) ≤ t * 1 :=
        mul_le_mul (hF d) (coeffNormLeOne_prod hR hU d e) (η.nonneg _) ht
    _ = t := mul_one t
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
