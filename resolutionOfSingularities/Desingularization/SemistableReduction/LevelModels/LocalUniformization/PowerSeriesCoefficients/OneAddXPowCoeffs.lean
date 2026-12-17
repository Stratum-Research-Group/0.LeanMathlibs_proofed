import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TrdegOfAlgebraicIndependentAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {L : Type u} [CommRing L] {σ : Type} [DecidableEq σ]

theorem coeff_single_one_mul (P Q : MvPowerSeries σ L) (t : σ) :
    coeff (Finsupp.single t 1) (P * Q) =
      constantCoeff P * coeff (Finsupp.single t 1) Q + coeff (Finsupp.single t 1) P * constantCoeff Q := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Nat.antidiagonal_succ]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem constantCoeff_and_coeff_single_one_add_X_pow (s t : σ) (n : ℕ) :
    constantCoeff ((1 + X s : MvPowerSeries σ L) ^ n) = 1 ∧
    coeff (Finsupp.single t 1) ((1 + X s : MvPowerSeries σ L) ^ n) = if s = t then (n : L) else 0 := by
  induction n with
  | zero => simp [MvPowerSeries.coeff_one]
  | succ n ih =>
    refine ⟨by simp [pow_succ], ?_⟩
    rw [pow_succ, coeff_single_one_mul, ih.1, ih.2]
    have hc : constantCoeff (1 + X s : MvPowerSeries σ L) = 1 := by simp
    have hl : coeff (Finsupp.single t 1) (1 + X s : MvPowerSeries σ L) = if s = t then 1 else 0 := by
      rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one]
      by_cases h : s = t
      · subst h; simp
      · have h1 : Finsupp.single t 1 ≠ Finsupp.single s 1 := by
          intro e; exact h (Finsupp.single_left_injective one_ne_zero e).symm
        simp [h, h1]
    rw [hc, hl]
    split_ifs <;> push_cast <;> ring

theorem constantCoeff_and_coeff_single_prod_one_add_X_pow (s : Finset σ) (m : σ → ℕ) (t : σ) :
    constantCoeff (∏ i ∈ s, (1 + X i : MvPowerSeries σ L) ^ m i) = 1 ∧
    coeff (Finsupp.single t 1) (∏ i ∈ s, (1 + X i : MvPowerSeries σ L) ^ m i) =
      if t ∈ s then (m t : L) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine ⟨by rw [map_mul, ih.1, (constantCoeff_and_coeff_single_one_add_X_pow a a (m a)).1, one_mul], ?_⟩
    rw [coeff_single_one_mul, ih.1, ih.2, (constantCoeff_and_coeff_single_one_add_X_pow a t (m a)).1, (constantCoeff_and_coeff_single_one_add_X_pow a t (m a)).2]
    by_cases h : a = t
    · subst h; simp [ha]
    · have : (t ∈ insert a s) ↔ t ∈ s := by simp [Ne.symm h]
      simp [h, this]

end

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_single_expansion_of_mem_component {j : ℕ} {G : TorusGrading vk K j} {p : LocalPresentation vk K} (hp : IsTorusPresentation G p) (h : p.N = j)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) (t : Fin p.N) :
    coeff (Finsupp.single t 1) (p.τ f) = f * (l (Fin.cast h t) : K) := by
  obtain ⟨-, -, h', hτ⟩ := hp
  have e := congrArg (coeff (Finsupp.single t 1)) (hτ l f hf)
  rw [coeff_single_one_mul, coeff_single_one_mul, (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).1, (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).1,
    (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).2, (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).2, p.id0] at e
  simp only [Finset.mem_univ, if_true, MvPowerSeries.constantCoeff_C, MvPowerSeries.coeff_C] at e
  have e2 : (((l (Fin.cast h' t)).toNat : ℕ) : K) - (((-l (Fin.cast h' t)).toNat : ℕ) : K) =
      (l (Fin.cast h' t) : K) := by
    have h0 := Int.toNat_sub_toNat_neg (l (Fin.cast h' t))
    have h1 : ((((l (Fin.cast h' t)).toNat : ℤ) - ((-l (Fin.cast h' t)).toNat : ℤ) : ℤ) : K) =
        (l (Fin.cast h' t) : K) := by rw [h0]
    push_cast at h1; exact h1
  have hs : Finsupp.single t 1 ≠ 0 := by simp
  simp only [hs, if_false, add_zero, mul_one] at e
  have hc : Fin.cast h t = Fin.cast h' t := rfl
  rw [hc, ← e2]
  linear_combination e

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
