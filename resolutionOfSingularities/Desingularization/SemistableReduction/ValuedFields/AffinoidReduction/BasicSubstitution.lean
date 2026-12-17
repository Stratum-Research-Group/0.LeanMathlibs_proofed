import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IterativeInverse
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

lemma hasSubst_basicSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) : HasSubst (HullDynamics.artinSchreier p a π) := by
  apply hasSubst_of_constantCoeff_zero
  intro m
  unfold HullDynamics.artinSchreier
  split_ifs
  · simp [hp.out.ne_zero]
  · simp

lemma subst_basicSubst_freeTerm (p : ℕ) [Fact p.Prime] {a : Fin j} (π : P) {f : series j P} (hF : IsFree a f) :
    subst (HullDynamics.artinSchreier p a π) f = f := by
  have hself : subst (fun m => (X m : series j P)) f = f := by
    have h := congrFun (subst_self (R := P) (σ := Fin j)) f
    simpa using h
  conv_rhs => rw [← hself]
  ext e
  rw [coeff_subst (hasSubst_basicSubst p a π),
    coeff_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X m)]
  apply finsum_congr
  intro d
  by_cases hc : coeff d f = 0
  · simp [hc]
  · have hda : d a = 0 := by
      by_contra h'
      exact hc (hF d h')
    congr 2
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro m hm
    have hma : m ≠ a := by
      rintro rfl
      exact (Finsupp.mem_support_iff.1 hm) hda
    simp [HullDynamics.artinSchreier, hma]

lemma subst_basicSubst_X (p : ℕ) [Fact p.Prime] (a : Fin j) (π : P) :
    subst (HullDynamics.artinSchreier p a π) (X a : series j P) = layerVariables p a π := by
  rw [subst_X (hasSubst_basicSubst p a π)]
  simp [HullDynamics.artinSchreier, layerVariables]

lemma coeff_freeTerm_mul_X_pow {a : Fin j} {f : series j P} (hF : IsFree a f) (n : ℕ) (I : Fin j →₀ ℕ) :
    coeff I (f * X a ^ n) = if I a = n then coeff (I.erase a) f else 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases hle : Finsupp.single a n ≤ I
  · rw [if_pos hle]
    by_cases hn : I a = n
    · rw [if_pos hn]
      have e : I - Finsupp.single a n = I.erase a := by
        ext m
        rcases eq_or_ne m a with rfl | h
        · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.erase_same, hn, Nat.sub_self]
        · rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm h), Finsupp.erase_ne h,
            Nat.sub_zero]
      rw [e]
    · rw [if_neg hn]
      apply hF
      have h1 := hle a
      simp only [Finsupp.single_eq_same] at h1
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
  · rw [if_neg hle, if_neg]
    intro hn
    apply hle
    intro m
    rcases eq_or_ne m a with rfl | h
    · simp [hn]
    · simp [Ne.symm h]

lemma substFactor_eq_mul (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) :
    layerVariables p a π = X a * ((X a : series j P) ^ (p - 1) - C (π ^ (p - 1))) := by
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  rw [layerVariables, mul_sub, ← pow_succ', ← hp1]
  ring

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion
