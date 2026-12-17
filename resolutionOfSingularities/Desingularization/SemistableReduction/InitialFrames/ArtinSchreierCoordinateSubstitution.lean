import Desingularization.SemistableReduction.InitialFrames.TranslationInvariantSeries
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

lemma hasSubst_artinSchreierSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) : HasSubst (UniversalPolydiscs.artinSchreierSubst p a π) := by
  apply hasSubst_of_constantCoeff_zero
  intro m
  unfold UniversalPolydiscs.artinSchreierSubst
  split_ifs
  · simp [hp.out.ne_zero]
  · simp

lemma subst_artinSchreierSubst_of_independentOfVar (p : ℕ) [Fact p.Prime] {a : Fin j} (π : P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : IndependentOfVar a f) :
    subst (UniversalPolydiscs.artinSchreierSubst p a π) f = f := by
  have e0 : subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) f = f := by
    have h := congrFun (subst_self (R := P) (σ := Fin j)) f
    simpa using h
  conv_rhs => rw [← e0]
  ext e
  rw [coeff_subst (hasSubst_artinSchreierSubst p a π),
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
    simp [UniversalPolydiscs.artinSchreierSubst, hma]

lemma subst_artinSchreierSubst_X (p : ℕ) [Fact p.Prime] (a : Fin j) (π : P) :
    subst (UniversalPolydiscs.artinSchreierSubst p a π) (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = artinSchreierCoord p a π := by
  rw [subst_X (hasSubst_artinSchreierSubst p a π)]
  simp [UniversalPolydiscs.artinSchreierSubst, artinSchreierCoord]

lemma coeff_mul_X_pow_of_independentOfVar {a : Fin j} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : IndependentOfVar a f) (n : ℕ) (I : Fin j →₀ ℕ) :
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

lemma artinSchreierCoord_eq_X_mul (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) :
    artinSchreierCoord p a π = X a * ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1) - C (π ^ (p - 1))) := by
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  rw [artinSchreierCoord, mul_sub, ← pow_succ', ← hp1]
  ring

end Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance
