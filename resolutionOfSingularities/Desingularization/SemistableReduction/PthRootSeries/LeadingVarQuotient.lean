import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {σ : Type*} {R : Type*} [CommRing R]

def TotalOrderAtLeast (d : ℕ) (F : MvPowerSeries σ (MvPowerSeries σ R)) : Prop :=
  ∀ I K : σ →₀ ℕ, I.degree + K.degree < d → coeff I (coeff K F) = 0

lemma totalOrderAtLeast_zero (F : MvPowerSeries σ (MvPowerSeries σ R)) : TotalOrderAtLeast 0 F :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

lemma totalOrderAtLeast_sum {ι : Type*} (s : Finset ι) {d : ℕ} (F : ι → MvPowerSeries σ (MvPowerSeries σ R))
    (hF : ∀ i ∈ s, TotalOrderAtLeast d (F i)) : TotalOrderAtLeast d (∑ i ∈ s, F i) := by
  classical
  intro I K h
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => hF i hi I K h

lemma totalOrderAtLeast_mul {a b : ℕ} {F G : MvPowerSeries σ (MvPowerSeries σ R)} (hF : TotalOrderAtLeast a F)
    (hG : TotalOrderAtLeast b G) : TotalOrderAtLeast (a + b) (F * G) := by
  classical
  intro I K h
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
  have hK : K.degree = p.1.degree + p.2.degree := by rw [← hp, map_add]
  have hI : I.degree = q.1.degree + q.2.degree := by rw [← hq, map_add]
  rcases lt_or_ge (q.1.degree + p.1.degree) a with h1 | h1
  · rw [hF _ _ h1, zero_mul]
  · have h2 : q.2.degree + p.2.degree < b := by omega
    rw [hG _ _ h2, mul_zero]

end

section
variable {j : ℕ} {R : Type*} [CommRing R]

noncomputable def leadingVarQuotient (f : MvPowerSeries (Fin j) R) (m : Fin j) : MvPowerSeries (Fin j) R :=
  fun I => if ∀ l < m, I l = 0 then coeff (I + Finsupp.single m 1) f else 0

lemma coeff_leadingVarQuotient (f : MvPowerSeries (Fin j) R) (m : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (leadingVarQuotient f m) = if ∀ l < m, I l = 0 then coeff (I + Finsupp.single m 1) f else 0 := rfl

lemma eq_sum_X_mul_leadingVarQuotient (f : MvPowerSeries (Fin j) R) (hf : constantCoeff f = 0) :
    f = ∑ m, X m * leadingVarQuotient f m := by
  classical
  ext J
  rw [map_sum]
  simp only [X_def, coeff_monomial_mul, one_mul, coeff_leadingVarQuotient]
  by_cases hJ : J = 0
  · subst hJ
    rw [coeff_zero_eq_constantCoeff_apply, hf]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [if_neg]
    rw [Finsupp.single_le_iff]
    simp
  · have hne : J.support.Nonempty := Finsupp.support_nonempty_iff.mpr hJ
    set m0 := J.support.min' hne with hm0
    have hm0s : m0 ∈ J.support := Finset.min'_mem _ _
    have hm0J : J m0 ≠ 0 := Finsupp.mem_support_iff.mp hm0s
    rw [Finset.sum_eq_single m0]
    · have hle : Finsupp.single m0 1 ≤ J := by
        rw [Finsupp.single_le_iff]; omega
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro l hl
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt hl), Nat.sub_zero]
      by_contra hc
      have := Finset.min'_le J.support l (Finsupp.mem_support_iff.mpr hc)
      rw [← hm0] at this
      exact absurd hl (not_lt.mpr this)
    · intro m _ hm
      by_cases hle : Finsupp.single m 1 ≤ J
      · rw [if_pos hle, if_neg]
        intro hall
        have hmJ : m ∈ J.support := by
          rw [Finsupp.mem_support_iff]; rw [Finsupp.single_le_iff] at hle; omega
        have h1 : m0 ≤ m := Finset.min'_le _ _ hmJ
        have h2 : m0 < m := lt_of_le_of_ne h1 (Ne.symm hm)
        have := hall m0 h2
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt h2), Nat.sub_zero] at this
        exact hm0J this
      · rw [if_neg hle]
    · intro h; exact absurd (Finset.mem_univ m0) h

lemma coeff_leadingVarQuotient_eq_zero_of_degree_lt {f : MvPowerSeries (Fin j) R} {d : ℕ}
    (hf : ∀ I : Fin j →₀ ℕ, I.degree < d + 1 → coeff I f = 0) (m : Fin j) (I : Fin j →₀ ℕ)
    (hI : I.degree < d) : coeff I (leadingVarQuotient f m) = 0 := by
  rw [coeff_leadingVarQuotient]
  split_ifs
  · apply hf
    rw [map_add, Finsupp.degree_single]; omega
  · rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma totalOrderAtLeast_one_taylor_X (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (m : Fin j) : TotalOrderAtLeast 1 (T (X m)) := by
  intro I K h
  have hI : I = 0 := (Finsupp.degree_eq_zero_iff I).mp (by omega)
  have hK : K = 0 := (Finsupp.degree_eq_zero_iff K).mp (by omega)
  subst hI hK
  rw [coeff_zero_eq_constantCoeff_apply (T (X m)), hT, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_X]

lemma totalOrderAtLeast_taylor (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (d : ℕ) :
    ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ I : Fin j →₀ ℕ, I.degree < d → coeff I f = 0) → TotalOrderAtLeast d (T f) := by
  induction d with
  | zero => intro f _; exact totalOrderAtLeast_zero _
  | succ d ih =>
    intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [eq_sum_X_mul_leadingVarQuotient f h0, map_sum]
    refine totalOrderAtLeast_sum _ _ fun m _ => ?_
    rw [map_mul, add_comm d 1]
    exact totalOrderAtLeast_mul (totalOrderAtLeast_one_taylor_X T hT m) (ih _ (coeff_leadingVarQuotient_eq_zero_of_degree_lt hf m))

theorem coeff_coeff_taylor_eq_zero_of_degree_lt {j : ℕ} {P : Type u} [NormedField P] (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : ℕ)
    (hf : ∀ I : Fin j →₀ ℕ, I.degree < d → coeff I f = 0) (K I : Fin j →₀ ℕ)
    (hI : I.degree + K.degree < d) : coeff I (coeff K (T f)) = 0 :=
  totalOrderAtLeast_taylor T hT d f hf I K hI

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
