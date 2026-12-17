import Desingularization.LogResolution.StableChartRefinement.NearnessInHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem eval₂_lowerTerms_eq_sum (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) (s c z' : Fin e → Ω) :
    eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (familyLowerTerms TH t l) =
      ∑ j, ∑ i ∈ Finset.range (TH.D + 1), ((TH.ψ t l (Sum.inl j)).coeff i * s j ^ p ^ i +
        if j = l ∧ i = TH.D then 0 else (TH.ψ t l (Sum.inr j)).coeff i * z' j ^ p ^ i) := by
  unfold familyLowerTerms
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_add]
  congr 1
  · simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, coeffInteger]
  · split_ifs <;> simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, coeffInteger]

theorem sum_sum_range_eq_sum_ite_add (D : ℕ) (l : Fin e) (B : Fin e → ℕ → Ω) :
    ∑ j, ∑ i ∈ Finset.range (D + 1), B j i =
      ∑ j, ∑ i ∈ Finset.range (D + 1), (if j = l ∧ i = D then 0 else B j i) + B l D := by
  have h : ∀ j i, B j i = (if j = l ∧ i = D then 0 else B j i) +
      (if j = l ∧ i = D then B j i else 0) := by
    intro j i; split_ifs <;> simp
  conv_lhs => rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h j i]
  simp only [Finset.sum_add_distrib]
  congr 1
  simp [ite_and, Finset.sum_ite_eq', Finset.mem_range]

theorem pow_add_eval₂_lowerTerms_eq_psiVal (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) (s c z' : Fin e → Ω) :
    z' l ^ p ^ TH.D + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (familyLowerTerms TH t l) =
      additiveSystemValue p (TH.ψ t l) id s z' := by
  rw [eval₂_lowerTerms_eq_sum]
  unfold additiveSystemValue
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id]
  have hr : ∀ (q : Polynomial Ω) (x : Ω), q.natDegree ≤ TH.D →
      (q.sum fun i z => z * x ^ p ^ i) = ∑ i ∈ Finset.range (TH.D + 1), q.coeff i * x ^ p ^ i := by
    intro q x hq
    exact Polynomial.sum_over_range' q (fun n => by simp) _ (Nat.lt_succ_of_le hq)
  simp only [hr _ _ (TH.ψ_deg _ _ _)]
  rw [sum_sum_range_eq_sum_ite_add TH.D l (fun j i => (TH.ψ t l (Sum.inr j)).coeff i * z' j ^ p ^ i)]
  rw [(TH.ψ_lead t).1 l l, if_pos rfl, one_mul]
  simp only [Finset.sum_add_distrib]
  ring

theorem norm_le_one_of_familyLowerTerms_eq_zero (hp : 2 ≤ p) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) {s c z' : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1)
    (hz : ∀ l, z' l ^ p ^ TH.D +
      eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (familyLowerTerms TH t l) = 0) :
    ∀ i, ‖z' i‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨i₀, hi₀⟩ := hc
  have : Nonempty (Fin e) := ⟨i₀⟩
  obtain ⟨l, hl⟩ := Finite.exists_max (fun i => ‖z' i‖)
  set M := ‖z' l‖ with hM
  have hM1 : 1 < M := hi₀.trans_le (hl i₀)
  set q := p ^ TH.D
  have hq : 1 ≤ q := Nat.one_le_pow _ _ (by omega)
  set T := M ^ (q - 1)
  have hT1 : 1 ≤ T := one_le_pow₀ hM1.le
  have hterm : ∀ j, ∀ i ∈ Finset.range (TH.D + 1), ‖(TH.ψ t l (Sum.inl j)).coeff i * s j ^ p ^ i +
      (if j = l ∧ i = TH.D then 0 else (TH.ψ t l (Sum.inr j)).coeff i * z' j ^ p ^ i)‖ ≤ T := by
    intro j i hi
    have hi' : i ≤ TH.D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      refine le_trans ?_ hT1
      exact mul_le_one₀ (TH.ψ_mem t l _ i).2 (by positivity) (pow_le_one₀ (norm_nonneg _) (hs j))
    · split_ifs with h
      · simp; exact le_trans zero_le_one hT1
      · rcases lt_or_eq_of_le hi' with hlt | heq
        · rw [norm_mul, norm_pow]
          calc ‖(TH.ψ t l (Sum.inr j)).coeff i‖ * ‖z' j‖ ^ p ^ i ≤ 1 * M ^ p ^ i :=
                mul_le_mul (TH.ψ_mem t l _ i).2 (pow_le_pow_left₀ (norm_nonneg _) (hl j) _)
                  (by positivity) zero_le_one
            _ ≤ T := by
                rw [one_mul]
                refine pow_le_pow_right₀ hM1.le ?_
                have := Nat.pow_lt_pow_right (show 1 < p by omega) hlt
                omega
        · subst heq
          have hjl : j ≠ l := fun hj => h ⟨hj, rfl⟩
          rw [(TH.ψ_lead t).1 l j, if_neg (Ne.symm hjl)]
          simp; exact le_trans zero_le_one hT1
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_trans zero_le_one hT1)
    fun j (_ : j ∈ Finset.univ) => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (le_trans zero_le_one hT1) (hterm j)
  have hz' := hz l
  rw [eval₂_lowerTerms_eq_sum, add_eq_zero_iff_eq_neg] at hz'
  have h1 : ‖z' l ^ q‖ = M ^ q := by rw [norm_pow]
  rw [hz', norm_neg] at h1
  have h2 : M ^ q ≤ T := h1 ▸ hsum
  have h3 : T < M ^ q := by
    have : M ^ q = M ^ (q - 1) * M := by rw [← pow_succ]; congr 1; omega
    rw [this]
    exact lt_mul_of_one_lt_right (by positivity) hM1
  linarith

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
