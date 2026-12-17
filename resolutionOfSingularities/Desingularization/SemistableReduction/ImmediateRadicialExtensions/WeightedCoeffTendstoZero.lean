import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussBoundTaylorTerm
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def WeightedCoeffTendstoZero (Λ : ℝ) (f : PowerSeries P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m, N ≤ m → ‖PowerSeries.coeff m f‖ * Λ ^ m ≤ ε

theorem weightedCoeffTendstoZero_mul {Λ : ℝ} (hΛ : 0 < Λ) {f g : PowerSeries P} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : GaussBound Λ f A) (hg : GaussBound Λ g B) (hfn : WeightedCoeffTendstoZero Λ f) (hgn : WeightedCoeffTendstoZero Λ g) : WeightedCoeffTendstoZero Λ (f * g) := by
  intro ε hε
  set M := max A B + 1
  have hM : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := hfn (ε / M) (div_pos hε hM)
  obtain ⟨N2, hN2⟩ := hgn (ε / M) (div_pos hε hM)
  refine ⟨N1 + N2, fun m hm => ?_⟩
  rw [PowerSeries.coeff_mul]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_finset_sum_le_of_forall_le _ _ (div_nonneg hε.le hΛm.le)
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [le_div_iff₀ hΛm, norm_mul, ← hp, pow_add]
  have e1 : ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * (Λ ^ p.1 * Λ ^ p.2)
      = (‖PowerSeries.coeff p.1 f‖ * Λ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * Λ ^ p.2) := by ring
  rw [e1]
  have hBLeM : B ≤ M := by
    have := le_max_right A B; simp only [M]; linarith
  have hAM' : A ≤ M := by have := le_max_left A B; simp only [M]; linarith
  rcases le_or_gt N1 p.1 with h1 | h1
  · calc _ ≤ (ε / M) * M := mul_le_mul (hN1 _ h1) ((hg _).trans hBLeM) (by positivity)
          (div_nonneg hε.le hM.le)
      _ = ε := div_mul_cancel₀ ε hM.ne'
  · have h2 : N2 ≤ p.2 := by omega
    calc _ ≤ M * (ε / M) := mul_le_mul ((hf _).trans hAM') (hN2 _ h2) (by positivity) hM.le
      _ = ε := mul_div_cancel₀ ε hM.ne'

theorem weightedCoeffTendstoZero_one {Λ : ℝ} : WeightedCoeffTendstoZero Λ (1 : PowerSeries P) := by
  intro ε hε
  refine ⟨1, fun m hm => ?_⟩
  rw [PowerSeries.coeff_one, if_neg (by omega)]
  simp [hε.le]

theorem weightedCoeffTendstoZero_pow {Λ : ℝ} (hΛ : 0 < Λ) {f : PowerSeries P} {A : ℝ} (hA : 0 ≤ A) (hf : GaussBound Λ f A)
    (hfn : WeightedCoeffTendstoZero Λ f) (e : ℕ) : WeightedCoeffTendstoZero Λ (f ^ e) := by
  induction e with
  | zero => simpa using weightedCoeffTendstoZero_one
  | succ e ih =>
    rw [pow_succ]
    exact weightedCoeffTendstoZero_mul hΛ (pow_nonneg hA e) hA (gaussBound_pow hΛ.le hA hf e) hf ih hfn

theorem weightedCoeffTendstoZero_prod {Λ : ℝ} (hΛ : 0 < Λ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hf : ∀ i, GaussBound Λ (f i) (A i)) (hfn : ∀ i, WeightedCoeffTendstoZero Λ (f i)) :
    WeightedCoeffTendstoZero Λ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffTendstoZero_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact weightedCoeffTendstoZero_mul hΛ (hA a) (Finset.prod_nonneg fun i _ => hA i) (hf a)
      (gaussBound_prod hΛ.le s f A hA hf) (hfn a) ih

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {n : ℕ}

theorem weightedCoeffTendstoZero_of_taylor (τ : Fin n → K)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i)
    (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 < Λ) (c c0 : ℝ≥0) (hcc : c ^ 2 * c0 < 1)
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (hφb : ∀ h, GaussBound Λ (φ h) (v h)) (hδb : ∀ i, GaussBound Λ (δ i) (c0 * v (τ i)))
    (hφn : ∀ h, WeightedCoeffTendstoZero Λ (φ h)) (hδn : ∀ i, WeightedCoeffTendstoZero Λ (δ i)) (g : K) : WeightedCoeffTendstoZero Λ (χ g) := by
  classical
  intro ε hε
  set q : ℝ := ((c ^ 2 * c0 : ℝ≥0) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact_mod_cast hcc
  obtain ⟨D0, hD0⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0:ℝ) < v g + 1)) hq1
  have hterm : ∀ d : Fin n →₀ ℕ, WeightedCoeffTendstoZero Λ (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    exact weightedCoeffTendstoZero_mul hΛ (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
      (hφb (coeff d (T g)))
      (gaussBound_prod hΛ.le Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
        (fun i => by positivity) (fun i => gaussBound_pow hΛ.le (by positivity) (hδb i) _))
      (hφn _)
      (weightedCoeffTendstoZero_prod hΛ Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
        (fun i => by positivity) (fun i => gaussBound_pow hΛ.le (by positivity) (hδb i) _)
        (fun i => weightedCoeffTendstoZero_pow hΛ (by positivity) (hδb i) (hδn i) _))
  choose Nd hNd using fun d => hterm d ε hε
  set E : Finset (Fin n →₀ ℕ) :=
    (Finset.range D0).biUnion (fun j => Finset.finsuppAntidiag Finset.univ j)
  refine ⟨E.sup Nd, fun m hm => ?_⟩
  have hfin := finite_support_coeff_taylorTerm (fun d => φ (coeff d (T g))) δ hδ m
  rw [coeff_eq_finsum_taylorTerm τ hsep T hT0 hT1 φ χ δ hδ hχ0 hχτ g m,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_finset_sum_le_of_forall_le _ _ (div_nonneg hε.le hΛm.le)
  intro d _
  rw [le_div_iff₀ hΛm]
  by_cases hdD : d.degree < D0
  · have hdE : d ∈ E := by
      simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
      exact ⟨d.degree, hdD, by rw [Finsupp.degree_eq_sum], by simp⟩
    exact hNd d m ((Finset.le_sup hdE).trans hm)
  · push Not at hdD
    refine (gaussBound_taylorTerm v hΛ.le τ T φ δ c0 hφb hδb g d m).trans ?_
    have h1 : c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) ≤
        (c ^ 2 * c0) ^ d.degree * v g := by
      calc c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i)
          ≤ c0 ^ d.degree * (c ^ (2 * d.degree) * v g) :=
            mul_le_mul_of_nonneg_left (hTb g d) (by positivity)
        _ = (c ^ 2 * c0) ^ d.degree * v g := by rw [mul_pow, pow_mul]; ring
    have h2 : ((c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) : ℝ≥0) : ℝ) ≤
        q ^ d.degree * v g := by rw [hq]; exact_mod_cast h1
    refine h2.trans ?_
    calc q ^ d.degree * v g ≤ q ^ D0 * (v g + 1) :=
          mul_le_mul (pow_le_pow_of_le_one hq0 hq1.le hdD) (by linarith) (by positivity)
            (by positivity)
      _ ≤ ε := by
          have := (lt_div_iff₀ (by positivity : (0:ℝ) < v g + 1)).1 hD0
          linarith

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
