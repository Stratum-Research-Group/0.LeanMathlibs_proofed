import Desingularization.LogResolution.UniformizationStates.SeparableTaylorCoeffBound

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def WeightedCoeffTendstoZero (Λ : ℝ) (f : PowerSeries P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m, N ≤ m → ‖PowerSeries.coeff m f‖ * Λ ^ m ≤ ε

theorem weightedCoeffTendstoZero_mul {Λ : ℝ} (hΛ : 0 < Λ) {f g : PowerSeries P} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : IsGaussBoundedBy Λ f A) (hg : IsGaussBoundedBy Λ g B) (hfn : WeightedCoeffTendstoZero Λ f) (hgn : WeightedCoeffTendstoZero Λ g) : WeightedCoeffTendstoZero Λ (f * g) := by
  intro ε hε
  set M := max A B + 1
  have hM : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := hfn (ε / M) (div_pos hε hM)
  obtain ⟨N2, hN2⟩ := hgn (ε / M) (div_pos hε hM)
  refine ⟨N1 + N2, fun m hm => ?_⟩
  rw [PowerSeries.coeff_mul]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le_of_forall_norm_le _ _ (div_nonneg hε.le hΛm.le)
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

theorem weightedCoeffTendstoZero_pow {Λ : ℝ} (hΛ : 0 < Λ) {f : PowerSeries P} {A : ℝ} (hA : 0 ≤ A) (hf : IsGaussBoundedBy Λ f A)
    (hfn : WeightedCoeffTendstoZero Λ f) (e : ℕ) : WeightedCoeffTendstoZero Λ (f ^ e) := by
  induction e with
  | zero => simpa using weightedCoeffTendstoZero_one
  | succ e ih =>
    rw [pow_succ]
    exact weightedCoeffTendstoZero_mul hΛ (pow_nonneg hA e) hA (isGaussBoundedBy_pow hΛ.le hA hf e) hf ih hfn

theorem weightedCoeffTendstoZero_prod {Λ : ℝ} (hΛ : 0 < Λ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hf : ∀ i, IsGaussBoundedBy Λ (f i) (A i)) (hfn : ∀ i, WeightedCoeffTendstoZero Λ (f i)) :
    WeightedCoeffTendstoZero Λ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffTendstoZero_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact weightedCoeffTendstoZero_mul hΛ (hA a) (Finset.prod_nonneg fun i _ => hA i) (hf a)
      (isGaussBoundedBy_prod hΛ.le s f A hA hf) (hfn a) ih

end

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs
