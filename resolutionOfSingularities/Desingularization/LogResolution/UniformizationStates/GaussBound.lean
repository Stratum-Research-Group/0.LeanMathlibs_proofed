import Desingularization.LogResolution.UniformizationStates.SeparableTaylorCoefficients
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → P) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB h

def IsGaussBoundedBy (Λ : ℝ) (f : PowerSeries P) (B : ℝ) : Prop := ∀ m, ‖PowerSeries.coeff m f‖ * Λ ^ m ≤ B

theorem isGaussBoundedBy_mul {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : PowerSeries P} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : IsGaussBoundedBy Λ f A) (hg : IsGaussBoundedBy Λ g B) : IsGaussBoundedBy Λ (f * g) (A * B) := by
  intro m
  rw [PowerSeries.coeff_mul]
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg hΛ m
  have : ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ ≤
      A * B / Λ ^ m ∨ Λ ^ m = 0 := by
    rcases hΛm.eq_or_lt with h0 | hpos
    · exact Or.inr h0.symm
    left
    apply norm_sum_le_of_forall_norm_le _ _ (div_nonneg (mul_nonneg hA hB) hΛm)
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [le_div_iff₀ hpos, norm_mul, ← hp, pow_add]
    calc ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * (Λ ^ p.1 * Λ ^ p.2)
        = (‖PowerSeries.coeff p.1 f‖ * Λ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * Λ ^ p.2) := by ring
      _ ≤ A * B := mul_le_mul (hf _) (hg _) (by positivity) hA
  rcases this with h | h
  · rcases hΛm.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · exact (le_div_iff₀ hpos).1 h
  · rw [h, mul_zero]; positivity

theorem isGaussBoundedBy_one {Λ : ℝ} : IsGaussBoundedBy Λ (1 : PowerSeries P) 1 := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · simp [h]
  · simp

theorem isGaussBoundedBy_pow {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : PowerSeries P} {A : ℝ} (hA : 0 ≤ A) (hf : IsGaussBoundedBy Λ f A)
    (e : ℕ) : IsGaussBoundedBy Λ (f ^ e) (A ^ e) := by
  induction e with
  | zero => simpa using isGaussBoundedBy_one
  | succ e ih => rw [pow_succ, pow_succ]; exact isGaussBoundedBy_mul hΛ (pow_nonneg hA _) hA ih hf

theorem isGaussBoundedBy_prod {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hf : ∀ i, IsGaussBoundedBy Λ (f i) (A i)) :
    IsGaussBoundedBy Λ (∏ i ∈ s, f i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGaussBoundedBy_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isGaussBoundedBy_mul hΛ (hA a) (Finset.prod_nonneg fun i _ => hA i) (hf a) ih

theorem isGaussBoundedBy_mono {Λ : ℝ} {f : PowerSeries P} {A B : ℝ} (hf : IsGaussBoundedBy Λ f A) (h : A ≤ B) : IsGaussBoundedBy Λ f B :=
  fun m => (hf m).trans h

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs
