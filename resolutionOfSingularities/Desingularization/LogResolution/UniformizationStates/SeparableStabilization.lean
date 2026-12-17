import Desingularization.LogResolution.UniformizationStates.TaylorExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsGaussBoundedBy (Λ : ℝ) (F : PowerSeries P) (B : ℝ) : Prop := ∀ m, ‖PowerSeries.coeff m F‖ * Λ ^ m ≤ B

variable {Λ : ℝ}

theorem isGaussBoundedBy_mul (hΛ : 0 < Λ) {F G : PowerSeries P} {B₁ B₂ : ℝ} (hF : IsGaussBoundedBy Λ F B₁) (hG : IsGaussBoundedBy Λ G B₂)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) : IsGaussBoundedBy Λ (F * G) (B₁ * B₂) := by
  intro m
  have hp : 0 < Λ ^ m := pow_pos hΛ m
  rw [PowerSeries.coeff_mul, ← le_div_iff₀ hp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg h₁ h₂) hp.le)
    fun p hp' => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp'
  rw [le_div_iff₀ hp, norm_mul, ← hp', pow_add]
  calc ‖PowerSeries.coeff p.1 F‖ * ‖PowerSeries.coeff p.2 G‖ * (Λ ^ p.1 * Λ ^ p.2)
      = (‖PowerSeries.coeff p.1 F‖ * Λ ^ p.1) * (‖PowerSeries.coeff p.2 G‖ * Λ ^ p.2) := by ring
    _ ≤ B₁ * B₂ := mul_le_mul (hF p.1) (hG p.2) (by positivity) h₁

theorem isGaussBoundedBy_one (hΛ : 0 < Λ) : IsGaussBoundedBy Λ (1 : PowerSeries P) 1 := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem isGaussBoundedBy_pow (hΛ : 0 < Λ) {F : PowerSeries P} {B : ℝ} (hF : IsGaussBoundedBy Λ F B) (hB : 0 ≤ B) (e : ℕ) :
    IsGaussBoundedBy Λ (F ^ e) (B ^ e) := by
  induction e with
  | zero => simpa using isGaussBoundedBy_one hΛ
  | succ e ih => rw [pow_succ, pow_succ]; exact isGaussBoundedBy_mul hΛ ih hF (pow_nonneg hB e) hB

theorem isGaussBoundedBy_X (hΛ : 0 < Λ) : IsGaussBoundedBy Λ (PowerSeries.X : PowerSeries P) Λ := by
  intro m
  rw [PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp [hΛ.le]

theorem isGaussBoundedBy_prod (hΛ : 0 < Λ) {ι : Type} (s : Finset ι) (f : ι → PowerSeries P) (B : ι → ℝ)
    (hf : ∀ i ∈ s, IsGaussBoundedBy Λ (f i) (B i)) (hB : ∀ i ∈ s, 0 ≤ B i) :
    IsGaussBoundedBy Λ (∏ i ∈ s, f i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGaussBoundedBy_one hΛ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isGaussBoundedBy_mul hΛ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hB i (Finset.mem_insert_of_mem hi)))
      (hB a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun i hi => hB i (Finset.mem_insert_of_mem hi))

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

theorem prod_taylorSubstData_pow (δ : Fin n → PowerSeries P) (d : Option (Fin n) →₀ ℕ) :
    d.prod (fun s j => taylorSubstData δ s ^ j) = PowerSeries.X ^ d none * ∏ i, δ i ^ d (some i) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]; rfl

theorem norm_finsum_le {ι : Type} {t : ι → P} (ht : (Function.support t).Finite) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖t i‖ ≤ C) : ‖∑ᶠ i, t i‖ ≤ C := by
  have hS := @taylorExpansionSubst_apply.{u}
  simp only [taylorExpansionSubst_apply] at hS
  classical
  rw [finsum_eq_sum_of_support_subset t (s := ht.toFinset) (by simp)]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => h i)

end
end Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion
