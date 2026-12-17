import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SpecializationGaussPoint
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.Specialization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def lawPolynomial (c : Ω) : MvPolynomial (Fin 2) Ω := X 0 + X 1 + C c * X 0 * X 1

theorem groupLawCoeff_eq_coeff_lawPolynomial_pow (c : Ω) (e e₁ e₂ : ℕ) :
    groupLawCoeff c e e₁ e₂ = (lawPolynomial c ^ e).coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂) := rfl

theorem eq_single_zero_add_single_one (d : Fin 2 →₀ ℕ) : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i; fin_cases i <;> simp

theorem one_le_add_of_mem_support_lawPolynomial (c : Ω) {d : Fin 2 →₀ ℕ} (hd : d ∈ (lawPolynomial c).support) : 1 ≤ d 0 + d 1 := by
  by_contra h
  have h0 : d = 0 := by
    rw [eq_single_zero_add_single_one d]
    have : d 0 = 0 := by omega
    have : d 1 = 0 := by omega
    simp [*]
  rw [MvPolynomial.mem_support_iff, h0] at hd
  apply hd
  rw [← MvPolynomial.constantCoeff_eq]
  simp [lawPolynomial]

theorem le_add_of_mem_support_lawPolynomial_pow (c : Ω) (n : ℕ) {d : Fin 2 →₀ ℕ} (hd : d ∈ (lawPolynomial c ^ n).support) : n ≤ d 0 + d 1 := by
  classical
  induction n generalizing d with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ] at hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
    have h1 := ih hd₁
    have h2 := one_le_add_of_mem_support_lawPolynomial c hd₂
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

theorem groupLawCoeff_eq_zero_of_add_lt (c : Ω) {e e₁ e₂ : ℕ} (h : e₁ + e₂ < e) : groupLawCoeff c e e₁ e₂ = 0 := by
  rw [groupLawCoeff_eq_coeff_lawPolynomial_pow]
  by_contra hne
  have := le_add_of_mem_support_lawPolynomial_pow c e (MvPolynomial.mem_support_iff.mpr hne)
  simp at this
  omega

def CoeffNormLeOne (p : MvPolynomial (Fin 2) Ω) : Prop := ∀ d, ‖p.coeff d‖₊ ≤ 1

theorem coeffNormLeOne_mul {p q : MvPolynomial (Fin 2) Ω} (hp : CoeffNormLeOne p) (hq : CoeffNormLeOne q) : CoeffNormLeOne (p * q) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  refine nnnorm_sum_le_of_forall_le _ _ _ fun x _ => ?_
  rw [nnnorm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul' (hp _) (hq _)
    _ = 1 := one_mul 1

theorem coeffNormLeOne_add {p q : MvPolynomial (Fin 2) Ω} (hp : CoeffNormLeOne p) (hq : CoeffNormLeOne q) : CoeffNormLeOne (p + q) := fun d => by
  rw [MvPolynomial.coeff_add_apply]
  exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (hp d) (hq d))

theorem coeffNormLeOne_X (i : Fin 2) : CoeffNormLeOne (X i : MvPolynomial (Fin 2) Ω) := fun d => by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

theorem coeffNormLeOne_C {c : Ω} (hc : ‖c‖₊ ≤ 1) : CoeffNormLeOne (C c : MvPolynomial (Fin 2) Ω) := fun d => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs <;> simp [hc]

theorem coeffNormLeOne_pow {p : MvPolynomial (Fin 2) Ω} (hp : CoeffNormLeOne p) (n : ℕ) : CoeffNormLeOne (p ^ n) := by
  induction n with
  | zero =>
    classical
    intro d
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact coeffNormLeOne_mul ih hp

theorem nnnorm_groupLawCoeff_le_one {c : Ω} (hc : ‖c‖₊ ≤ 1) (e e₁ e₂ : ℕ) : ‖groupLawCoeff c e e₁ e₂‖₊ ≤ 1 := by
  rw [groupLawCoeff_eq_coeff_lawPolynomial_pow]
  refine coeffNormLeOne_pow ?_ e _
  exact coeffNormLeOne_add (coeffNormLeOne_add (coeffNormLeOne_X 0) (coeffNormLeOne_X 1)) (coeffNormLeOne_mul (coeffNormLeOne_mul (coeffNormLeOne_C hc) (coeffNormLeOne_X 0)) (coeffNormLeOne_X 1))

theorem eval₂_lawPolynomial_pow (c Y X : Ω) (n : ℕ) :
    eval₂ (RingHom.id Ω) ![Y, X] (lawPolynomial c ^ n) = (Y + X + c * Y * X) ^ n := by
  simp [lawPolynomial]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
