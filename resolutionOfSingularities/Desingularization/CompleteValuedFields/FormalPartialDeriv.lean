import Desingularization.CompleteValuedFields.TranslateSubst
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_formalPartialDeriv (m : Fin j) (f : Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (formalPartialDeriv m f) = ((K m + 1 : ℕ) : P) * coeff (K + Finsupp.single m 1) f := rfl

lemma formalPartialDeriv_eq_pderiv (m : Fin j) (f : Polydisc.PolydiscSeries j P) : formalPartialDeriv m f = MvPowerSeries.pderiv (R := P) m f := by
  ext K; rw [coeff_formalPartialDeriv, coeff_pderiv]; push_cast; ring

lemma formalPartialDeriv_add (m : Fin j) (f g : Polydisc.PolydiscSeries j P) : formalPartialDeriv m (f + g) = formalPartialDeriv m f + formalPartialDeriv m g := by
  rw [formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, map_add]

lemma formalPartialDeriv_coe (m : Fin j) (p : MvPolynomial (Fin j) P) :
    formalPartialDeriv m (p : Polydisc.PolydiscSeries j P) = (MvPolynomial.pderiv m p : Polydisc.PolydiscSeries j P) := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_coe]

lemma pderiv_aeval (τ : Fin j → Polydisc.PolydiscSeries j P) (p : MvPolynomial (Fin j) P) (m : Fin j) :
    MvPowerSeries.pderiv (R := P) m (MvPolynomial.aeval τ p) =
      ∑ a, MvPolynomial.aeval τ (MvPolynomial.pderiv a p) * MvPowerSeries.pderiv (R := P) m (τ a) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∀ a, MvPolynomial.aeval τ (MvPolynomial.pderiv a (p * MvPolynomial.X i)) *
        MvPowerSeries.pderiv (R := P) m (τ a) =
        MvPolynomial.aeval τ p * MvPolynomial.aeval τ
          (MvPolynomial.pderiv a (MvPolynomial.X i : MvPolynomial (Fin j) P)) *
          MvPowerSeries.pderiv (R := P) m (τ a) +
        τ i * (MvPolynomial.aeval τ (MvPolynomial.pderiv a p) * MvPowerSeries.pderiv (R := P) m (τ a)) :=
      fun a => by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          MvPolynomial.aeval_X]; ring
    have hs : ∑ a, MvPolynomial.aeval τ p * MvPolynomial.aeval τ
          (MvPolynomial.pderiv a (MvPolynomial.X i : MvPolynomial (Fin j) P)) *
          MvPowerSeries.pderiv (R := P) m (τ a) = MvPolynomial.aeval τ p * MvPowerSeries.pderiv (R := P) m (τ i) := by
      rw [Finset.sum_eq_single i (fun a _ ha => by
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm ha), map_zero, mul_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), MvPolynomial.pderiv_X_self, map_one, mul_one]
    rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib, ← Finset.mul_sum, ← hp, hs,
      map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [IsUltrametricDist P]

lemma IsCoeffBoundedPow.formalPartialDeriv {ρ C : ℝ} {n : ℕ} {g : Polydisc.PolydiscSeries j P} (hg : IsCoeffBoundedPow ρ C (n + 1) g) (m : Fin j) :
    IsCoeffBoundedPow ρ C n (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g) := fun K => by
  rw [coeff_formalPartialDeriv, norm_mul]
  have h1 := IsUltrametricDist.norm_natCast_le_one P (K m + 1)
  have h2 := hg (K + Finsupp.single m 1)
  rw [map_add, Finsupp.degree_single, show n + 1 - (K.degree + 1) = n - K.degree by omega] at h2
  calc _ ≤ 1 * ‖coeff (K + Finsupp.single m 1) g‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

lemma norm_coeff_formalPartialDeriv_le (m : Fin j) (f : Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    ‖coeff K (formalPartialDeriv m f)‖ ≤ ‖coeff (K + Finsupp.single m 1) f‖ := by
  rw [coeff_formalPartialDeriv, norm_mul]
  exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one P _)
    (norm_nonneg _)).trans (by rw [one_mul])

lemma hasBoundedCoeffs_formalPartialDeriv {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) (m : Fin j) : HasBoundedCoeffs (formalPartialDeriv m f) :=
  ⟨supNorm f, fun K => (norm_coeff_formalPartialDeriv_le m f K).trans (norm_coeff_le_supNorm hf _)⟩

lemma hasIntegralCoeffs_formalPartialDeriv {f : Polydisc.PolydiscSeries j P} (hf : Polydisc.HasIntegralCoeffs f) (m : Fin j) : Polydisc.HasIntegralCoeffs (formalPartialDeriv m f) :=
  fun K => (norm_coeff_formalPartialDeriv_le m f K).trans (hf _)

lemma isCoeffBoundedPow_zero {ρ C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) : IsCoeffBoundedPow ρ C n (0 : Polydisc.PolydiscSeries j P) :=
  fun J => by rw [map_zero, norm_zero]; exact mul_nonneg hC (pow_nonneg hρ0 _)

lemma IsCoeffBoundedPow.sum {ι : Type*} {ρ C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (s : Finset ι)
    (g : ι → Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, IsCoeffBoundedPow ρ C n (g i)) : IsCoeffBoundedPow ρ C n (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCoeffBoundedPow_zero (j := j) (P := P) (n := n) hC hρ0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
