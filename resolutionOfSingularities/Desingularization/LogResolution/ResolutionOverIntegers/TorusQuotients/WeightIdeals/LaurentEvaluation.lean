import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsTranscendentalOverImage (i : K →ₐ[k] K') (μ : K') : Prop := ∀ p : Polynomial K, Polynomial.eval₂ i.toRingHom μ p = 0 → p = 0

def HasWeight (i : K →ₐ[k] K') (μ : K') (l : ℤ) (f : K') : Prop := ∃ g, f = i g * μ ^ l

def IsWeightInvariant (i : K →ₐ[k] K') (μ : K') (A : Subalgebra k K') : Prop :=
  ∀ f ∈ A, f ∈ Submodule.span k {g | g ∈ A ∧ ∃ l, HasWeight i μ l g}

theorem ne_zero_of_isTranscendentalOverImage {i : K →ₐ[k] K'} {μ : K'} (ht : IsTranscendentalOverImage i μ) : μ ≠ 0 := by
  rintro rfl
  have := ht Polynomial.X (by simp)
  exact Polynomial.X_ne_zero this

noncomputable def laurentEval (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) : K[T;T⁻¹] →+* K' :=
  LaurentPolynomial.eval₂ i.toRingHom (Units.mk0 μ hμ)

theorem laurentEval_single (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (n : ℤ) (r : K) :
    laurentEval i μ hμ (AddMonoidAlgebra.single n r) = i r * μ ^ n := by
  rw [single_eq_C_mul_T, laurentEval, eval₂_C_mul_T]
  simp

theorem laurentEval_eq_sum_single (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (x : K[T;T⁻¹]) :
    laurentEval i μ hμ x = ∑ n ∈ x.coeff.support, laurentEval i μ hμ (AddMonoidAlgebra.single n (x.coeff n)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [map_finsuppSum]
  rfl

theorem coeff_single_mul (a b : ℤ) (r : K) (x : K[T;T⁻¹]) :
    (AddMonoidAlgebra.single a r * x).coeff (a + b) = r * x.coeff b := by
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  congr 2
  omega

theorem laurentEval_injective (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : IsTranscendentalOverImage i μ) :
    Function.Injective (laurentEval i μ hμ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := exists_T_pow f
  have h1 : Polynomial.eval₂ i.toRingHom μ f' = 0 := by
    have := congrArg (laurentEval i μ hμ) hf'
    rw [map_mul, hf, zero_mul] at this
    rw [laurentEval, eval₂_toLaurent] at this
    simpa using this
  have h3 : f' = 0 := ht f' h1
  rw [h3, map_zero] at hf'
  have : f = f * T (n : ℤ) * T (-(n : ℤ)) := by rw [mul_assoc, ← T_add]; simp
  rw [this, ← hf', zero_mul]

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K'} {x : K'} (h : IsUnitIn R x) (z : ℤ) : x ^ z ∈ R := by
  rcases z with n | n
  · simpa using R.pow_mem h.1 n
  · rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem h.2.2 _

theorem isUnitIn_mono {R R' : Subalgebra k K'} (hle : R ≤ R') {x : K'} (h : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨hle h.1, h.2.1, hle h.2.2⟩

theorem coeff_single_self (n : ℤ) (r : K) : (AddMonoidAlgebra.single n r : K[T;T⁻¹]).coeff n = r := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_single_of_ne {n m : ℤ} (h : m ≠ n) (r : K) :
    (AddMonoidAlgebra.single n r : K[T;T⁻¹]).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm h)]

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
