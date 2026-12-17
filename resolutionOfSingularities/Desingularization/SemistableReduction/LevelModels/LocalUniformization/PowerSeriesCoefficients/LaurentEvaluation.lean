import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def evalLaurent (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) : K[T;T⁻¹] →+* K' :=
  LaurentPolynomial.eval₂ i.toRingHom (Units.mk0 μ hμ)

theorem evalLaurent_single (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (n : ℤ) (r : K) :
    evalLaurent i μ hμ (AddMonoidAlgebra.single n r) = i r * μ ^ n := by
  rw [single_eq_C_mul_T, evalLaurent, eval₂_C_mul_T]
  simp

theorem evalLaurent_eq_sum_single (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (x : K[T;T⁻¹]) :
    evalLaurent i μ hμ x = ∑ n ∈ x.coeff.support, evalLaurent i μ hμ (AddMonoidAlgebra.single n (x.coeff n)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [map_finsuppSum]
  rfl

theorem coeff_single_mul_add (a b : ℤ) (r : K) (x : K[T;T⁻¹]) :
    (AddMonoidAlgebra.single a r * x).coeff (a + b) = r * x.coeff b := by
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  congr 2
  omega

theorem evalLaurent_injective (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ) :
    Function.Injective (evalLaurent i μ hμ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := exists_T_pow f
  have h1 : Polynomial.eval₂ i.toRingHom μ f' = 0 := by
    have := congrArg (evalLaurent i μ hμ) hf'
    rw [map_mul, hf, zero_mul] at this
    rw [evalLaurent, eval₂_toLaurent] at this
    simpa using this
  let φ : K →+* i.fieldRange := i.toRingHom.codRestrict i.fieldRange
    (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have h2 : f'.map φ = 0 := by
    rw [transcendental_iff] at ht
    apply ht
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap i.fieldRange K').comp φ = i.toRingHom := by ext; rfl
    rw [e]
    exact h1
  have h3 : f' = 0 := (Polynomial.map_eq_zero_iff φ.injective).1 h2
  rw [h3, map_zero] at hf'
  have : f = f * T (n : ℤ) * T (-(n : ℤ)) := by
    rw [mul_assoc, ← T_add]
    simp
  rw [this, ← hf', zero_mul]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
