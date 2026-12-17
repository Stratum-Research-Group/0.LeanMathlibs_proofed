import Desingularization.LogResolution.AbhyankarInequality.PrimeToPRootsOfTerms
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p]

theorem charP_separableClosureRestrictScalars : CharP (separableClosureRestrictScalars κ₀) p :=
  charP_of_injective_algebraMap (algebraMap k (separableClosureRestrictScalars κ₀)).injective p

theorem mem_separableClosureRestrictScalars_of_simple_root (Q : Polynomial Ω) (hm : Q.Monic) (hQ : ∀ i, Q.coeff i ∈ separableClosureRestrictScalars κ₀) {θ : Ω}
    (hθ : Q.eval θ = 0) (hD : (derivative Q).eval θ ≠ 0) : θ ∈ separableClosureRestrictScalars κ₀ := by
  have hl : Q ∈ lifts (algebraMap (separableClosureRestrictScalars κ₀) Ω) :=
    (lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hQ n⟩, rfl⟩
  obtain ⟨Q₁, hQ₁, -, hm₁⟩ := lifts_and_degree_eq_and_monic hl hm
  have hroot : aeval θ Q₁ = 0 := by rw [aeval_def, eval₂_eq_eval_map, hQ₁, hθ]
  have hint : IsIntegral (separableClosureRestrictScalars κ₀) θ := ⟨Q₁, hm₁, by rw [← aeval_def, hroot]⟩
  apply mem_separableClosureRestrictScalars_of_isSeparable
  obtain ⟨q, hq⟩ := minpoly.dvd (separableClosureRestrictScalars κ₀) θ hroot
  have hmp : aeval θ (minpoly (separableClosureRestrictScalars κ₀) θ) = 0 := minpoly.aeval _ _
  unfold IsSeparable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro h0
  apply hD
  rw [← hQ₁, hq, Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_mul,
    Polynomial.derivative_map, h0, Polynomial.map_zero, eval_zero, zero_mul, eval_map (p := minpoly _ θ),
    ← aeval_def, hmp, zero_mul, zero_add]

theorem exists_pow_sub_eq_of_mem_separableClosureRestrictScalars (c : Ω) (hc : c ∈ separableClosureRestrictScalars κ₀) [IsAlgClosed Ω] : ∃ d ∈ separableClosureRestrictScalars κ₀, d ^ p - d = c := by
  have := charP_separableClosureRestrictScalars (κ₀ := κ₀) (p := p)
  have hp := hpf.out
  let P : Polynomial Ω := X ^ p - X - C c
  have hdeg : P.natDegree = p := by
    have h1 : (X ^ p - X : Polynomial Ω).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
    rw [natDegree_sub_C, h1]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hdeg; exact hp.ne_zero hdeg.symm),
      hdeg]; exact_mod_cast hp.ne_zero)
  have hdc : d ^ p - d = c := by
    have := hd; simp only [P, IsRoot, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.1 this
  refine ⟨d, mem_separableClosureRestrictScalars_of_simple_root P ?_ ?_ hd ?_, hdc⟩
  · have e : P = X ^ p - (X + C c) := by simp only [P]; ring
    rw [e]; exact monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hp.one_lt)
  · intro i
    simp only [P, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    refine sub_mem (sub_mem ?_ ?_) ?_ <;> split_ifs <;> simp [hc]
  · have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
    simp [P, derivative_X_pow]

end Desingularization.LogResolution.Henselization.PrimeToPRoots
