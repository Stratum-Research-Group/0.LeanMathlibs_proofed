import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.CycleRationalEquivalenceDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IdealPowers
noncomputable section

section

universe u

open MvPolynomial IsLocalRing

variable {O : Type u} [CommRing O] {c : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.mem_map_C_mul_span_X_pow {F : MvPolynomial (Fin c) O} {n : ℕ} (hF : F.IsHomogeneous n)
    (a : Ideal O) (ha : ∀ d, coeff d F ∈ a) :
    F ∈ Ideal.map (C : O →+* MvPolynomial (Fin c) O) a *
      Ideal.span (Set.range (X : Fin c → MvPolynomial (Fin c) O)) ^ n := by
  rw [F.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [monomial_eq]
  refine Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha d)) ?_
  have hdeg : (∑ i ∈ d.support, d i) = n := (hF.degree_eq_sum_deg_support hd).symm
  rw [Finsupp.prod, ← hdeg, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.eval_mem_mul_pow_of_coeff_mem (γ : Fin c → O) {F : MvPolynomial (Fin c) O} {n : ℕ}
    (hF : F.IsHomogeneous n) (a : Ideal O) (ha : ∀ d, coeff d F ∈ a) :
    eval γ F ∈ a * Ideal.span (Set.range γ) ^ n := by
  have h := Ideal.mem_map_of_mem (eval γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.mem_map_C_mul_span_X_pow hF a ha)
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Ideal.map_map] at h
  have h1 : (eval γ).comp (C : O →+* MvPolynomial (Fin c) O) = RingHom.id O := by
    ext x; simp
  rw [h1, Ideal.map_id, ← Set.range_comp] at h
  convert h using 4
  ext i; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.eval_mem_pow_of_isHomogeneous (γ : Fin c → O) {F : MvPolynomial (Fin c) O} {n : ℕ}
    (hF : F.IsHomogeneous n) : eval γ F ∈ Ideal.span (Set.range γ) ^ n := by
  simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.eval_mem_mul_pow_of_coeff_mem γ hF ⊤ (fun _ => Submodule.mem_top)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.exists_homogeneous_eval_eq_of_mem_pow (γ : Fin c → O) (n : ℕ) {x : O}
    (hx : x ∈ Ideal.span (Set.range γ) ^ n) :
    ∃ F : MvPolynomial (Fin c) O, F.IsHomogeneous n ∧ eval γ F = x := by
  induction n generalizing x with
  | zero => exact ⟨C x, isHomogeneous_C _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨F, hF, rfl⟩ := ih ha
      obtain ⟨f, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hb
      refine ⟨F * ∑ i, C (f i) * X i, hF.mul (IsHomogeneous.sum _ _ _ fun i _ =>
        isHomogeneous_C_mul_X _ _), by simp⟩
    · rintro _ _ ⟨F, hF, rfl⟩ ⟨F', hF', rfl⟩
      exact ⟨F + F', hF.add hF', by simp⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IdealPowers
