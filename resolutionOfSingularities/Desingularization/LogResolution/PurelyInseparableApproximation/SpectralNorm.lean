import Desingularization.LogResolution.PurelyInseparableApproximation.RootApproximation
open Polynomial IntermediateField
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {P : Type u} [NormedField P] [Algebra K P]

lemma norm_eq_spectralValue_minpoly (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (y : P) (hy : IsIntegral K y) :
    ‖y‖ = spectralValue (minpoly K y) := by
  have : FiniteDimensional K K⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have : Algebra.IsAlgebraic K K⟮y⟯ := Algebra.IsAlgebraic.of_finite K _
  let f : AbsoluteValue K⟮y⟯ ℝ :=
    { toFun := fun z => ‖(z : P)‖
      map_mul' := fun a b => by simp
      nonneg' := fun _ => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : P) b }
  have h := spectralNorm_unique_field_norm_ext (f := f) (fun c => hK c)
    (AdjoinSimple.gen K y)
  simpa [f, spectralNorm, IntermediateField.minpoly_gen] using h

lemma norm_adjoinSimple_algHom_apply_eq (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (α : P) (hα : IsIntegral K α)
    (σ : K⟮α⟯ →ₐ[K] P) (z : K⟮α⟯) : ‖σ z‖ = ‖(z : P)‖ := by
  have : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  rw [norm_eq_spectralValue_minpoly hK _ (hz.map σ), show (z : P) = K⟮α⟯.val z from rfl,
    norm_eq_spectralValue_minpoly hK _ (hz.map (K⟮α⟯.val)),
    minpoly.algHom_eq σ σ.injective, minpoly.algHom_eq _ (K⟮α⟯.val).injective]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_le_one_of_eval_eq_zero_of_monic (f : P[X]) (hf : f.Monic) (hc : ∀ i, ‖f.coeff i‖ ≤ 1) (y : P)
    (hy : f.eval y = 0) : ‖y‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hdeg : f.natDegree < f.natDegree + 1 := Nat.lt_succ_self _
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, hf.coeff_natDegree, one_mul] at hy
  have hy1 : 0 < ‖y‖ := one_pos.trans h
  have hrest : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * y ^ i‖ < ‖y ^ f.natDegree‖ := by
    rw [norm_pow]
    apply norm_sum_lt_of_forall_lt _ _ (by positivity)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    calc ‖f.coeff i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ i := by gcongr; exact hc i
      _ < ‖y‖ ^ f.natDegree := by rw [one_mul]; exact pow_lt_pow_right₀ h hi
  have := norm_add_eq_left_of_lt (a := y ^ f.natDegree) hrest
  rw [add_comm, hy, norm_zero, norm_pow] at this
  exact absurd this.symm (pow_pos hy1 _).ne'

variable {K : Type u} [Field K] [Algebra K P]

lemma norm_eq_one_of_isIntegral_of_ne_zero (hK : ∀ c : K, ‖algebraMap K P c‖ ≤ 1) (y : P) (hy : IsIntegral K y)
    (hy0 : y ≠ 0) : ‖y‖ = 1 := by
  have key : ∀ z : P, IsIntegral K z → ‖z‖ ≤ 1 := by
    intro z hz
    refine norm_le_one_of_eval_eq_zero_of_monic ((minpoly K z).map (algebraMap K P)) ((minpoly.monic hz).map _)
      (fun i => by rw [coeff_map]; exact hK _) z ?_
    rw [eval_map_algebraMap, minpoly.aeval]
  have h1 := key y hy
  have hinv : IsIntegral K y⁻¹ := (hy.isAlgebraic.inv).isIntegral
  have h2 := key y⁻¹ hinv
  rw [norm_inv] at h2
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have : 1 ≤ ‖y‖ := by
    by_contra hlt
    push Not at hlt
    have := one_lt_inv₀ hpos |>.2 hlt
    linarith
  linarith

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
