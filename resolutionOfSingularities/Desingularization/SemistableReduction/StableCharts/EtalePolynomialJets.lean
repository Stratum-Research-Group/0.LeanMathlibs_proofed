import Desingularization.SemistableReduction.StableCharts.JetsOfSums
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace JetApproximation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem etalePoly_eval_etaleGen_eq_zero (A : FormalFlow L) :
    (A.G.map (MvPolynomial.aeval A.tt).toRingHom).eval A.θ = 0 := by
  apply Subtype.val_injective
  have := map_eval_map_aeval L.val A.G A.tt A.θ
  rw [IntermediateField.coe_zero]
  exact this.trans A.G_root

noncomputable def aevalScaledParameter (z aj : Ω) : L[X] →ₐ[k] Ω := (Polynomial.aeval (z * aj)).restrictScalars k

theorem aevalScaledParameter_apply (z aj : Ω) (p : L[X]) : aevalScaledParameter (L := L) z aj p = p.eval₂ (algebraMap L Ω) (z * aj) := by
  rw [aevalScaledParameter, AlgHom.restrictScalars_apply, Polynomial.aeval_def]

theorem eval_etalePoly_jet_div_pow_mem (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (z aj : Ω) (R T : Subalgebra k Ω) (hSubset : ∀ x ∈ R, x ∈ T)
    (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ T)
    (htt : ∀ i e, A.coeff e (A.tt i) ∈ R) (hθ : ∀ e, A.coeff e A.θ ∈ R) (M : ℕ)
    (hM : ∀ i e, M ≤ e → A.coeff e (A.tt i) = 0) (hgtt : ∀ i, g (A.tt i) = jet A z aj (A.tt i) M) (E : ℕ) :
    (A.G.map (MvPolynomial.aeval fun i => g (A.tt i)).toRingHom).eval (jet A z aj A.θ E) / z ^ E ∈ T := by
  set ptt : Fin A.D → L[X] := fun i => PowerSeries.trunc M (A.τ (A.tt i))
  have hptt : ∀ i, (ptt i : PowerSeries L) = A.τ (A.tt i) := fun i => by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · have := hM i n (by omega)
      exact congrArg _ (Subtype.val_injective (this.trans (IntermediateField.coe_zero _).symm)).symm
  have h1 := map_eval_map_aeval (aevalScaledParameter (L := L) z aj) A.G ptt (PowerSeries.trunc E (A.τ A.θ))
  have e1 : ∀ i, aevalScaledParameter (L := L) z aj (ptt i) = g (A.tt i) := fun i => by rw [aevalScaledParameter_apply, hgtt, jet]
  have e2 : aevalScaledParameter (L := L) z aj (PowerSeries.trunc E (A.τ A.θ)) = jet A z aj A.θ E := by rw [aevalScaledParameter_apply, jet]
  simp only [e1, e2] at h1
  rw [← h1, aevalScaledParameter_apply]
  refine eval₂_scaled_div_pow_mem_of_coeff_eq_zero R hSubset hz hz0 haj _ ?_ E (coeff_eval_trunc_eq_zero_of_lt A.τ A.G A.tt A.θ (etalePoly_eval_etaleGen_eq_zero A) ptt hptt E)
  have hmem : (A.G.map (MvPolynomial.aeval ptt).toRingHom).eval (PowerSeries.trunc E (A.τ A.θ)) ∈ polynomialsWithCoeffsIn L R :=
    eval_map_aeval_mem (polynomialsWithCoeffsIn L R) A.G ptt (fun i => coeff_trunc_toPowerSeries_mem (A := A) R _ (htt i) M)
      _ (coeff_trunc_toPowerSeries_mem (A := A) R _ hθ E)
  exact hmem

end JetApproximation
end Desingularization.SemistableReduction.FormalFlows
