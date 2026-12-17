import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JetsOfSummableSeries
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def baseGenerators (A : FormalFlow L) : Option (Fin A.D) → L := fun o => o.elim A.x0 A.tt

theorem etalePoly_eval_etaleGenerator_eq_zero (A : FormalFlow L) :
    (A.G.map (MvPolynomial.aeval (baseGenerators A)).toRingHom).eval A.θ = 0 := by
  apply Subtype.val_injective
  have := map_eval_map_aeval (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) A.G (baseGenerators A) A.θ
  rw [IntermediateField.coe_zero]
  refine this.trans (Eq.trans ?_ A.G_root)
  have e : (fun o => (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (baseGenerators A o)) =
      fun o : Option (Fin A.D) => o.elim ((A.x0 : L) : Ω) fun i => ((A.tt i : L) : Ω) := by
    funext o; cases o <;> rfl
  rw [e]; rfl

noncomputable def evalAtParam (z aj : Ω) : L[X] →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  (Polynomial.aeval (z * aj)).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))

theorem evalAtParam_apply (z aj : Ω) (p : L[X]) : evalAtParam (L := L) z aj p = p.eval₂ (algebraMap L Ω) (z * aj) := by
  rw [evalAtParam, AlgHom.restrictScalars_apply, Polynomial.aeval_def]

theorem tailsMem_complementCoord (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) (z aj : Ω)
    (R T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hBaseSubsetTarget : ∀ x ∈ R, x ∈ T) (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ T)
    (hSgR : ∀ x ∈ A.Sg, x ∈ R) (hinv : ∀ x ∈ T, normValuation Ω x = 1 → x⁻¹ ∈ T) (M : ℕ)
    (hM : ∀ i e, M ≤ e → A.coeff e (A.tt i) = 0) (hgtt : ∀ i, g (A.tt i) = jet A z aj (A.tt i) M) :
    TailsMem A g z aj T A.x0 := by
  classical
  intro E
  set x : Fin A.r → L := fun i => A.tt (A.bd i) with hx
  set P : L := ∏ i, x i with hP
  have hϖ : algebraMap k L A.ϖ ≠ 0 := (_root_.map_ne_zero _).2 A.ϖ_ne
  have hP0 : P ≠ 0 := fun h0 => hϖ (by rw [← A.prod_eq, ← hP, h0, mul_zero])
  have hx0 : ∀ i, x i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.1 hP0) i (Finset.mem_univ i)
  have hfull : ∀ i, ((PowerSeries.trunc M (A.τ (x i)) : L[X]) : PowerSeries L) = A.τ (x i) := fun i => by
    refine PowerSeries.ext fun n => ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · have := hM (A.bd i) n (by omega)
      exact (Subtype.val_injective (this.trans (IntermediateField.coe_zero _).symm)).symm
  set Wp : L[X] := ∏ i, (Polynomial.C (x i)⁻¹ * PowerSeries.trunc M (A.τ (x i))) with hWp
  have hWR : Wp ∈ polynomialsOver L R := by
    refine Subalgebra.prod_mem _ fun i _ m => ?_
    rw [Polynomial.coeff_C_mul, PowerSeries.coeff_trunc]
    split_ifs
    · have := hSgR _ (A.ax0 i m)
      rw [div_eq_inv_mul] at this
      simpa [seriesCoeff, hx] using this
    · rw [mul_zero, IntermediateField.coe_zero]; exact zero_mem _
  have hWps : (Wp : PowerSeries L) * PowerSeries.C P = A.τ P := by
    have e1 : (Wp : PowerSeries L) = ∏ i, (PowerSeries.C (x i)⁻¹ * A.τ (x i)) := by
      have e0 : (Wp : PowerSeries L) =
          ∏ i, (((Polynomial.C (x i)⁻¹ * PowerSeries.trunc M (A.τ (x i)) : L[X])) : PowerSeries L) := by
        rw [hWp]
        exact map_prod (Polynomial.coeToPowerSeries.ringHom (R := L))
          (fun i => Polynomial.C (x i)⁻¹ * PowerSeries.trunc M (A.τ (x i))) Finset.univ
      rw [e0]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.coe_mul, hfull, Polynomial.coe_C]
    rw [e1, hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ (hx0 i), map_one, one_mul]
  have hτ : A.τ A.x0 * (Wp : PowerSeries L) = PowerSeries.C A.x0 := by
    have e2 : A.τ A.x0 * A.τ P = PowerSeries.C (A.x0 * P) := by
      rw [← map_mul, hP, A.prod_eq, AlgHom.commutes, PowerSeries.algebraMap_apply]
    have hCP : (PowerSeries.C P : PowerSeries L) * PowerSeries.C P⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hP0, map_one]
    calc A.τ A.x0 * (Wp : PowerSeries L) = A.τ A.x0 * ((Wp : PowerSeries L) * PowerSeries.C P) * PowerSeries.C P⁻¹ := by
          rw [mul_assoc, mul_assoc, hCP, mul_one]
      _ = PowerSeries.C A.x0 := by
          rw [hWps, e2, map_mul, mul_assoc, hCP, mul_one]
  set U : Ω := Wp.eval₂ (algebraMap L Ω) (z * aj) with hU
  have hUe : U * (P : Ω) = g P := by
    rw [hU, hWp, Polynomial.eval₂_finsetProd, hP]
    push_cast
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hgtt (A.bd i), jet, IntermediateField.algebraMap_apply,
      IntermediateField.coe_inv]
    have : ((x i : L) : Ω) ≠ 0 := fun h0 => hx0 i (Subtype.val_injective h0)
    field_simp
    rfl
  have hPΩ : (P : Ω) ≠ 0 := fun h0 => hP0 (Subtype.val_injective h0)
  have hU1 : normValuation Ω U = 1 := by
    have h1 : ‖U‖ * ‖(P : Ω)‖ = ‖(P : Ω)‖ := by rw [← norm_mul, hUe, hg]
    have h2 : ‖U‖ = 1 := by
      have hn : ‖(P : Ω)‖ ≠ 0 := norm_ne_zero_iff.2 hPΩ
      exact mul_right_cancel₀ hn (h1.trans (one_mul _).symm)
    exact LocalHenselianPoints.normValuation_eq_one_iff.2 h2
  have hUT : U ∈ T := by
    have := eval₂_div_pow_mem_of_coeff_eq_zero R hBaseSubsetTarget hz hz0 haj Wp hWR 0 (fun m hm => absurd hm (Nat.not_lt_zero m))
    rwa [pow_zero, div_one] at this
  have hU0 : U ≠ 0 := fun h0 => by rw [h0, map_zero] at hU1; exact zero_ne_one hU1
  have hcoR : ∀ e, A.coeff e A.x0 ∈ R := fun e => hSgR _ (A.Sg_co _ e A.x0_mem)
  set q : L[X] := Polynomial.C A.x0 - PowerSeries.trunc E (A.τ A.x0) * Wp with hq
  have hqR : ∀ m, ((q.coeff m : L) : Ω) ∈ R :=
    coeff_sub_mem_of_coeff_mem R _ _ (fun m => by
      rw [Polynomial.coeff_C]; split_ifs
      · exact hSgR _ A.x0_mem
      · rw [IntermediateField.coe_zero]; exact zero_mem _)
      (coeff_mul_mem_of_coeff_mem R _ _ (coeff_trunc_toPowerSeries_mem (A := A) R _ hcoR E) hWR)
  have hq0 : ∀ m < E, q.coeff m = 0 := by
    intro m hm
    have h1 := congrArg (fun p => Polynomial.coeff p m)
      (PowerSeries.trunc_trunc_mul (n := E) (A.τ A.x0) (Wp : PowerSeries L))
    simp only [PowerSeries.coeff_trunc, if_pos hm] at h1
    rw [← Polynomial.coe_mul, Polynomial.coeff_coe, hτ] at h1
    rw [hq, Polynomial.coeff_sub, h1, PowerSeries.coeff_C, Polynomial.coeff_C, sub_self]
  have hD := eval₂_div_pow_mem_of_coeff_eq_zero R hBaseSubsetTarget hz hz0 haj q hqR E hq0
  have hqe : q.eval₂ (algebraMap L Ω) (z * aj) = (A.x0 : Ω) - jet A z aj A.x0 E * U := by
    rw [hq, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, jet]; rfl
  have hgx0 : g A.x0 * U = (A.x0 : Ω) := by
    have e3 : g A.x0 * g P = (A.x0 : Ω) * (P : Ω) := by
      rw [← map_mul, ← IntermediateField.coe_mul, hP, A.prod_eq]
      exact g.commutes A.ϖ
    rw [← hUe] at e3
    exact mul_right_cancel₀ hPΩ (by rw [mul_assoc]; exact e3)
  have : (g A.x0 - jet A z aj A.x0 E) / z ^ E = q.eval₂ (algebraMap L Ω) (z * aj) / z ^ E * U⁻¹ := by
    rw [hqe, show (A.x0 : Ω) - jet A z aj A.x0 E * U = (g A.x0 - jet A z aj A.x0 E) * U by rw [sub_mul, hgx0]]
    field_simp
  rw [this]
  exact mul_mem hD (hinv U hUT hU1)

theorem etalePoly_eval_jet_div_pow_mem (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (z aj : Ω) (R T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hBaseSubsetTarget : ∀ x ∈ R, x ∈ T) (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ T)
    (htt : ∀ i e, A.coeff e (A.tt i) ∈ R) (hx0 : ∀ e, A.coeff e A.x0 ∈ R) (hθ : ∀ e, A.coeff e A.θ ∈ R) (M : ℕ)
    (hM : ∀ i e, M ≤ e → A.coeff e (A.tt i) = 0) (hgtt : ∀ i, g (A.tt i) = jet A z aj (A.tt i) M)
    (hT0 : TailsMem A g z aj T A.x0) (E : ℕ) :
    (A.G.map (MvPolynomial.aeval fun o => g (baseGenerators A o)).toRingHom).eval (jet A z aj A.θ E) / z ^ E ∈ T := by
  set ptt : Option (Fin A.D) → L[X] := fun o =>
    o.elim (PowerSeries.trunc E (A.τ A.x0)) fun i => PowerSeries.trunc M (A.τ (A.tt i))
  have hptt : ∀ o, ∀ m < E, (ptt o).coeff m =
      PowerSeries.coeff m ((A.τ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (baseGenerators A o)) := by
    rintro (_ | i) m hm
    · change (PowerSeries.trunc E (A.τ A.x0)).coeff m = PowerSeries.coeff m (A.τ A.x0)
      rw [PowerSeries.coeff_trunc, if_pos hm]
    · change (PowerSeries.trunc M (A.τ (A.tt i))).coeff m = PowerSeries.coeff m (A.τ (A.tt i))
      rw [PowerSeries.coeff_trunc]
      split_ifs with hn
      · rfl
      · have := hM i m (by omega)
        exact (Subtype.val_injective (this.trans (IntermediateField.coe_zero _).symm)).symm
  set t1 : Option (Fin A.D) → Ω := fun o => o.elim (jet A z aj A.x0 E) fun i => g (A.tt i)
  have h1 := map_eval_map_aeval (evalAtParam (L := L) z aj) A.G ptt (PowerSeries.trunc E (A.τ A.θ))
  have e1 : (fun o => evalAtParam (L := L) z aj (ptt o)) = t1 := by
    funext o
    rcases o with _ | i
    · change evalAtParam (L := L) z aj (PowerSeries.trunc E (A.τ A.x0)) = jet A z aj A.x0 E
      rw [evalAtParam_apply, jet]
    · change evalAtParam (L := L) z aj (PowerSeries.trunc M (A.τ (A.tt i))) = g (A.tt i)
      rw [evalAtParam_apply, hgtt, jet]
  have e2 : evalAtParam (L := L) z aj (PowerSeries.trunc E (A.τ A.θ)) = jet A z aj A.θ E := by rw [evalAtParam_apply, jet]
  rw [e1, e2] at h1
  have hV1 : (A.G.map (MvPolynomial.aeval t1).toRingHom).eval (jet A z aj A.θ E) / z ^ E ∈ T := by
    rw [← h1, evalAtParam_apply]
    refine eval₂_div_pow_mem_of_coeff_eq_zero R hBaseSubsetTarget hz hz0 haj _ ?_ E
      (coeff_eval_trunc_eq_zero_of_root (A.τ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) A.G (baseGenerators A) A.θ (etalePoly_eval_etaleGenerator_eq_zero A) ptt E hptt)
    have hmem : (A.G.map (MvPolynomial.aeval ptt).toRingHom).eval (PowerSeries.trunc E (A.τ A.θ)) ∈ polynomialsOver L R :=
      eval_map_aeval_mem (polynomialsOver L R) A.G ptt (by
        rintro (_ | i)
        · exact coeff_trunc_toPowerSeries_mem (A := A) R _ hx0 E
        · exact coeff_trunc_toPowerSeries_mem (A := A) R _ (htt i) M)
        _ (coeff_trunc_toPowerSeries_mem (A := A) R _ hθ E)
    exact hmem
  have hgx0T : g A.x0 ∈ T := by
    have := hT0 0
    simpa [jet_eq_sum] using this
  have hjx0 : jet A z aj A.x0 E ∈ T := jet_mem R hBaseSubsetTarget hz hz0 haj (A := A) A.x0 hx0 E
  have hgttT : ∀ i, g (A.tt i) ∈ T := fun i => by rw [hgtt]; exact jet_mem R hBaseSubsetTarget hz hz0 haj (A := A) _ (htt i) M
  have hyT : jet A z aj A.θ E ∈ T := jet_mem R hBaseSubsetTarget hz hz0 haj (A := A) A.θ hθ E
  let tg : Option (Fin A.D) → T := fun o => o.elim ⟨g A.x0, hgx0T⟩ fun i => ⟨g (A.tt i), hgttT i⟩
  let t1T : Option (Fin A.D) → T := fun o => o.elim ⟨jet A z aj A.x0 E, hjx0⟩ fun i => ⟨g (A.tt i), hgttT i⟩
  let J : Ideal T := Ideal.span {(⟨z ^ E, pow_mem (hBaseSubsetTarget _ hz) E⟩ : T)}
  have hcong : (fun o => Ideal.Quotient.mkₐ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) J (tg o)) =
      fun o => Ideal.Quotient.mkₐ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) J (t1T o) := by
    funext o
    rcases o with _ | i
    · refine (Ideal.Quotient.eq).2 (Ideal.mem_span_singleton'.2 ⟨⟨_, hT0 E⟩, Subtype.ext ?_⟩)
      change (g A.x0 - jet A z aj A.x0 E) / z ^ E * z ^ E = g A.x0 - jet A z aj A.x0 E
      field_simp
    · rfl
  have h2 := map_eval_map_aeval (Ideal.Quotient.mkₐ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) J) A.G tg ⟨_, hyT⟩
  have h3 := map_eval_map_aeval (Ideal.Quotient.mkₐ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) J) A.G t1T ⟨_, hyT⟩
  rw [hcong, ← h3] at h2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((Ideal.Quotient.eq).1 h2)
  have h4 := map_eval_map_aeval T.val A.G tg ⟨_, hyT⟩
  have h5 := map_eval_map_aeval T.val A.G t1T ⟨_, hyT⟩
  have e4 : (fun o => T.val (tg o)) = fun o => g (baseGenerators A o) := by funext o; cases o <;> rfl
  have e5 : (fun o => T.val (t1T o)) = t1 := by funext o; cases o <;> rfl
  rw [e4] at h4
  rw [e5] at h5
  have hc' := congrArg T.val hc
  rw [map_sub, h4, h5, map_mul] at hc'
  have : (A.G.map (MvPolynomial.aeval fun o => g (baseGenerators A o)).toRingHom).eval (jet A z aj A.θ E) / z ^ E =
      (A.G.map (MvPolynomial.aeval t1).toRingHom).eval (jet A z aj A.θ E) / z ^ E + c := by
    have aux : ∀ V V1 c' : Ω, c' * z ^ E = V - V1 → V / z ^ E = V1 / z ^ E + c' := fun V V1 c' h => by
      have hV : V = V1 + c' * z ^ E := by rw [h]; ring
      rw [hV, add_div, mul_div_assoc, div_self (pow_ne_zero _ hz0), mul_one]
    exact aux _ _ _ hc'
  rw [this]
  exact add_mem hV1 c.2

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
