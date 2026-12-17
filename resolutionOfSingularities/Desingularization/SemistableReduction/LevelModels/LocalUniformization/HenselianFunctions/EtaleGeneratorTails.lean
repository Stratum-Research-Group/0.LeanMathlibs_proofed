import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EtaleGeneratorJets
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionValuesInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem tailsMem_etaleGenerator [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω))
    (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) (z aj : Ω)
    {K' : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) K') (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hSe : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (hCS : ∀ x ∈ C'.R, x ∈ S)
    (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRC : ∀ x ∈ R, x ∈ C'.R) (hRle : ∀ x ∈ R, ‖x‖ ≤ 1)
    (hz : z ∈ R) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (haj : aj ∈ C'.R) (haj1 : ‖aj‖ ≤ 1)
    (hSgR : ∀ x ∈ A.Sg, x ∈ R) (htt : ∀ i e, A.coeff e (A.tt i) ∈ R) (hθ : ∀ e, A.coeff e A.θ ∈ R)
    (hstt : ∀ i, HasSum (fun e => A.coeff e (A.tt i) * (z * aj) ^ e) (g (A.tt i)))
    (hsθ : HasSum (fun e => A.coeff e A.θ * (z * aj) ^ e) (g A.θ)) :
    TailsMem A g z aj S A.θ := by
  classical
  choose d hd using A.poly
  set M := (∑ i, d i) + 1 with hMdef
  have hdM : ∀ i, d i < M := fun i => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i); omega
  have hM : ∀ i e, M ≤ e → A.coeff e (A.tt i) = 0 := fun i e he => hd i e (by have := hdM i; omega)
  have hgtt : ∀ i, g (A.tt i) = jet A z aj (A.tt i) M := fun i =>
    jet_eq_of_hasSum _ (d i) (hd i) (hstt i) M (hdM i)
  have hRS : ∀ x ∈ R, x ∈ S := fun x hx => hCS x (hRC x hx)
  have hx0 : ∀ e, A.coeff e A.x0 ∈ R := fun e => hSgR _ (A.Sg_co _ e A.x0_mem)
  have hT0 : TailsMem A g z aj C'.R A.x0 :=
    tailsMem_complementCoord A g hg z aj R C'.R hRC hz hz0 haj hSgR (fun x hx h1 => C'.inv_mem_of_valuation_eq_one hx h1) M hM hgtt
  have hgx0C : g A.x0 ∈ C'.R := by
    have := hT0 0
    simpa [jet_eq_sum] using this
  have hajS : aj ∈ S := hCS _ haj
  have httO : (fun o => ((baseGenerators A o : L) : Ω)) =
      fun o : Option (Fin A.D) => o.elim ((A.x0 : L) : Ω) fun i => ((A.tt i : L) : Ω) := by
    funext o; cases o <;> rfl
  have hθR : ((A.θ : L) : Ω) ∈ R := by have := hθ 0; rwa [FlowRingFormIffBallForm.coeff_zero_apply] at this
  have hgθ1 : ‖g A.θ‖ ≤ 1 := by rw [hg]; exact hRle _ hθR
  have hxz : ‖z * aj‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) haj1) hz1
  have main : ∀ E, 0 < E → (g A.θ - jet A z aj A.θ E) / z ^ E ∈ S := by
    intro E hE
    have hJetMem : jet A z aj A.θ E ∈ C'.R := jet_mem R hRC hz hz0 haj (A := A) A.θ hθ E
    have hnear : ‖g A.θ - jet A z aj A.θ E‖ < 1 := by
      rw [jet_eq_sum]; exact norm_sub_sum_range_lt_one _ _ _ hsθ (fun e => hRle _ (hθ e)) hxz E hE
    let xA : Option (Fin A.D) → C'.R := fun o => o.elim ⟨g A.x0, hgx0C⟩ fun i =>
      ⟨g (A.tt i), by rw [hgtt]; exact jet_mem R hRC hz hz0 haj (A := A) _ (htt i) M⟩
    let GR : C'.R[X] := A.G.map (MvPolynomial.aeval xA).toRingHom
    let t₀ : C'.R := ⟨jet A z aj A.θ E, hJetMem⟩
    let π : C'.R →+* Ω := (C'.R.val : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω).toRingHom
    let F := A.G.map (MvPolynomial.aeval fun o => g (baseGenerators A o)).toRingHom
    have hxA : (fun o => ((xA o : C'.R) : Ω)) = fun o => g (baseGenerators A o) := by
      funext o; cases o <;> rfl
    have hcomp : π.comp (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) xA).toRingHom =
        (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) fun o => g (baseGenerators A o)).toRingHom := by
      rw [← hxA]
      exact congrArg AlgHom.toRingHom
        (MvPolynomial.comp_aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (f := xA) C'.R.val)
    have hev : ∀ x : Ω, GR.eval₂ π x = F.eval x := fun x => by
      rw [Polynomial.eval₂_map, hcomp, Polynomial.eval_map]
    have hevd : ∀ x : Ω, (derivative GR).eval₂ π x = (derivative F).eval x := fun x => by
      rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval₂_map, hcomp,
        Polynomial.eval_map]
    have hroot : F.eval (g A.θ) = 0 := by
      have := map_eval_map_aeval ((g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) A.G
        (fun o => ((baseGenerators A o : L) : Ω)) ((A.θ : L) : Ω)
      rw [httO, A.G_root, map_zero] at this; exact this.symm
    have hFQ : π (GR.eval t₀) = F.eval (jet A z aj A.θ E) := by
      rw [← Polynomial.eval₂_at_apply, hev]; rfl
    let I : Ideal C'.R := Ideal.span {(⟨z ^ E, pow_mem (hRC _ hz) E⟩ : C'.R)}
    have hmemI : GR.eval t₀ ∈ I := by
      have hw' := etalePoly_eval_jet_div_pow_mem A g z aj R C'.R hRC hz hz0 haj htt hx0 hθ M hM hgtt hT0 E
      refine Ideal.mem_span_singleton'.2 ⟨⟨_, hw'⟩, Subtype.ext ?_⟩
      show F.eval (jet A z aj A.θ E) / z ^ E * z ^ E = π (GR.eval t₀)
      rw [hFQ]; field_simp
    have hDv : π ((derivative GR).eval t₀) = (derivative F).eval (jet A z aj A.θ E) := by
      rw [← Polynomial.eval₂_at_apply, hevd]; rfl
    have hD1 : ‖(derivative F).eval (g A.θ)‖ = 1 := by
      have := map_eval_map_aeval ((g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (derivative A.G)
        (fun o => ((baseGenerators A o : L) : Ω)) ((A.θ : L) : Ω)
      have hu := A.G_unit
      rw [Polynomial.derivative_map, ← httO] at hu
      rw [Polynomial.derivative_map]
      have e0 : (Polynomial.map (MvPolynomial.aeval fun o => g (baseGenerators A o)).toRingHom
            (derivative A.G)).eval (g A.θ) =
          g ((Polynomial.map (MvPolynomial.aeval fun o => ((baseGenerators A o : L) : Ω)).toRingHom
            (derivative A.G)).eval ((A.θ : L) : Ω)) := this.symm
      rw [e0, hg]; exact hu
    have hnearD : ‖(derivative F).eval (jet A z aj A.θ E) - (derivative F).eval (g A.θ)‖ < 1 := by
      rw [← hevd, ← hevd, ← LocalHenselianPoints.eval₂_toMvPolynomial π (fun _ => jet A z aj A.θ E),
        ← LocalHenselianPoints.eval₂_toMvPolynomial π (fun _ => g A.θ)]
      exact (IsHenselianFunction.norm_eval₂_sub_lt_one π (fun a => FlowRingFormIffBallForm.norm_le_one_of_mem_ring C' a.2) _ _
        (fun _ => FlowRingFormIffBallForm.norm_le_one_of_mem_ring C' hJetMem) (fun _ => hgθ1)
        (fun _ => by rw [norm_sub_rev]; exact hnear) _).2
    have hDn : ‖π ((derivative GR).eval t₀)‖ = 1 := by
      rw [hDv]; exact LocalHenselianPoints.norm_eq_one_of_norm_sub_lt_one hD1 hnearD
    have hDC : π ((derivative GR).eval t₀) ∈ C'.R := ((derivative GR).eval t₀).2
    have hinvC := C'.inv_mem_of_valuation_eq_one hDC (LocalHenselianPoints.normValuation_eq_one_iff.2 hDn)
    have hJ : ∃ u, u * (derivative GR).eval t₀ - 1 ∈ I := by
      refine ⟨⟨_, hinvC⟩, ?_⟩
      have : (⟨_, hinvC⟩ : C'.R) * (derivative GR).eval t₀ - 1 = 0 := Subtype.ext (by
        show (π ((derivative GR).eval t₀))⁻¹ * π ((derivative GR).eval t₀) - 1 = 0
        rw [inv_mul_cancel₀ (fun h => by rw [h, norm_zero] at hDn; exact zero_ne_one hDn),
          sub_self])
      rw [this]; exact zero_mem _
    obtain ⟨yf, hyf, hyr⟩ := LocalHenselianPoints.exists_isHenselianFunctionWithResidue_henselRoot (Ω := Ω) GR t₀ hmemI hJ
    have hsmall : ∀ x ∈ I, ‖π x‖ < 1 ∧ π x / z ^ E ∈ C'.R := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      have e : π (r * ⟨z ^ E, pow_mem (hRC _ hz) E⟩) = (r : Ω) * z ^ E := rfl
      refine ⟨?_, ?_⟩
      · rw [e, norm_mul, norm_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (FlowRingFormIffBallForm.norm_le_one_of_mem_ring C' r.2))
          (pow_lt_one₀ (norm_nonneg _) hz1 (by omega))
      · rw [e, mul_div_assoc, div_self (pow_ne_zero _ hz0), mul_one]; exact r.2
    have hadm : IsAdmissiblePoint I π := ⟨fun a => FlowRingFormIffBallForm.norm_le_one_of_mem_ring C' a.2, fun a ha => (hsmall a ha).1⟩
    have hyθ : yf π = g A.θ := hyr π hadm _ (by rw [hev]; exact hroot) hnear
    have hL := henselianFunctionValuesMemHenselization_of_isGround hw K' C' C'.R I yf t₀ π hyf
      (fun x => by rw [← hSe]; exact hCS _ x.2) (fun x hx => (hsmall x hx).1)
    have := hL.2 (z ^ E) (pow_ne_zero _ hz0)
      (fun x hx => by rw [← hSe]; exact hCS _ (hsmall x hx).2)
    rw [hyθ, ← hSe] at this
    exact this
  intro E
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · have h1 := main 1 one_pos
    have hj1 := jet_mem R hRS hz hz0 hajS (A := A) A.θ hθ 1
    have hj0 : jet A z aj A.θ 0 = 0 := by rw [jet_eq_sum, Finset.sum_range_zero]
    have : (g A.θ - jet A z aj A.θ 0) / z ^ 0 =
        jet A z aj A.θ 1 + z ^ 1 * ((g A.θ - jet A z aj A.θ 1) / z ^ 1) := by
      rw [hj0, pow_zero, div_one, sub_zero, pow_one]; field_simp; ring
    rw [this]; exact add_mem hj1 (mul_mem (pow_mem (hRS _ hz) _) h1)
  · exact main E hE

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
