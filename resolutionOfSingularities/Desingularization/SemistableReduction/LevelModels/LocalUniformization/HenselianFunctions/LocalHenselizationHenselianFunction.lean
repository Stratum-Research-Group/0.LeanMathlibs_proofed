import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRootsAsHenselianFunctions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace LocalHenselianPoints
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω}

theorem aeval_mem_sup_adjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (θ : Ω) (P : R[X]) : aeval θ P ∈ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ} := by
  have e : Set.range (fun _ : Fin 1 => θ) = {θ} := Set.range_const
  have h2 : aeval θ P ∈ Algebra.adjoin R (Set.range fun _ : Fin 1 => θ) := by
    rw [e, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨P, rfl⟩
  have := (AdjoinedChartRings.mem_adjoin_range_iff_mem_sup_adjoin R (fun _ : Fin 1 => θ) _).1 h2
  rwa [e] at this

theorem exists_isHenselianFunctionWithResidue_of_mem_localHenselization [CompleteSpace Ω] (C : ValuationChart (normValuation Ω) K) {z : Ω} (hz : z ∈ localHenselization (normValuation Ω) C.R) :
    ∃ (F : (C.R →+* Ω) → Ω) (z₀ : C.R), IsHenselianFunctionWithResidue (normLtOneIdeal C.R) F z₀ ∧ F (algebraMap C.R Ω) = z ∧
      ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : C.R ≤ S), localHenselization (normValuation Ω) C.R ⊆ S → ∀ (hzS : z ∈ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω),
        IsCentredPoint S ![] π → F ((π.comp (Subalgebra.inclusion hS) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C.R →+* Ω) = π ⟨z, hzS⟩ := by
  classical
  obtain ⟨G, θ₀, θ, hH, hzc⟩ := PrimitiveHenselRoot.exists_isHenselRoot_of_mem_localHenselization C hz
  obtain ⟨hGm, hGc, hθ₀, hGθ, hG', hθθ⟩ := hH
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hzc
  obtain ⟨P, rfl⟩ := exists_aeval_eq_of_mem_sup_adjoin C.R θ hg
  obtain ⟨Q, rfl⟩ := exists_aeval_eq_of_mem_sup_adjoin C.R θ hh
  obtain ⟨GR, hGR⟩ : ∃ GR : C.R[X], GR.map (algebraMap C.R Ω) = G :=
    (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hGc n⟩, rfl⟩)
  set ι : C.R →+* Ω := algebraMap C.R Ω with hι
  have hR := norm_le_one_of_mem_chart_ring C
  let t₀ : C.R := ⟨θ₀, hθ₀⟩
  have hθθ' : ‖θ - θ₀‖ < 1 := normValuation_lt_one_iff.1 hθθ
  have hn₀ : ‖θ₀‖ ≤ 1 := hR _ hθ₀
  have hn : ‖θ‖ ≤ 1 := norm_le_one_of_norm_sub_lt_one hn₀ hθθ'
  have hadm : IsAdmissiblePoint (normLtOneIdeal C.R) ι := isAdmissiblePoint_of_norm_le_one ι (fun f => hR _ f.2) (fun _ h => h)
  have near : ∀ P : C.R[X], ‖P.eval₂ ι θ‖ ≤ 1 ∧ ‖P.eval₂ ι θ - P.eval₂ ι θ₀‖ < 1 := fun P => by
    have := IsHenselianFunction.norm_eval₂_sub_lt_one ι (fun f => hR _ f.2) (fun _ : Unit => θ) (fun _ => θ₀) (fun _ => hn) (fun _ => hn₀)
      (fun _ => hθθ') (P.toMvPolynomial ())
    rwa [eval₂_toMvPolynomial, eval₂_toMvPolynomial] at this
  have hGe : ∀ x, GR.eval₂ ι x = G.eval x := fun x => by rw [← hGR, eval_map]
  have hG'e : ∀ x, (derivative GR).eval₂ ι x = (derivative G).eval x := fun x => by
    rw [← hGR, derivative_map, eval_map]
  have hres : ∀ P : C.R[X], ι (P.eval t₀) = P.eval₂ ι θ₀ := fun P => (eval₂_at_apply ι t₀).symm
  have hQa : ∀ P : C.R[X], aeval θ P = P.eval₂ ι θ := fun P => aeval_def θ P
  have hG0 : GR.eval t₀ ∈ normLtOneIdeal C.R := by
    apply mem_normLtOneIdeal
    have e1 := (near GR).2
    rw [hGe, hGe, hGθ, zero_sub, norm_neg] at e1
    change ‖ι (GR.eval t₀)‖ < 1
    rw [hres, hGe]; exact e1
  have hd1 : ‖ι ((derivative GR).eval t₀)‖ = 1 := by
    rw [hres, hG'e]
    refine norm_eq_one_of_norm_sub_lt_one (normValuation_eq_one_iff.1 hG') ?_
    have := (near (derivative GR)).2
    rwa [hG'e, hG'e, norm_sub_rev] at this
  obtain ⟨u, hu⟩ := exists_inv_of_norm_eq_one C _ hd1
  obtain ⟨yf, hyf, hyu⟩ := exists_isHenselianFunctionWithResidue_henselRoot (Ω := Ω) GR t₀ hG0 ⟨u, by rw [hu, sub_self]; exact zero_mem _⟩
  have hq1 : ‖ι (Q.eval t₀)‖ = 1 := by
    rw [hres]
    refine norm_eq_one_of_norm_sub_lt_one (x := Q.eval₂ ι θ) (by rw [← hQa]; exact normValuation_eq_one_iff.1 h1) ?_
    rw [norm_sub_rev]; exact (near Q).2
  obtain ⟨v, hv⟩ := exists_inv_of_norm_eq_one C _ hq1
  have hfe : ∀ P : C.R[X], IsHenselianFunctionWithResidue (normLtOneIdeal C.R) (fun π => P.eval₂ π (yf π)) (P.eval t₀) := fun P => by
    have := IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ (F := Ω) (I := normLtOneIdeal C.R) (fun π => π) (Ideal.Quotient.mk _)
      (fun b a hab => IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (IsHenselianFunction.isHenselianFunctionWithResidue_apply b) (Ideal.Quotient.eq.1 hab.symm)) (fun π (_ : Unit) => yf π)
      (fun _ => t₀) (fun _ => hyf) (P.toMvPolynomial ()) (P.eval t₀) (by rw [eval₂_toMvPolynomial, eval₂_at_apply])
    simpa only [eval₂_toMvPolynomial] using this
  refine ⟨fun π => P.eval₂ π (yf π) * (Q.eval₂ π (yf π))⁻¹, P.eval t₀ * v,
    IsHenselianFunction.isHenselianFunctionWithResidue_mul (hfe P) (IsHenselianFunction.isHenselianFunctionWithResidue_inv (hfe Q) (by rw [hv, sub_self]; exact zero_mem _)), ?_, ?_⟩
  · have hyθ : yf ι = θ := hyu ι hadm θ (by rw [hGe, hGθ]) hθθ'
    show P.eval₂ ι (yf ι) * (Q.eval₂ ι (yf ι))⁻¹ = aeval θ P / aeval θ Q
    rw [hyθ, hQa, hQa, div_eq_mul_inv]
  · intro S hS hlS hzS π hπ
    set ρ := ((π.comp (Subalgebra.inclusion hS) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C.R →+* Ω) with hρdef
    have hρ : IsAdmissiblePoint (normLtOneIdeal C.R) ρ := isAdmissiblePoint_comp_inclusion hS π hπ
    have hH : IsHenselRoot (normValuation Ω) C.R G θ₀ θ := ⟨hGm, hGc, hθ₀, hGθ, hG', hθθ⟩
    have hctr : ∀ x ∈ localizationAtCenterSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ}), x ∈ S :=
      fun x hx => hlS (PrimitiveHenselRoot.centerSubalgebra_sup_adjoin_subset_localHenselization hH hx)
    have hsup : ∀ x ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ}, x ∈ S := fun x hx => hctr x (le_centerSubalgebra _ hx)
    have hmem : ∀ P : C.R[X], aeval θ P ∈ S := fun P => hsup _ (aeval_mem_sup_adjoin C.R θ P)
    let sθ : S := ⟨θ, hsup θ (le_sup_right (a := C.R) (Algebra.subset_adjoin (Set.mem_singleton θ)))⟩
    have hpp := map_aeval_eq_eval₂_comp_inclusion hS π sθ hmem
    have hx : yf ρ = π sθ := by
      refine hyu ρ hρ _ ?_ ?_
      · have hz0 : (⟨aeval θ GR, hmem GR⟩ : S) = 0 :=
          Subtype.ext (show aeval θ GR = (0 : Ω) by rw [hQa, hGe, hGθ])
        have := hpp GR
        rw [hz0, map_zero] at this
        exact this.symm
      · have := (hπ.1 (sθ - Subalgebra.inclusion hS t₀)).2 hθθ'
        rwa [map_sub] at this
    show P.eval₂ ρ (yf ρ) * (Q.eval₂ ρ (yf ρ))⁻¹ = _
    have hQ0 : aeval θ Q ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : (aeval θ Q)⁻¹ ∈ S := hctr _ ⟨1, one_mem _, aeval θ Q, aeval_mem_sup_adjoin C.R θ Q, h1, (one_div _).symm⟩
    have e : (⟨aeval θ P / aeval θ Q, hzS⟩ : S) = ⟨aeval θ P, hmem P⟩ * ⟨(aeval θ Q)⁻¹, hinv⟩ :=
      Subtype.ext (by simp [div_eq_mul_inv])
    have e2 : (⟨aeval θ Q, hmem Q⟩ : S) * ⟨(aeval θ Q)⁻¹, hinv⟩ = 1 :=
      Subtype.ext (by simp [hQ0])
    have hi : π ⟨(aeval θ Q)⁻¹, hinv⟩ = (π ⟨aeval θ Q, hmem Q⟩)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, e2, map_one])
    rw [hx, ← hpp P, ← hpp Q, e, map_mul, hi]

end LocalHenselianPoints
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
