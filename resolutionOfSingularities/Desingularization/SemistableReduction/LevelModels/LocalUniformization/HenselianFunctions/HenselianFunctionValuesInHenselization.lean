import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InvertibleJacobianSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

theorem henselianFunctionValuesMemHenselization_of_isGround {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) :
    HenselianFunctionValuesMemHenselization k Ω := by
  classical
  intro K C A _ I F a₀ π ⟨p, z, hz, hF⟩ hπS hπI
  have hN : ChartRingsNormal k Ω (normValuation Ω) := ValuationCharts.GroundFields.chartRingsNormal hw
  have hL := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw hN
  obtain ⟨S, hS, -, hS1, hSinv⟩ := (hL K C).1
  have hSsub : localHenselization (normValuation Ω) S ⊆ localHenselization (normValuation Ω) C.R := (hL K C).2 S (by rw [hS])
  have hmemS : ∀ x, x ∈ localHenselization (normValuation Ω) C.R → x ∈ S := fun x hx => by
    rw [← SetLike.mem_coe, hS]; exact hx
  have hSl : ∀ x : S, (x : Ω) ∈ localHenselization (normValuation Ω) C.R := fun x => by rw [← hS]; exact x.2
  have hSR : ∀ f ∈ S, ‖f‖ ≤ 1 := fun f hf => LocalHenselianPoints.normValuation_le_one_iff.1 (hS1 f hf)
  have hSloc : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := fun f hf h1 => hSinv f hf (LocalHenselianPoints.normValuation_eq_one_iff.2 h1)
  let πS : A →+* S := π.codRestrict S (fun a => hmemS _ (hπS a))
  have hadm : IsAdmissiblePoint I π := ⟨fun a => hSR _ (hmemS _ (hπS a)), hπI⟩
  obtain ⟨y, hy, -⟩ := IsHenselianFunction.existsUnique_isHenselSolution p π hadm
  have hFπ : F π = eval₂ π y z := hF π hadm y hy
  set H : Fin p.m → MvPolynomial (Fin p.m) S := fun i => MvPolynomial.map πS (p.G i) with hHdef
  have hcomp : (algebraMap S Ω).comp πS = π := RingHom.ext fun _ => rfl
  have hev : ∀ (q : MvPolynomial (Fin p.m) A) (t : Fin p.m → Ω),
      eval₂ (algebraMap S Ω) t (MvPolynomial.map πS q) = eval₂ π t q := fun q t => by
    rw [eval₂_map, hcomp]
  have hcoe : ∀ (q : MvPolynomial (Fin p.m) S) (t : Fin p.m → S),
      ((aeval t q : S) : Ω) = eval₂ (algebraMap S Ω) (fun i => (t i : Ω)) q := fun q t => by
    rw [aeval_def, Algebra.algebraMap_self]
    exact (eval₂_comp_left (algebraMap S Ω) (RingHom.id S) t q).trans (by rw [RingHom.comp_id]; rfl)
  have hj : HenselSolutions.jacobianDet H = MvPolynomial.map πS (HenselSolutions.jacobianDet p.G) := by
    unfold HenselSolutions.jacobianDet
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [H, pderiv_map]
  have hyn : ∀ i, ‖y i‖ ≤ 1 := fun i => IsHenselianFunction.norm_le_one_of_isHenselSolution hadm hy i
  set X₀ := π (aeval p.y₀ (HenselSolutions.jacobianDet p.G)) with hX₀
  have hX₀n : ‖X₀‖ = 1 := by
    obtain ⟨u, hu⟩ := p.hJ
    have h1 := hπI _ hu
    rw [← HenselSolutions.aeval_jacobianDet, map_sub, map_mul, map_one] at h1
    have h2 : ‖π u * X₀‖ = 1 := LocalHenselianPoints.norm_eq_one_of_norm_sub_lt_one norm_one h1
    refine le_antisymm (hadm.1 _) ?_
    by_contra hc
    push Not at hc
    rw [norm_mul] at h2
    have : ‖π u‖ * ‖X₀‖ < 1 := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hadm.1 u)) hc
    rw [h2] at this
    exact lt_irrefl _ this
  have hX₀e : eval₂ π (fun i => π (p.y₀ i)) (HenselSolutions.jacobianDet p.G) = X₀ := IsHenselianFunction.eval₂_apply_eq_apply_aeval π p.y₀ _
  have hdet : ‖eval₂ (algebraMap S Ω) y (HenselSolutions.jacobianDet H)‖ = 1 := by
    rw [hj, hev]
    obtain ⟨-, h2⟩ := IsHenselianFunction.norm_eval₂_sub_lt_one π hadm.1 y (fun i => π (p.y₀ i)) hyn (fun i => hadm.1 _) hy.2 (HenselSolutions.jacobianDet p.G)
    rw [hX₀e] at h2
    exact LocalHenselianPoints.norm_eq_one_of_norm_sub_lt_one hX₀n h2
  obtain ⟨Gθ, θ₀, θ, hH, hyθ⟩ := LocalHenselianPoints.exists_isHenselRoot_solutions_mem_adjoin hSR hSloc H (fun i => πS (p.y₀ i)) y
    (fun i => by rw [hev]; exact hy.1 i) hy.2 hdet
  have hyS : ∀ i, y i ∈ S := fun i => hmemS _ (hSsub (PrimitiveHenselRoot.centerSubalgebra_sup_adjoin_subset_localHenselization hH (hyθ i)))
  let yS : Fin p.m → S := fun i => ⟨y i, hyS i⟩
  have hFS : F π = ((eval₂ πS yS z : S) : Ω) := by
    rw [hFπ]
    exact ((eval₂_comp_left (algebraMap S Ω) πS yS z).trans (by rw [hcomp]; rfl)).symm
  refine ⟨by rw [hFS]; exact hSl _, fun μ hμ hμI => ?_⟩
  let Jμ : Ideal S :=
    { carrier := {x | (x : Ω) / μ ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_div] at *
        exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] at *
        exact mul_mem c.2 hx }
  have hJμ : ∀ x : S, x ∈ Jμ ↔ (x : Ω) / μ ∈ S := fun _ => Iff.rfl
  have hIμ : ∀ a ∈ I, πS a ∈ Jμ := fun a ha => (hJμ _).2 (hmemS _ (hμI a ha))
  have hjac : LocalHenselianPoints.normLtOneIdeal S ≤ Ideal.jacobson ⊥ := by
    intro x hx
    rw [Ideal.mem_jacobson_bot]
    intro t
    have hx1 : ‖(x : Ω)‖ < 1 := (LocalHenselianPoints.mem_normLtOneIdeal_iff hSR x).1 hx
    have h1 : ‖((x * t + 1 : S) : Ω)‖ = 1 := by
      refine LocalHenselianPoints.norm_eq_one_of_norm_sub_lt_one (x := 1) norm_one ?_
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, add_sub_cancel_right, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hSR _ t.2)) hx1
    have h0 : ((x * t + 1 : S) : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hSloc _ (x * t + 1).2 h1⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  let y₀S : Fin p.m → S := fun i => πS (p.y₀ i)
  have hdetS : IsUnit (jacobian H y₀S).det := by
    rw [← HenselSolutions.aeval_jacobianDet]
    have h1 : ‖((aeval y₀S (HenselSolutions.jacobianDet H) : S) : Ω)‖ = 1 := by
      rw [hcoe, hj, hev]
      change ‖eval₂ π (fun i => π (p.y₀ i)) (HenselSolutions.jacobianDet p.G)‖ = 1
      rw [hX₀e]; exact hX₀n
    have h0 : ((aeval y₀S (HenselSolutions.jacobianDet H) : S) : Ω) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hSloc _ (aeval y₀S (HenselSolutions.jacobianDet H)).2 h1⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  have hn := LocalHenselianPoints.sub_mem_span_aeval_of_isUnit_det_jacobian (LocalHenselianPoints.normLtOneIdeal S) hjac H yS y₀S
    (fun i => Subtype.ext (by rw [hcoe, hev]; exact hy.1 i))
    (fun i => LocalHenselianPoints.mem_normLtOneIdeal (hy.2 i)) hdetS
  have hspan : Ideal.span (Set.range fun i => aeval y₀S (H i)) ≤ Jμ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have e : aeval y₀S (H i) = πS (aeval p.y₀ (p.G i)) := Subtype.ext (by
      rw [hcoe, hev]
      exact IsHenselianFunction.eval₂_apply_eq_apply_aeval π p.y₀ (p.G i))
    show aeval y₀S (H i) ∈ Jμ
    rw [e]
    exact hIμ _ (p.hG i)
  have hδ : ∀ i, yS i - y₀S i ∈ Jμ := fun i => hspan (hn i)
  have hdiff : eval₂ πS yS z - eval₂ πS y₀S z ∈ Jμ := by
    rw [← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
    have e : (Ideal.Quotient.mk Jμ ∘ yS) = (Ideal.Quotient.mk Jμ ∘ y₀S) :=
      funext fun i => Ideal.Quotient.eq.2 (hδ i)
    rw [e]
  have hy0z : eval₂ πS y₀S z = πS (aeval p.y₀ z) := by
    rw [aeval_def, eval₂_comp_left πS (algebraMap A A) p.y₀ z]
    simp [Function.comp_def, y₀S]
  have htot : eval₂ πS yS z - πS a₀ ∈ Jμ := by
    have e : eval₂ πS yS z - πS a₀ =
        (eval₂ πS yS z - eval₂ πS y₀S z) + πS (aeval p.y₀ z - a₀) := by
      rw [hy0z, map_sub]; ring
    rw [e]
    exact add_mem hdiff (hIμ _ hz)
  have := (hJμ _).1 htot
  rw [Subalgebra.coe_sub, ← hFS] at this
  exact hSl ⟨_, this⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
