import Desingularization.SemistableReduction.EquivariantFamilies.ResidueSubring
import Desingularization.HahnEmbedding.EvaluationAtFamily
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianGeneratedFiniteness
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MoveChain
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

def MapsIntegerToAdmissible (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop := ∀ f, v f ≤ 1 → Q f ∈ G.admissibleSubring

include G in
theorem isPointOverValuation_of_mem_pointsOver {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : FormalFlows.IsPointOverValuation v' Q := fun f => by
  ext; simp only [coe_nnnorm]; rw [hQ f, G.hv f]

include G in
theorem valuation_integer_le_one (a : v'.integer) : v (a : K) ≤ 1 := by rw [G.hv]; exact_mod_cast a.2

theorem mapsIntegerToAdmissible_act (ρ : FormalFlows.HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hg : G.MapsIntegerToAdmissible Q) : G.MapsIntegerToAdmissible (ρ.act Q ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀]) := by
  intro f hf
  by_cases f0 : f = 0
  · rw [f0, map_zero]; exact G.admissibleSubring.zero_mem
  obtain ⟨c, -, g, hg', hact⟩ := ρ.hf f f0
  rw [hact Q _ (G.isPointOverValuation_of_mem_pointsOver hQ) (fun i => by fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)]
  have h1 : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀] a‖ ≤ 1 := fun a =>
    norm_eval₂_le_one _ _ (fun r => by
      show ‖Q (r : K)‖ ≤ 1
      rw [hQ, G.hv]; exact_mod_cast r.2) (fun i => by fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) a
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀]) := by
    refine ⟨h1, fun a ha => norm_lt_one_of_mem_span _ _ h1 ?_ a ha⟩
    rintro s ⟨r, hr, rfl⟩
    show ‖eval₂ (FormalFlows.restrictPoint Q v'.integer) _ (C r)‖ < 1
    rw [eval₂_C]
    show ‖Q (r : K)‖ < 1
    rw [hQ, G.hv]; exact_mod_cast hr
  refine G.admissibleSubring.mul_mem (hg f hf) (G.isHenselianFunction_apply_mem (R := MvPolynomial (Fin 1) v'.integer) ⟨_, hg'⟩ _ hadm
    fun b => ?_)
  · show eval₂ (FormalFlows.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀] b ∈ G.admissibleSubring
    refine MvPolynomial.eval₂_mem (s := G.admissibleSubring) (fun m _ => ?_) fun i => ?_
    · show Q ((b.coeff m : v'.integer) : K) ∈ G.admissibleSubring
      exact hg _ (G.valuation_integer_le_one _)
    · fin_cases i; exact G.C_gaussConstant_mem

theorem mapsIntegerToAdmissible_of_isTransformedEmbedding {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) (hH : T.IsHenselianGenerated) (b : Bool) {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hg : G.MapsIntegerToAdmissible Q) (hres : ∀ f, ‖Q f‖ ≤ 1 → (Q f).coeff 0 ∈ residueBoundField G.P₀ G.α₀) (e : Fin N → Fin n)
    (hmv : T.IsTransformedEmbedding b (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) Q Q') : G.MapsIntegerToAdmissible Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hmv
  have hjQ : (j.comp T.ι : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) = Q := AlgHom.ext hj2
  have hja : (fun i => j (T.a i)) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i)) := funext hj3
  have hev : ∀ r : MvPolynomial (Fin N) K, (∀ m, v (r.coeff m) ≤ 1) →
      j (Desingularization.AbsorbingWords.GenericFamilyEvaluation.evalAtFamily T r) ∈ G.residueSubring := fun r hr => by
    rw [Desingularization.AbsorbingWords.GenericFamilyEvaluation.evalAtFamily_eq_eval₂, Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂, hjQ, hja]
    refine MvPolynomial.eval₂_mem (fun m _ => G.mem_residueSubring_iff.2 ⟨hg _ (hr m), hres _ ((hQ _).trans_le (hr m))⟩)
      fun i => G.mem_residueSubring_iff.2 ⟨G.C_constants_mem _, ?_⟩
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact le_sup_right (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField G.P₀) (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩)
  have hadj : ∀ c ∈ IntermediateField.adjoin k (Set.range T.ι ∪ Set.range T.a), ‖c‖ ≤ 1 →
      j c ∈ G.residueSubring := fun c hc hn => by
    obtain ⟨p, q, hp, hq, hqn, rfl⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_eq_evalAtFamily_div_of_norm_le_one T hc hn
    rw [map_div₀, div_eq_mul_inv]
    exact G.residueSubring.mul_mem (hev p hp) (G.inv_mem_residueSubring (hev q hq) (by rw [hj1, hqn]))
  intro f hf
  have hx : ‖(if b then T.Φ else T.Φ.symm) (T.ι f)‖ ≤ 1 := by
    rw [GenericTranslate.norm_aut_or_symm_apply, T.norm_ι]; exact hf
  obtain ⟨θ, θ₀, Gp, P₁, P₂, hG, hP1, hP2, hθ₀, hθ₀n, hd, hroot, hder, hP2n, hxe⟩ := hH _ hx
  have hjθ : j θ ∈ G.residueSubring := by
    refine G.root_mem_residueSubring (P := Gp.map (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (θ₀ := j θ₀) (fun i => ?_) (hadj _ hθ₀ hθ₀n)
      ?_ ?_ ?_
    · rw [Polynomial.coeff_map]; exact hadj _ (hG i).1 (hG i).2
    · rw [← map_sub]; show ‖j (θ - θ₀)‖ < 1; rw [hj1]; exact hd
    · rw [Polynomial.eval_map]
      show Gp.eval₂ (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) ((j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) θ) = 0
      rw [Polynomial.eval₂_at_apply, hroot, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      show ‖(Polynomial.derivative Gp).eval₂ (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) ((j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) θ)‖ = 1
      rw [Polynomial.eval₂_at_apply]
      show ‖j _‖ = 1
      rw [hj1, hder]
  have hpol : ∀ P : Polynomial E, (∀ i, P.coeff i ∈ IntermediateField.adjoin k
      (Set.range T.ι ∪ Set.range T.a) ∧ ‖P.coeff i‖ ≤ 1) → j (P.eval θ) ∈ G.residueSubring := fun P hP => by
    have e : j (P.eval θ) = (P.map (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ)).eval (j θ) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply (p := P) (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) θ).symm
    rw [e]
    exact Desingularization.AbsorbingWords.GenericFamilyEvaluation.eval_mem G.residueSubring (fun i => by rw [Polynomial.coeff_map]; exact hadj _ (hP i).1 (hP i).2) hjθ
  rw [hj4, hxe, map_div₀, div_eq_mul_inv]
  exact (G.residueSubring.mul_mem (hpol P₁ hP1) (G.inv_mem_residueSubring (hpol P₂ hP2) (by rw [hj1, hP2n]))).1

end GaussPointContext

end Desingularization.SemistableReduction.EquivariantActions.MoveChain
