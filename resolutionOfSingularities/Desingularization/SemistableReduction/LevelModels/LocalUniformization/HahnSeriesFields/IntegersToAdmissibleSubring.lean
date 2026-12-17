import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleSubringWithResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyPointEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiniteHenselianPresentation
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

def MapsIntegersToAdmissibleSubring (Q : K →ₐ[k] RealHahnSeriesField κ) : Prop := ∀ f, v f ≤ 1 → Q f ∈ G.admissibleSubring

include G in
theorem isIsometricPoint_of_mem_pointsOverValuation {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ v) : ValuationAtlases.IsIsometricPoint v' Q := fun f => by
  ext; simp only [coe_nnnorm]; rw [hQ f, G.hv f]

include G in
theorem valuation_integer_le_one (a : v'.integer) : v (a : K) ≤ 1 := by rw [G.hv]; exact_mod_cast a.2

theorem mapsIntegersToAdmissibleSubring_act_C_lastConstant (ρ : ValuationAtlases.EntireLetter k v' (RealHahnSeriesField κ) 1) {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ v)
    (hg : G.MapsIntegersToAdmissibleSubring Q) : G.MapsIntegersToAdmissibleSubring (ρ.act Q ![RealHahnSeriesField.C G.t₀]) := by
  intro f hf
  by_cases f0 : f = 0
  · rw [f0, map_zero]; exact G.admissibleSubring.zero_mem
  obtain ⟨c, -, g, hg', hact⟩ := ρ.hf f f0
  rw [hact Q _ (G.isIsometricPoint_of_mem_pointsOverValuation hQ) (fun i => by fin_cases i; exact RealHahnSeriesField.norm_C_le_one _)]
  have h1 : ∀ a, ‖ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint Q v'.integer) ![RealHahnSeriesField.C G.t₀] a‖ ≤ 1 := fun a =>
    norm_eval₂_le_one _ _ (fun r => by
      show ‖Q (r : K)‖ ≤ 1
      rw [hQ, G.hv]; exact_mod_cast r.2) (fun i => by fin_cases i; exact RealHahnSeriesField.norm_C_le_one _) a
  have hadm : ValuationAtlases.IsAdmissiblePoint (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)
      (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint Q v'.integer) ![RealHahnSeriesField.C G.t₀]) := by
    refine ⟨h1, fun a ha => norm_lt_one_of_mem_span _ _ h1 ?_ a ha⟩
    rintro s ⟨r, hr, rfl⟩
    show ‖eval₂ (ValuationAtlases.restrictPoint Q v'.integer) _ (C r)‖ < 1
    rw [eval₂_C]
    show ‖Q (r : K)‖ < 1
    rw [hQ, G.hv]; exact_mod_cast hr
  refine G.admissibleSubring.mul_mem (hg f hf) (G.isHenselianFunction_apply_mem_admissibleSubring (R := MvPolynomial (Fin 1) v'.integer) ⟨_, hg'⟩ _ hadm
    fun b => ?_)
  · show eval₂ (ValuationAtlases.restrictPoint Q v'.integer) ![RealHahnSeriesField.C G.t₀] b ∈ G.admissibleSubring
    refine MvPolynomial.eval₂_mem (s := G.admissibleSubring) (fun m _ => ?_) fun i => ?_
    · show Q ((b.coeff m : v'.integer) : K) ∈ G.admissibleSubring
      exact hg _ (G.valuation_integer_le_one _)
    · fin_cases i; exact G.C_lastConstant_mem_admissibleSubring

theorem mapsIntegersToAdmissibleSubring_of_isMove {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] {N : ℕ}
    (T : GaussPointFamily k E v N) (hH : T.HasHenselianShape) (b : Bool) {Q Q' : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ v)
    (hg : G.MapsIntegersToAdmissibleSubring Q) (hres : ∀ f, ‖Q f‖ ≤ 1 → (Q f).coeff 0 ∈ residueFieldAdjoin G.P₀ G.α₀) (e : Fin N → Fin n)
    (hmv : T.IsMove b (fun i => RealHahnSeriesField.C (G.α₀ (e i))) Q Q') : G.MapsIntegersToAdmissibleSubring Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hmv
  have hjQ : (j.comp T.ι : K →ₐ[k] RealHahnSeriesField κ) = Q := AlgHom.ext hj2
  have hja : (fun i => j (T.a i)) = fun i => RealHahnSeriesField.C (G.α₀ (e i)) := funext hj3
  have hev : ∀ r : MvPolynomial (Fin N) K, (∀ m, v (r.coeff m) ≤ 1) →
      j (GenericTuple.evalAtFamilyPoint T r) ∈ G.admissibleSubringResidueIn := fun r hr => by
    rw [GenericTuple.evalAtFamilyPoint_eq_eval₂, ResidueFieldOfClass.map_eval₂, hjQ, hja]
    refine MvPolynomial.eval₂_mem (fun m _ => G.mem_admissibleSubringResidueIn_iff.2 ⟨hg _ (hr m), hres _ ((hQ _).trans_le (hr m))⟩)
      fun i => G.mem_admissibleSubringResidueIn_iff.2 ⟨G.C_constants_mem_admissibleSubring _, ?_⟩
    rw [RealHahnSeriesField.coeff_C_zero]
    exact le_sup_right (a := hT.residueIntermediateField G.P₀) (IntermediateField.subset_adjoin k₀ _ ⟨_, rfl⟩)
  have hadj : ∀ c ∈ IntermediateField.adjoin k (Set.range T.ι ∪ Set.range T.a), ‖c‖ ≤ 1 →
      j c ∈ G.admissibleSubringResidueIn := fun c hc hn => by
    obtain ⟨p, q, hp, hq, hqn, rfl⟩ := GenericTuple.exists_eq_evalAtFamilyPoint_div T hc hn
    rw [map_div₀, div_eq_mul_inv]
    exact G.admissibleSubringResidueIn.mul_mem (hev p hp) (G.inv_mem_admissibleSubringResidueIn (hev q hq) (by rw [hj1, hqn]))
  intro f hf
  have hx : ‖(if b then T.Φ else T.Φ.symm) (T.ι f)‖ ≤ 1 := by
    rw [GenericTuple.norm_automorphism_or_symm_apply, T.norm_ι]; exact hf
  obtain ⟨θ, θ₀, Gp, P₁, P₂, hG, hP1, hP2, hθ₀, hθ₀n, hd, hroot, hder, hP2n, hxe⟩ := hH _ hx
  have hjθ : j θ ∈ G.admissibleSubringResidueIn := by
    refine G.root_mem_admissibleSubringResidueIn (P := Gp.map (j : E →+* RealHahnSeriesField κ)) (θ₀ := j θ₀) (fun i => ?_) (hadj _ hθ₀ hθ₀n)
      ?_ ?_ ?_
    · rw [Polynomial.coeff_map]; exact hadj _ (hG i).1 (hG i).2
    · rw [← map_sub]; show ‖j (θ - θ₀)‖ < 1; rw [hj1]; exact hd
    · rw [Polynomial.eval_map]
      show Gp.eval₂ (j : E →+* RealHahnSeriesField κ) ((j : E →+* RealHahnSeriesField κ) θ) = 0
      rw [Polynomial.eval₂_at_apply, hroot, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      show ‖(Polynomial.derivative Gp).eval₂ (j : E →+* RealHahnSeriesField κ) ((j : E →+* RealHahnSeriesField κ) θ)‖ = 1
      rw [Polynomial.eval₂_at_apply]
      show ‖j _‖ = 1
      rw [hj1, hder]
  have hpol : ∀ P : Polynomial E, (∀ i, P.coeff i ∈ IntermediateField.adjoin k
      (Set.range T.ι ∪ Set.range T.a) ∧ ‖P.coeff i‖ ≤ 1) → j (P.eval θ) ∈ G.admissibleSubringResidueIn := fun P hP => by
    have e : j (P.eval θ) = (P.map (j : E →+* RealHahnSeriesField κ)).eval (j θ) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply (p := P) (j : E →+* RealHahnSeriesField κ) θ).symm
    rw [e]
    exact GenericTuple.eval_mem_of_coeff_mem G.admissibleSubringResidueIn (fun i => by rw [Polynomial.coeff_map]; exact hadj _ (hP i).1 (hP i).2) hjθ
  rw [hj4, hxe, map_div₀, div_eq_mul_inv]
  exact (G.admissibleSubringResidueIn.mul_mem (hpol P₁ hP1) (G.inv_mem_admissibleSubringResidueIn (hpol P₂ hP2) (by rw [hj1, hP2n]))).1

end GaussPointContext

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
