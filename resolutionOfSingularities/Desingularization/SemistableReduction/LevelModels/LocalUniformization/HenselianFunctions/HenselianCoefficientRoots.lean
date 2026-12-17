import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonicPolynomialRootBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionsFiniteFree
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_henselian_coeffs_root_iff_solution (R : Subring K) (hR : R ≤ v.integer) {M M' : ℕ} (μ : R) {q : ℕ} (hq : 0 < q)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q)
    (h : (MvPolynomial (Fin (M + M')) R →+* F) → F) (hh : IsHenselianFunction (extendedMaximalIdeal v R (M + M')) h) :
    ∃ (N : ℕ) (c : Fin N → (MvPolynomial (Fin M) R →+* F) → F), (∀ i, IsHenselianFunction (extendedMaximalIdeal v R M) (c i)) ∧
      ∀ (π' : R →+* F) (σ : Fin M → F), IsAdmissiblePoint (extendedMaximalIdeal v R M) (evalPoint π' σ) → ∀ z : F,
        (z ^ N + ∑ i : Fin N, c i (evalPoint π' σ) * z ^ (i : ℕ) = 0 ↔
          ∃ σ' : Fin M' → F, (∀ l, eval₂Hom (evalPoint π' σ) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) ∧
            h (evalPoint π' (Fin.append σ σ')) = z) := by
  obtain ⟨hfree, hfin⟩ := free_and_finite_quotient_relationIdeal μ hq Lo hdeg
  set A := MvPolynomial (Fin M) R
  set E := MvPolynomial (Fin M') A ⧸ relationIdeal μ q Lo
  set φE : MvPolynomial (Fin (M + M')) R →+* E := (Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables
  have hmap : IsHenselianMap (F := F) ((extendedMaximalIdeal v R M).map (algebraMap A E)) (extendedMaximalIdeal v R (M + M'))
      ((algebraMap A E).comp (C : R →+* A)) C (fun χ : E →+* F => χ.comp φE) := by
    refine isHenselianMap_comp_ringHom φE (fun p hp => ?_) (fun c => ⟨c, by simp only [φE, splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl⟩)
    have : extendedMaximalIdeal v R (M + M') ≤ ((extendedMaximalIdeal v R M).map (algebraMap A E)).comap φE := Ideal.span_le.2 (by
      rintro _ ⟨r, hr, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap]
      have : φE (C r) = algebraMap A E (C r) := by simp only [φE, splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r, hr, rfl⟩))
    exact this hp
  have hg : IsHenselianFunction ((extendedMaximalIdeal v R M).map (algebraMap A E)) (fun χ : E →+* F => h (χ.comp φE)) := isHenselianFunction_comp_of_isHenselianMap hmap hh
  obtain ⟨N, c, hc, hroot⟩ := henselianFunctionFiniteFree_forall_completeAlgClosed A F (extendedMaximalIdeal v R M) E _ hg
  refine ⟨N, c, hc, fun π' σ hadm z => ?_⟩
  rw [hroot _ hadm z]
  constructor
  · rintro ⟨χ, hχ, rfl⟩
    obtain ⟨σ', hrel, hcomp⟩ := exists_solution_of_relationIdeal_hom μ q Lo π' σ χ hχ
    exact ⟨σ', hrel, by rw [← hcomp]⟩
  · rintro ⟨σ', hrel, rfl⟩
    obtain ⟨χ, hχ, hcomp⟩ := exists_relationIdeal_lift_of_eval_eq_zero μ q Lo π' σ σ' hrel
    exact ⟨χ, hχ, by simp only [φE]; rw [hcomp]⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
