import Desingularization.SemistableReduction.StableCharts.IdealSpanSumElim
import Desingularization.SemistableReduction.ChartsOfValuations.ResidueFieldAlgebraicity
import Desingularization.SemistableReduction.ChartsOfValuations.ResidueMinpolyLift
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.AlgebraicResidueExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_isResidueMinpolyLift (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {R : Subalgebra k Ω}
    (hR1 : ∀ f ∈ R, w f ≤ 1) (hc : localizationAtCenterSubalgebra w R = R) {z : Ω} (hz : w z ≤ 1) {H0 : Polynomial Ω}
    (hH0m : H0.Monic) (hH0c : ∀ i, H0.coeff i ∈ R) (hH0 : w (H0.eval z) < 1) : ∃ h, IsResidueMinpolyLift w R z h := by
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  have hRv : R ≤ valuationSubalgebra hw := fun f hf => hR1 f hf
  have hF : ∀ f (hf : f ∈ R), ρ ⟨f, hRv hf⟩ ∈ Set.range (algebraMap (residueField ρ R) κ) :=
    fun f hf => ⟨⟨_, residue_mem_residueField ρ hRv hf⟩, rfl⟩
  have halg : IsAlgebraic (residueField ρ R) (ρ ⟨z, hz⟩) := by
    obtain ⟨q, hq, -, hq0⟩ := exists_aeval_residue_eq_zero_of_eval_lt_one ρ hρ hRv hF hz hH0c hH0
    refine ⟨q, fun h0 => ?_, hq⟩
    have := hq0 h0 H0.natDegree
    rw [← Polynomial.leadingCoeff, hH0m.leadingCoeff, map_one] at this
    exact lt_irrefl _ this
  have hint := halg.isIntegral
  have hmon := (minpoly.monic hint).map (algebraMap (residueField ρ R) κ)
  let g : R →+* κ := (ρ.comp (Subalgebra.inclusion hRv)).toRingHom
  have hlift : (minpoly (residueField ρ R) (ρ ⟨z, hz⟩)).map (algebraMap (residueField ρ R) κ) ∈ lifts g := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    obtain ⟨f, hf, hfe⟩ := (mem_residueField_iff ρ hρ hRv hc).1 ((minpoly (residueField ρ R) (ρ ⟨z, hz⟩)).coeff n).2
    exact ⟨⟨f, hf⟩, hfe⟩
  obtain ⟨hL, hLmap, hLdeg, hLmon⟩ := lifts_and_degree_eq_and_monic hlift hmon
  have hinj : Function.Injective (algebraMap R Ω) := fun a b hab => Subtype.ext hab
  have hcoef : ∀ i, (hL.map (algebraMap R Ω)).coeff i ∈ R := fun i => by
    rw [coeff_map]; exact (hL.coeff i).2
  have hdegh : (hL.map (algebraMap R Ω)).degree = (minpoly (residueField ρ R) (ρ ⟨z, hz⟩)).degree := by
    rw [degree_map_eq_of_injective hinj, hLdeg, degree_map]
  refine ⟨hL.map (algebraMap R Ω), hLmon.map _, hcoef, ?_, ?_⟩
  · obtain ⟨Q, hQc, -, hv, hQe⟩ := exists_reduction_eval_residue ρ (fun i => hRv (hcoef i)) hz
    have hQ : Q = (minpoly (residueField ρ R) (ρ ⟨z, hz⟩)).map (algebraMap (residueField ρ R) κ) := by
      ext n; rw [hQc, ← hLmap, Polynomial.coeff_map g]
      show ρ _ = ρ (Subalgebra.inclusion hRv (hL.coeff n))
      exact congrArg ρ (Subtype.ext (coeff_map _ _))
    exact (hρ ⟨_, hv⟩).1 (by rw [hQe, hQ, eval_map, ← aeval_def, minpoly.aeval])
  · intro H hH hdeg h1
    obtain ⟨q, hq, hqd, hq0⟩ := exists_aeval_residue_eq_zero_of_eval_lt_one ρ hρ hRv hF hz hH h1
    refine hq0 (by_contra fun hne => ?_)
    have := minpoly.degree_le_of_ne_zero (residueField ρ R) (ρ ⟨z, hz⟩) hne hq
    rw [← hdegh] at this
    exact absurd (this.trans hqd) (not_le.2 hdeg)

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
