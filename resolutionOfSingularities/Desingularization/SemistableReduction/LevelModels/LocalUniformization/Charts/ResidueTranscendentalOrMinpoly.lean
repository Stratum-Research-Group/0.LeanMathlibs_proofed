import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.SubalgebraResidueField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions

theorem residueTranscendentalOrMinpoly_of_isAlgClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] :
    ResidueTranscendentalOrMinpoly k Ω w := by
  intro l C z hz
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_residue_algHom (k := k) (w := w)
  have hRv : C.R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := fun f hf => C.valuation_le_one hf
  have hF : ∀ f (hf : f ∈ C.R), ρ ⟨f, hRv hf⟩ ∈ Set.range (algebraMap (subalgebraResidueField ρ hρ C.R) κ) :=
    fun f hf => ⟨⟨_, residue_mem_subalgebraResidueField ρ hρ hRv hf⟩, rfl⟩
  by_cases halg : IsAlgebraic (subalgebraResidueField ρ hρ C.R) (ρ ⟨z, hz⟩)
  · right
    have hint := halg.isIntegral
    have hmon := (minpoly.monic hint).map (algebraMap (subalgebraResidueField ρ hρ C.R) κ)
    let g : C.R →+* κ := (ρ.comp (Subalgebra.inclusion hRv)).toRingHom
    have hlift : (minpoly (subalgebraResidueField ρ hρ C.R) (ρ ⟨z, hz⟩)).map
        (algebraMap (subalgebraResidueField ρ hρ C.R) κ) ∈ lifts g := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map]
      obtain ⟨f, hf, hfe⟩ := (mem_subalgebraResidueField_iff ρ hρ hRv C.centerSubalgebra_ring).1
        ((minpoly (subalgebraResidueField ρ hρ C.R) (ρ ⟨z, hz⟩)).coeff n).2
      exact ⟨⟨f, hf⟩, hfe⟩
    obtain ⟨hL, hLmap, hLdeg, hLmon⟩ := lifts_and_degree_eq_and_monic hlift hmon
    have hinj : Function.Injective (algebraMap C.R Ω) := fun a b hab => Subtype.ext hab
    have hcoef : ∀ i, (hL.map (algebraMap C.R Ω)).coeff i ∈ C.R := fun i => by
      rw [coeff_map]; exact (hL.coeff i).2
    have hdegh : (hL.map (algebraMap C.R Ω)).degree =
        (minpoly (subalgebraResidueField ρ hρ C.R) (ρ ⟨z, hz⟩)).degree := by
      rw [degree_map_eq_of_injective hinj, hLdeg, degree_map]
    refine ⟨hL.map (algebraMap C.R Ω), hLmon.map _, hcoef, ?_, ?_⟩
    · obtain ⟨Q, hQc, -, hv, hQe⟩ := exists_reduction_eval_eq ρ (fun i => hRv (hcoef i)) hz
      have hQ : Q = (minpoly (subalgebraResidueField ρ hρ C.R) (ρ ⟨z, hz⟩)).map
          (algebraMap (subalgebraResidueField ρ hρ C.R) κ) := by
        ext n
        rw [hQc, ← hLmap, Polynomial.coeff_map g]
        show ρ _ = ρ (Subalgebra.inclusion hRv (hL.coeff n))
        exact congrArg ρ (Subtype.ext (coeff_map _ _))
      exact (hρ ⟨_, hv⟩).1 (by rw [hQe, hQ, eval_map, ← aeval_def, minpoly.aeval])
    · intro H hH hdeg h1
      obtain ⟨q, hq, hqd, hq0⟩ := exists_aeval_residue_eq_zero_of_valuation_eval_lt_one ρ hρ hRv hF hz hH h1
      refine hq0 (by_contra fun hne => ?_)
      have hle := minpoly.degree_le_of_ne_zero (subalgebraResidueField ρ hρ C.R) (ρ ⟨z, hz⟩) hne hq
      rw [← hdegh] at hle
      exact absurd (hle.trans hqd) (not_le.2 hdeg)
  · left
    refine ⟨?_, fun H hH h1 => ?_⟩
    · let Wv : Fin C.s → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) :=
        fun l => ⟨C.W l, hRv (C.W_mem l)⟩
      have e1 : Fin.snoc (α := fun _ => Ω) C.W z =
          fun l => ((Fin.snoc (α := fun _ => (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) Wv ⟨z, hz⟩ l :
            (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) :=
        (Fin.comp_snoc Subtype.val Wv ⟨z, hz⟩).symm
      rw [e1, residuesAlgebraicIndependent_iff ρ hρ]
      have e2 : (fun l => ρ (Fin.snoc (α := fun _ => (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω))
          Wv ⟨z, hz⟩ l)) =
          Fin.snoc (α := fun _ => κ) (fun l => ρ (Wv l)) (ρ ⟨z, hz⟩) :=
        Fin.comp_snoc ρ Wv _
      rw [e2, algebraicIndependent_snoc_iff]
      refine ⟨(residuesAlgebraicIndependent_iff ρ hρ Wv).1 C.resIndep, ?_⟩
      rw [← IntermediateField.transcendental_adjoin_iff]
      refine fun ha => halg (isAlgebraic_mono ?_ ha)
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact residue_mem_subalgebraResidueField ρ hρ hRv (C.W_mem l)
    · obtain ⟨q, hq, -, hq0⟩ := exists_aeval_residue_eq_zero_of_valuation_eval_lt_one ρ hρ hRv hF hz hH h1
      exact hq0 (by_contra fun hne => halg ⟨q, hne, hq⟩)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
