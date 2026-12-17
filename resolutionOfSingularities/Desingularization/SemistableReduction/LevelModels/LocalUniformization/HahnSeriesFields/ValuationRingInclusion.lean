import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AutomorphismLetters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleExtension
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def valuationRingInclusion {K L : IntermediateField k Ω} (h : K ≤ L) :
    (restrictValuation (normValuation Ω) K).integer →+* (restrictValuation (normValuation Ω) L).integer :=
  (((inclusion h : K →ₐ[k] L) : K →+* L).comp (restrictValuation (normValuation Ω) K).integer.subtype).codRestrict _
    (fun r => r.2)

theorem coe_valuationRingInclusion {K L : IntermediateField k Ω} (h : K ≤ L) (r : (restrictValuation (normValuation Ω) K).integer) :
    (((valuationRingInclusion h r : (restrictValuation (normValuation Ω) L).integer) : L) : Ω) = ((r : K) : Ω) := rfl

theorem extendedMaximalIdeal_le_comap_map {K L : IntermediateField k Ω} (h : K ≤ L) (e : ℕ) :
    extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (restrictValuation (normValuation Ω) K).integer e ≤
      (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (restrictValuation (normValuation Ω) L).integer e).comap (MvPolynomial.map (valuationRingInclusion h)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  change (MvPolynomial.map (valuationRingInclusion h) (C r : MvPolynomial (Fin e) (restrictValuation (normValuation Ω) K).integer)) ∈
    extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (restrictValuation (normValuation Ω) L).integer e
  rw [map_C]
  exact Ideal.subset_span ⟨valuationRingInclusion h r, hr, rfl⟩

theorem isHenselianFunctionWithResidue_map_valuationRingInclusion [CompleteSpace Ω] {K L : IntermediateField k Ω} (h : K ≤ L) {e : ℕ}
    {g : (MvPolynomial (Fin e) (restrictValuation (normValuation Ω) K).integer →+* Ω) → Ω}
    {c : MvPolynomial (Fin e) (restrictValuation (normValuation Ω) K).integer}
    (hg : IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (restrictValuation (normValuation Ω) K).integer e) g c) :
    IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (restrictValuation (normValuation Ω) L).integer e)
      (fun π => g (π.comp (MvPolynomial.map (valuationRingInclusion h)))) (MvPolynomial.map (valuationRingInclusion h) c) := by
  let ρ : MvPolynomial (Fin e) (restrictValuation (normValuation Ω) K).integer →+*
      MvPolynomial (Fin e) (restrictValuation (normValuation Ω) L).integer :=
    MvPolynomial.map (valuationRingInclusion h)
  refine (henselianFunctionComp (A := MvPolynomial (Fin e) (restrictValuation (normValuation Ω) L).integer) (F := Ω)
    (I := extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (restrictValuation (normValuation Ω) L).integer e)
    (MvPolynomial (Fin e) (restrictValuation (normValuation Ω) K).integer)
    (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (restrictValuation (normValuation Ω) K).integer e)
    (fun π => π.comp ρ) ((Ideal.Quotient.mk _).comp ρ) ?_ ?_).2 g c (ρ c) hg rfl
  · intro b a0 ha
    exact isHenselianFunctionWithResidue_of_sub_mem (isHenselianFunctionWithResidue_apply (ρ b)) (Ideal.Quotient.eq.1 ha.symm)
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (extendedMaximalIdeal_le_comap_map h e hb)

theorem isHenselianFunctionWithResidue_sum {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A} {ι : Type*}
    (s : Finset ι) (f : ι → (A →+* F) → F) (a : ι → A) (h : ∀ i ∈ s, IsHenselianFunctionWithResidue I (f i) (a i)) :
    IsHenselianFunctionWithResidue I (fun π => ∑ i ∈ s, f i π) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHenselianFunctionWithResidue_congr (isHenselianFunctionWithResidue_apply (0 : A)) fun π _ => by simp
  | insert i s hi ih =>
    have := isHenselianFunctionWithResidue_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    exact isHenselianFunctionWithResidue_congr this fun π _ => by simp only [Finset.sum_insert hi]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
