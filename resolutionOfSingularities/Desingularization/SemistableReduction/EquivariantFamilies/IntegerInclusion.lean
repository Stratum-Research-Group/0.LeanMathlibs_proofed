import Desingularization.SemistableReduction.EquivariantFamilies.AutomorphismAction
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleExtension
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ActionExtension
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def integerInclusion {K L : IntermediateField k Ω} (h : K ≤ L) :
    (Desingularization.restrict (normValuation Ω) K).integer →+* (Desingularization.restrict (normValuation Ω) L).integer :=
  (((inclusion h : K →ₐ[k] L) : K →+* L).comp (Desingularization.restrict (normValuation Ω) K).integer.subtype).codRestrict _
    (fun r => r.2)

theorem coe_integerInclusion {K L : IntermediateField k Ω} (h : K ≤ L) (r : (Desingularization.restrict (normValuation Ω) K).integer) :
    (((integerInclusion h r : (Desingularization.restrict (normValuation Ω) L).integer) : L) : Ω) = ((r : K) : Ω) := rfl

theorem maximalIdealMvPolynomial_le_comap_map {K L : IntermediateField k Ω} (h : K ≤ L) (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e ≤
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e).comap (MvPolynomial.map (integerInclusion h)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  change (MvPolynomial.map (integerInclusion h) (C r : MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer)) ∈
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e
  rw [map_C]
  exact Ideal.subset_span ⟨integerInclusion h r, hr, rfl⟩

theorem isHenselianFunctionWithResidue_comp_map_integerInclusion [CompleteSpace Ω] {K L : IntermediateField k Ω} (h : K ≤ L) {e : ℕ}
    {g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer →+* Ω) → Ω}
    {c : MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer}
    (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e) g c) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e)
      (fun π => g (π.comp (MvPolynomial.map (integerInclusion h)))) (MvPolynomial.map (integerInclusion h) c) := by
  let ρ : MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer →+*
      MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) L).integer :=
    MvPolynomial.map (integerInclusion h)
  refine (Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionComp_of_completeSpace (A := MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) L).integer) (F := Ω)
    (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e)
    (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer)
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e)
    (fun π => π.comp ρ) ((Ideal.Quotient.mk _).comp ρ) ?_ ?_).2 g c (ρ c) hg rfl
  · intro b a0 ha
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (ρ b)) (Ideal.Quotient.eq.1 ha.symm)
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (maximalIdealMvPolynomial_le_comap_map h e hb)

theorem isHenselianFunctionWithResidue_sum {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A} {ι : Type*}
    (s : Finset ι) (f : ι → (A →+* F) → F) (a : ι → A) (h : ∀ i ∈ s, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (f i) (a i)) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => ∑ i ∈ s, f i π) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (0 : A)) fun π _ => by simp
  | insert i s hi ih =>
    have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr this fun π _ => by simp only [Finset.sum_insert hi]

end Desingularization.SemistableReduction.EquivariantActions.ActionExtension
