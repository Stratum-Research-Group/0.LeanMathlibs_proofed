import Desingularization.SemistableReduction.EquivariantFamilies.IntegerInclusion
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ActionExtension
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsClose {K : IntermediateField k Ω} {e : ℕ} (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e) : Prop :=
  ∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖

theorem exists_act_eq_mul_henselianFunction_of_isClose [CompleteSpace Ω] {K : IntermediateField k Ω} {e : ℕ} (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsClose ℓ) (f : K) :
    ∃ c : (Desingularization.restrict (normValuation Ω) K).integer, ‖((c : K) : Ω) - 1‖ < 1 ∧
      ∃ g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer →+* Ω) → Ω,
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e) g (C c) ∧
      ∀ P s, IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) P → (∀ i, ‖s i‖ ≤ 1) →
        ℓ.act P s f = P f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) s) := by
  by_cases hf : f = 0
  · refine ⟨1, by simp, fun _ => 1, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C 1)) fun π _ => by simp, fun P s _ _ => ?_⟩
    rw [hf, map_zero, map_zero, zero_mul]
  obtain ⟨c, -, g, hg, hv⟩ := ℓ.hf f hf
  refine ⟨c, ?_, g, hg, hv⟩
  have hiso : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) K.val := fun x => rfl
  have hs0 : ∀ i, ‖(0 : Fin e → Ω) i‖ ≤ 1 := fun i => by simp
  have hπ := LetterComposition.isAdmissible_evalPoint_of_isPointOverValuation hiso hs0
  have hb := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ hπ).1
  rw [evalPoint_C] at hb
  have h1 := hℓ K.val 0 (fun x => rfl) hs0 f hf
  rw [hv K.val 0 hiso hs0] at h1
  have hf0 : ‖K.val f‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h; exact hf (Subtype.ext h)
  have h2 : ‖g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - 1‖ < 1 := by
    have e1 : K.val f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - K.val f =
        K.val f * (g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - 1) := by ring
    rw [e1, norm_mul] at h1
    have hpos : 0 < ‖K.val f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
    nlinarith
  have e2 : ((c : K) : Ω) - 1 = -(g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - restrictPoint K.val _ c) +
      (g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - 1) := by
    simp [restrictPoint]
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h2)
  rw [norm_neg]; exact hb

end Desingularization.SemistableReduction.EquivariantActions.ActionExtension
