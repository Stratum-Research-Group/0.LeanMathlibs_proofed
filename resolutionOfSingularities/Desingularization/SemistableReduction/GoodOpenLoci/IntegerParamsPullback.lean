import Desingularization.SemistableReduction.EquivariantFamilies.TransportedPointUnitFactor
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.TransportedPoint

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

noncomputable def pullbackVarValue (α : Fin n → v'.integer) (ui : v'.integer) :
    Option (Fin (n + 1)) → MvPolynomial (Fin 1) v'.integer := fun o =>
  Option.elim o (C ui) (Fin.snoc (α := fun _ => MvPolynomial (Fin 1) v'.integer)
    (fun j => C (α j)) (X 0))

noncomputable def pullbackHom (α : Fin n → v'.integer) (ui : v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* MvPolynomial (Fin 1) v'.integer :=
  eval₂Hom C (pullbackVarValue α ui)

noncomputable def integerParamsSnoc (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin n → v'.integer) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : Fin (n + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) t

theorem evalPoint_comp_pullbackHom (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval α U₀ = 1)
    (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint P v'.integer) s).comp (pullbackHom α ui) =
      pointWithInverseDenominator v' (rename Fin.castSucc U₀) P (integerParamsSnoc P α (s 0)) := by
  have hev : eval₂ (FormalFlows.restrictPoint P v'.integer) (integerParamsSnoc P α (s 0)) (rename Fin.castSucc U₀) =
      FormalFlows.restrictPoint P v'.integer (eval α U₀) := by
    rw [eval₂_rename, restrictPoint_eval]
    congr 1
    funext j
    simp [integerParamsSnoc, FormalFlows.restrictPoint]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · simp [pullbackHom, Desingularization.HenselianFunctions.evalPoint, pointWithInverseDenominator_C, FormalFlows.restrictPoint]
  · cases o with
    | none =>
      rw [pointWithInverseDenominator_X_none, hev]
      have e := congrArg (FormalFlows.restrictPoint P v'.integer) hui
      rw [map_mul, map_one] at e
      rw [← eq_inv_of_mul_eq_one_left e]
      simp [pullbackHom, pullbackVarValue, Desingularization.HenselianFunctions.evalPoint]
    | some i =>
      rw [pointWithInverseDenominator_X_some]
      induction i using Fin.lastCases with
      | last => simp [pullbackHom, pullbackVarValue, Desingularization.HenselianFunctions.evalPoint, integerParamsSnoc]
      | cast j => simp [pullbackHom, pullbackVarValue, Desingularization.HenselianFunctions.evalPoint, integerParamsSnoc, FormalFlows.restrictPoint]

theorem coe_eval_eq_eval_map_subtype (U₀ : MvPolynomial (Fin n) v'.integer) (α : Fin n → v'.integer) :
    ((eval α U₀ : v'.integer) : K) = eval (fun i => ((α i : v'.integer) : K)) (map v'.integer.subtype U₀) := by
  change v'.integer.subtype (eval₂ (RingHom.id _) _ U₀) = _
  rw [eval₂_comp_left, eval_map, RingHom.comp_id]
  rfl

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ}

theorem isAdmissible_integerParamsSnoc (hv : ∀ f, v f = v' f) (U₀ : MvPolynomial (Fin n) v'.integer)
    (α : Fin n → v'.integer) (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f, ‖P f‖ = v f) {t : Desingularization.AbsorbingWords.RealHahnSeries κ} (ht : ‖t‖ ≤ 1) :
    IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (integerParamsSnoc P α t) := by
  refine ⟨hP, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [integerParamsSnoc] using ht
    | cast j =>
      simp only [integerParamsSnoc, Fin.snoc_castSucc]
      rw [hP, hv]
      exact_mod_cast (α j).2
  · rw [evalAtPoint_apply, eval₂_rename]
    have : eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (integerParamsSnoc P α t ∘ Fin.castSucc) (map v'.integer.subtype U₀) =
        P ((eval α U₀ : v'.integer) : K) := by
      rw [coe_eval_eq_eval_map_subtype]
      change _ = (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (RingHom.id _) _ _)
      rw [eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext i
      simp [integerParamsSnoc]
    rw [this, hP, hv, hα]; simp

theorem pullbackHom_rename_rename (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) :
    pullbackHom α ui (rename some (rename Fin.castSucc U₀)) = C (eval α U₀) := by
  rw [pullbackHom, coe_eval₂Hom, rename_rename, eval₂_rename]
  change _ = C (eval₂ (RingHom.id _) _ U₀)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext j
  simp [pullbackVarValue]

theorem isHenselianFunction_comp_pullbackHom (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval α U₀ = 1)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : Desingularization.HenselianFunctions.IsHenselianFunction (idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀)) g) :
    Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (fun π => g (π.comp (pullbackHom α ui))) := by
  obtain ⟨b, hb⟩ := hg
  have hJ : ∀ b ∈ idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀),
      ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (pullbackHom α ui)) b = 0 := by
    intro b hb
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    revert b
    change idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀) ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1).comap (pullbackHom α ui)
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show pullbackHom α ui (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1
      rw [pullbackHom, coe_eval₂Hom, eval₂_C]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    · show pullbackHom α ui (X none * rename some (rename Fin.castSucc U₀) - 1) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1
      rw [map_sub, map_mul, pullbackHom_rename_rename, map_one]
      have : pullbackHom α ui (X none) = C ui := by simp [pullbackHom, pullbackVarValue]
      rw [this, ← map_mul, hui, map_one, sub_self]
      exact Ideal.zero_mem _
  have hT : ∀ (b : MvPolynomial (Option (Fin (n + 1))) v'.integer) (a : MvPolynomial (Fin 1) v'.integer),
      Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) a =
        ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (pullbackHom α ui)) b →
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
        (fun π : MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ => (π.comp (pullbackHom α ui)) b) a :=
    fun b a ha => Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (pullbackHom α ui b)) (Ideal.Quotient.eq.1 ha.symm)
  exact ⟨_, (Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionComp_of_completeSpace _ (idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀)) (fun π => π.comp (pullbackHom α ui))
    _ hT hJ).2 g b (pullbackHom α ui b) hb rfl⟩

end

end Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback
