import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PointWithInverse
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionOverconvergence
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  {v' : Valuation K ℝ≥0} {n : ℕ}

variable (k v') in
noncomputable def groundIntegers : Subring k := (v'.comap (algebraMap k K)).integer

theorem mem_groundIntegers {a : k} : a ∈ groundIntegers k v' ↔ v' (algebraMap k K a) ≤ 1 := Iff.rfl

def groundToIntegers (a : groundIntegers k v') : v'.integer := ⟨algebraMap k K a, a.2⟩

noncomputable def pullbackVars (α : Fin n → groundIntegers k v') (ui : v'.integer) :
    Option (Fin (n + 1)) → MvPolynomial (Fin 1) v'.integer := fun o =>
  Option.elim o (C ui) (Fin.snoc (α := fun _ => MvPolynomial (Fin 1) v'.integer)
    (fun j => C (groundToIntegers (α j))) (X 0))

noncomputable def pullbackHom (α : Fin n → groundIntegers k v') (ui : v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* MvPolynomial (Fin 1) v'.integer :=
  eval₂Hom C (pullbackVars α ui)

noncomputable def paramPoint (α : Fin n → k) (t : RealHahnSeriesField κ) : Fin (n + 1) → RealHahnSeriesField κ :=
  Fin.snoc (α := fun _ => RealHahnSeriesField κ) (fun i => algebraMap k (RealHahnSeriesField κ) (α i)) t

theorem restrictPoint_eval (P : K →ₐ[k] RealHahnSeriesField κ) (g : Fin n → v'.integer) (p : MvPolynomial (Fin n) v'.integer) :
    ValuationAtlases.restrictPoint P v'.integer (eval g p) = eval₂ (ValuationAtlases.restrictPoint P v'.integer) (fun i => ValuationAtlases.restrictPoint P v'.integer (g i)) p := by
  change (ValuationAtlases.restrictPoint P v'.integer) (eval₂ (RingHom.id _) g p) = _
  rw [eval₂_comp_left]; rfl

theorem restrictPoint_groundToIntegers (P : K →ₐ[k] RealHahnSeriesField κ) (a : groundIntegers k v') :
    ValuationAtlases.restrictPoint P v'.integer (groundToIntegers a) = algebraMap k (RealHahnSeriesField κ) a := by
  simp [ValuationAtlases.restrictPoint, groundToIntegers]

theorem evalPoint_comp_pullbackHom (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1)
    (P : K →ₐ[k] RealHahnSeriesField κ) (s : Fin 1 → RealHahnSeriesField κ) :
    (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint P v'.integer) s).comp (pullbackHom α ui) =
      pointWithInverse v' (rename Fin.castSucc U₀) P (paramPoint (fun i => (α i : k)) (s 0)) := by
  have hev : eval₂ (ValuationAtlases.restrictPoint P v'.integer) (paramPoint (fun i => (α i : k)) (s 0)) (rename Fin.castSucc U₀) =
      ValuationAtlases.restrictPoint P v'.integer (eval (fun j => groundToIntegers (α j)) U₀) := by
    rw [eval₂_rename, restrictPoint_eval]
    congr 1
    funext j
    simp [paramPoint, restrictPoint_groundToIntegers]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · simp [pullbackHom, ValuationAtlases.evalPoint, pointWithInverse_C, ValuationAtlases.restrictPoint]
  · cases o with
    | none =>
      rw [pointWithInverse_X_none, hev]
      have e := congrArg (ValuationAtlases.restrictPoint P v'.integer) hui
      rw [map_mul, map_one] at e
      rw [← eq_inv_of_mul_eq_one_left e]
      simp [pullbackHom, pullbackVars, ValuationAtlases.evalPoint]
    | some i =>
      rw [pointWithInverse_X_some]
      induction i using Fin.lastCases with
      | last => simp [pullbackHom, pullbackVars, ValuationAtlases.evalPoint, paramPoint]
      | cast j => simp [pullbackHom, pullbackVars, ValuationAtlases.evalPoint, paramPoint, restrictPoint_groundToIntegers]

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ}

theorem norm_algebraMap_groundIntegers_le_one (hv : ∀ f, v f = v' f) {P : K →ₐ[k] RealHahnSeriesField κ} (hP : ∀ f, ‖P f‖ = v f) (a : groundIntegers k v') :
    ‖algebraMap k (RealHahnSeriesField κ) a‖ ≤ 1 := by
  rw [← P.commutes, hP, hv]
  exact_mod_cast a.2

theorem isAdmissible_paramPoint (hv : ∀ f, v f = v' f) (U₀ : MvPolynomial (Fin n) v'.integer) (α : Fin n → groundIntegers k v')
    (hα : v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1)
    {P : K →ₐ[k] RealHahnSeriesField κ} (hP : ∀ f, ‖P f‖ = v f) {t : RealHahnSeriesField κ} (ht : ‖t‖ ≤ 1) :
    IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (paramPoint (fun i => (α i : k)) t) := by
  refine ⟨hP, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [paramPoint] using ht
    | cast j => simpa [paramPoint] using norm_algebraMap_groundIntegers_le_one hv hP (α j)
  · rw [evalAt_apply, eval₂_rename]
    have : eval₂ (P : K →+* RealHahnSeriesField κ) (paramPoint (fun i => (α i : k)) t ∘ Fin.castSucc) (map v'.integer.subtype U₀) =
        P (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) := by
      change _ = (P : K →+* RealHahnSeriesField κ) (eval₂ (RingHom.id _) _ _)
      rw [eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext i
      simp [paramPoint]
    rw [this, hP, hv, hα]; simp

theorem pullbackHom_rename (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) :
    pullbackHom α ui (rename some (rename Fin.castSucc U₀)) = C (eval (fun j => groundToIntegers (α j)) U₀) := by
  rw [pullbackHom, coe_eval₂Hom, rename_rename, eval₂_rename]
  change _ = C (eval₂ (RingHom.id _) _ U₀)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext j
  simp [pullbackVars]

theorem isHenselianFunction_comp_pullbackHom (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* RealHahnSeriesField κ) → RealHahnSeriesField κ}
    (hg : ValuationAtlases.IsHenselianFunction (denominatorIdeal v' (rename Fin.castSucc U₀)) g) :
    ValuationAtlases.IsHenselianFunction (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) (fun π => g (π.comp (pullbackHom α ui))) := by
  obtain ⟨b, hb⟩ := hg
  have hJ : ∀ b ∈ denominatorIdeal v' (rename Fin.castSucc U₀),
      ((Ideal.Quotient.mk (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)).comp (pullbackHom α ui)) b = 0 := by
    intro b hb
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    revert b
    change denominatorIdeal v' (rename Fin.castSucc U₀) ≤ (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1).comap (pullbackHom α ui)
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show pullbackHom α ui (C r) ∈ ValuationAtlases.extendedMaximalIdeal v' v'.integer 1
      rw [pullbackHom, coe_eval₂Hom, eval₂_C]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    · show pullbackHom α ui (X none * rename some (rename Fin.castSucc U₀) - 1) ∈ ValuationAtlases.extendedMaximalIdeal v' v'.integer 1
      rw [map_sub, map_mul, pullbackHom_rename, map_one]
      have : pullbackHom α ui (X none) = C ui := by simp [pullbackHom, pullbackVars]
      rw [this, ← map_mul, hui, map_one, sub_self]
      exact Ideal.zero_mem _
  have hT : ∀ (b : MvPolynomial (Option (Fin (n + 1))) v'.integer) (a : MvPolynomial (Fin 1) v'.integer),
      Ideal.Quotient.mk (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) a =
        ((Ideal.Quotient.mk (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)).comp (pullbackHom α ui)) b →
      ValuationAtlases.IsHenselianFunctionWithResidue (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)
        (fun π : MvPolynomial (Fin 1) v'.integer →+* RealHahnSeriesField κ => (π.comp (pullbackHom α ui)) b) a :=
    fun b a ha => ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply (pullbackHom α ui b)) (Ideal.Quotient.eq.1 ha.symm)
  exact ⟨_, (ValuationAtlases.IsHenselianFunction.henselianFunctionComp _ (denominatorIdeal v' (rename Fin.castSucc U₀)) (fun π => π.comp (pullbackHom α ui))
    _ hT hJ).2 g b (pullbackHom α ui b) hb rfl⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint
