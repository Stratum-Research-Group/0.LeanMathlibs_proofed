import Desingularization.LogResolution.ThickLocalUniformization.TaylorMapPoints
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution Desingularization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ClosureEvaluation

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

noncomputable def pullbackVars (α : Fin n → v'.integer) (ui : v'.integer) :
    Option (Fin (n + 1)) → MvPolynomial (Fin 1) v'.integer := fun o =>
  Option.elim o (C ui) (Fin.snoc (α := fun _ => MvPolynomial (Fin 1) v'.integer)
    (fun j => C (α j)) (X 0))

noncomputable def pullbackHom (α : Fin n → v'.integer) (ui : v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* MvPolynomial (Fin 1) v'.integer :=
  eval₂Hom C (pullbackVars α ui)

noncomputable def chartParams (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin n → v'.integer) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : Fin (n + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) t

theorem restrictPoint_eval (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (g : Fin n → v'.integer) (p : MvPolynomial (Fin n) v'.integer) :
    PushedBall.restrictPoint P v'.integer (eval g p) = eval₂ (PushedBall.restrictPoint P v'.integer) (fun i => PushedBall.restrictPoint P v'.integer (g i)) p := by
  change (PushedBall.restrictPoint P v'.integer) (eval₂ (RingHom.id _) g p) = _
  rw [eval₂_comp_left]; rfl

theorem evalPoint_comp_pullbackHom (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval α U₀ = 1)
    (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    (Desingularization.HenselianFunctions.evalPoint (PushedBall.restrictPoint P v'.integer) s).comp (pullbackHom α ui) =
      pointAway v' (rename Fin.castSucc U₀) P (chartParams P α (s 0)) := by
  have hev : eval₂ (PushedBall.restrictPoint P v'.integer) (chartParams P α (s 0)) (rename Fin.castSucc U₀) =
      PushedBall.restrictPoint P v'.integer (eval α U₀) := by
    rw [eval₂_rename, restrictPoint_eval]
    congr 1
    funext j
    simp [chartParams, PushedBall.restrictPoint]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · simp [pullbackHom, Desingularization.HenselianFunctions.evalPoint, pointAway_C, PushedBall.restrictPoint]
  · cases o with
    | none =>
      rw [pointAway_X_none, hev]
      have e := congrArg (PushedBall.restrictPoint P v'.integer) hui
      rw [map_mul, map_one] at e
      rw [← eq_inv_of_mul_eq_one_left e]
      simp [pullbackHom, pullbackVars, Desingularization.HenselianFunctions.evalPoint]
    | some i =>
      rw [pointAway_X_some]
      induction i using Fin.lastCases with
      | last => simp [pullbackHom, pullbackVars, Desingularization.HenselianFunctions.evalPoint, chartParams]
      | cast j => simp [pullbackHom, pullbackVars, Desingularization.HenselianFunctions.evalPoint, chartParams, PushedBall.restrictPoint]

theorem coe_eval_eq_eval_map (U₀ : MvPolynomial (Fin n) v'.integer) (α : Fin n → v'.integer) :
    ((eval α U₀ : v'.integer) : K) = eval (fun i => ((α i : v'.integer) : K)) (map v'.integer.subtype U₀) := by
  change v'.integer.subtype (eval₂ (RingHom.id _) _ U₀) = _
  rw [eval₂_comp_left, eval_map, RingHom.comp_id]
  rfl

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ}

theorem isAdmissible_chartParams (hv : ∀ f, v f = v' f) (U₀ : MvPolynomial (Fin n) v'.integer)
    (α : Fin n → v'.integer) (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f, ‖P f‖ = v f) {t : Desingularization.AbsorbingWords.RealHahnSeries κ} (ht : ‖t‖ ≤ 1) :
    IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (chartParams P α t) := by
  refine ⟨hP, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [chartParams] using ht
    | cast j =>
      simp only [chartParams, Fin.snoc_castSucc]
      rw [hP, hv]
      exact_mod_cast (α j).2
  · rw [evalAt_eq_eval₂, eval₂_rename]
    have : eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (chartParams P α t ∘ Fin.castSucc) (map v'.integer.subtype U₀) =
        P ((eval α U₀ : v'.integer) : K) := by
      rw [coe_eval_eq_eval_map]
      change _ = (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (RingHom.id _) _ _)
      rw [eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext i
      simp [chartParams]
    rw [this, hP, hv, hα]; simp

theorem pullbackHom_rename (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) :
    pullbackHom α ui (rename some (rename Fin.castSucc U₀)) = C (eval α U₀) := by
  rw [pullbackHom, coe_eval₂Hom, rename_rename, eval₂_rename]
  change _ = C (eval₂ (RingHom.id _) _ U₀)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext j
  simp [pullbackVars]

variable {U₀ : MvPolynomial (Fin n) v'.integer}

theorem rename_castSucc_map_subtype (U₀ : MvPolynomial (Fin n) v'.integer) :
    rename Fin.castSucc (map v'.integer.subtype U₀) = map v'.integer.subtype (rename Fin.castSucc U₀) :=
  (map_rename _ _ _).symm

theorem isGaussPoint_restrictPoint_baseParams_last (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) :
    Desingularization.HenselianFunctions.IsGaussPoint (PushedBall.restrictPoint B.P₀ v'.integer) (fun _ : Fin 1 => B.c₀ (Fin.last n)) := by
  refine ⟨fun _ => B.adm.norm_c _, fun p d => ?_⟩
  have := B.gauss.2 (rename (fun _ : Fin 1 => Fin.last n) (map v'.integer.subtype p))
    (d.mapDomain (fun _ : Fin 1 => Fin.last n))
  rw [coeff_rename_mapDomain _ (fun a b _ => Subsingleton.elim a b), coeff_map, eval₂_rename,
    eval₂_map] at this
  exact this

end

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
