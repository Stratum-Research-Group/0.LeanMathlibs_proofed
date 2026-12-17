import Desingularization.SemistableReduction.EquivariantFamilies.HenselSolutionJacobian
import Desingularization.SemistableReduction.EquivariantFamilies.RealizationByPointActions
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.LetterComposition
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem norm_restrictPoint_le_one {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) (r : v.integer) : ‖restrictPoint P v.integer r‖ ≤ 1 := by
  have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le r.2
  exact this

theorem isAdmissible_evalPoint_of_isPointOverValuation {e : ℕ} {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {s : Fin e → F} (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) :=
  Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs

theorem isPointOverValuation_of_norm_eq {P Q : K →ₐ[k] F} (hP : IsPointOverValuation v P) (h : ∀ f, ‖Q f‖ = ‖P f‖) : IsPointOverValuation v Q :=
  fun f => by rw [← hP f]; exact NNReal.eq (by simpa using h f)

theorem isPointOverValuation_of_sameGraded {P Q : K →ₐ[k] F} (hP : IsPointOverValuation v P) (h : Desingularization.AbsorbingWords.SameGraded P Q) : IsPointOverValuation v Q :=
  isPointOverValuation_of_norm_eq hP h.norm_eq

theorem act_comp_isometry_eq_comp_act [CompleteSpace F] {e : ℕ} (ℓ : HenselianPointAction k v F e) (g : F ≃ₐ[k] F)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (P : K →ₐ[k] F) (s : Fin e → F) (hP : IsPointOverValuation v P)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    ℓ.act ((g : F →ₐ[k] F).comp P) (fun i => g (s i)) = (g : F →ₐ[k] F).comp (ℓ.act P s) := by
  ext f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, gf, hgf, hact⟩ := ℓ.hf f hf
  have hP' : IsPointOverValuation v ((g : F →ₐ[k] F).comp P) :=
    isPointOverValuation_of_norm_eq hP fun f => by simp [hg]
  have hs' : ∀ i, ‖g (s i)‖ ≤ 1 := fun i => by rw [hg]; exact hs i
  rw [hact _ _ hP' hs', AlgHom.comp_apply, AlgHom.comp_apply, hact P s hP hs]
  let σ : F →+* F := ((g : F →ₐ[k] F) : F →+* F)
  have hσ : ∀ z, ‖σ z‖ = ‖z‖ := fun z => hg z
  have hpt : Desingularization.HenselianFunctions.evalPoint (restrictPoint ((g : F →ₐ[k] F).comp P) v.integer) (fun i => g (s i)) =
      σ.comp (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
    ext <;> simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, σ]
  rw [hpt, isHenselianFunctionWithResidue_apply_comp_isometry hgf σ hσ _ (isAdmissible_evalPoint_of_isPointOverValuation hP hs), map_mul]
  rfl

theorem norm_act_sub_act_le [CompleteSpace F] {e : ℕ} (ℓ : HenselianPointAction k v F e) (θ : ℝ) (P Q : K →ₐ[k] F)
    (s s' : Fin e → F) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hP : IsPointOverValuation v P)
    (hQP : ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ ≤ θ)
    (f : K) : ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, gf, hgf, hact⟩ := ℓ.hf f hf
  have hQ : IsPointOverValuation v Q := isPointOverValuation_of_norm_eq hP fun f => Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_le_mul hθ1 (hQP f)
  have hs'b : ∀ i, ‖s' i‖ ≤ 1 := fun i => by
    have e : s' i = (s' i - s i) + s i := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hs' i).trans hθ1.le) (hs i))
  rw [hact Q s' hQ hs'b, hact P s hP hs]
  have hd : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s' a - Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s a‖ ≤ θ := fun a => by
    simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom]
    refine norm_eval₂_sub_le (restrictPoint P v.integer) (restrictPoint Q v.integer) (norm_restrictPoint_le_one hP) s s' hs hs'b (fun r => ?_) hs' a
    refine (hQP r).trans ?_
    exact mul_le_of_le_one_right hθ0 (norm_restrictPoint_le_one hP r)
  have hgl := norm_sub_le_of_isHenselianFunctionWithResidue hgf _ _ (isAdmissible_evalPoint_of_isPointOverValuation hP hs) (isAdmissible_evalPoint_of_isPointOverValuation hQ hs'b) hθ0 hθ1 hd
  have hb := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hgf _ (isAdmissible_evalPoint_of_isPointOverValuation hQ hs'b)).2
  have e : Q f * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') - P f * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) =
      (Q f - P f) * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') +
        P f * (gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') - gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hQP f)
  · rw [norm_mul, mul_comm θ]; exact mul_le_mul_of_nonneg_left hgl (norm_nonneg _)

end Desingularization.SemistableReduction.EquivariantActions.LetterComposition
