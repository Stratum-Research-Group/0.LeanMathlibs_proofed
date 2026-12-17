import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthogonalBestApproximation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma orthogonal_one : ∀ c : Fin 1 → P, (∀ i, c i ∈ U.K') → ∀ i,
    ‖c i‖ ≤ ‖∑ i, c i * ((fun _ => (1 : U.AA)) i : P)‖ := by
  intro c _ i
  rw [Fin.sum_univ_one, Subring.coe_one, mul_one, Subsingleton.elim i 0]

theorem norm_jacobian_integral (c : U.O) : ‖U.jO c‖ = supNorm (c : series j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp) (orthogonal_one U) (fun _ => c)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h
  exact le_antisymm ((h _ (SeriesComposition.supNorm_nonneg _)).2 fun _ => le_rfl)
    ((h _ (norm_nonneg _)).1 le_rfl 0)

lemma valuation_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
  exact ⟨x, U.le₁ hx, hxr⟩

lemma supNorm_taylor (g : U.K') : supNorm (U.taylorExpansion g : series j P) = ‖(g : P)‖ := by
  apply le_antisymm
  · exact SeriesComposition.supNorm_le (norm_nonneg _) fun I => U.taylorExpansion_le g I
  · have := SeriesComposition.norm_coeff_le_supNorm ((U.O_eq _).1 (U.taylorExpansion g).2) 0
    rwa [coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff] at this

def inclusion (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

theorem norm_jacobian (y : U.AA) : ‖U.jA y‖ = ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [hy, norm_zero, this, map_zero, norm_zero]
  obtain ⟨a, haK, ha⟩ := valuation_eq U ‖(y : P)‖ (norm_nonneg _)
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; exact hy (norm_eq_zero.1 ha.symm)
  set m : U.AA := ⟨a⁻¹ * y, U.AA.mul_mem (U.aff.2.2.1 (U.K'.inv_mem haK)) y.2⟩
  have hm1 : ‖(m : P)‖ = 1 := by
    show ‖a⁻¹ * (y : P)‖ = 1
    rw [norm_mul, norm_inv, ha, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hym : y = inclusion U ⟨a, haK⟩ * m := by
    apply Subtype.ext
    show (y : P) = a * (a⁻¹ * y)
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have horth : ∀ c : Fin 1 → P, (∀ i, c i ∈ U.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * ((fun _ => m) i : P)‖ := by
    intro c _ i
    rw [Fin.sum_univ_one, norm_mul, hm1, mul_one, Subsingleton.elim i 0]
  have h := U.orthO 1 (fun _ => m) (fun _ => hm1.le) horth (fun _ => U.taylorExpansion ⟨a, haK⟩)
  simp only [Fin.sum_univ_one] at h
  rw [supNorm_taylor] at h
  have e : U.jA y = U.jO (U.taylorExpansion ⟨a, haK⟩) * U.jA m := by
    rw [hym, map_mul]; congr 1; exact U.compat _
  rw [e, ← ha]
  exact le_antisymm ((h _ (norm_nonneg _)).2 fun _ => le_rfl) ((h _ (norm_nonneg _)).1 le_rfl 0)

noncomputable def evalZero [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) : U.O →+* P where
  toFun f := evalAt e (f : series j P)
  map_one' := SeriesComposition.eval_one e
  map_mul' f g := SeriesComposition.eval_mul he ((U.O_eq _).1 f.2) ((U.O_eq _).1 g.2)
  map_zero' := SeriesComposition.eval_zero e
  map_add' f g := SeriesComposition.eval_add he ((U.O_eq _).1 f.2) ((U.O_eq _).1 g.2)

lemma evalZero_apply [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) (f : U.O) :
    evalZero U e he f = evalAt e (f : series j P) := rfl

lemma norm_evalZero_le [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) :
    IsContracting (O := U.O) (evalZero U e he) :=
  ⟨fun f => SeriesComposition.norm_eval_le (fun m => (he m).le) _ ((U.O_eq _).1 f.2), fun b => by
    rw [evalZero_apply, Subalgebra.coe_algebraMap, SeriesComposition.algebraMap_powerSeries, SeriesComposition.eval_C]⟩

lemma evalZero_X [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) (l : Fin j) :
    evalZero U e he ⟨X l, (U.O_eq _).2 (SeriesComposition.hasBoundedCoeffs_X l)⟩ = e l := SeriesComposition.eval_X e l
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
