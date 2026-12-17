import Desingularization.LogResolution.AdditivePolynomials.BestApproximation
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma norm_coeff_le_norm_sum_mul_one : ∀ c : Fin 1 → P, (∀ i, c i ∈ U.K') → ∀ i,
    ‖c i‖ ≤ ‖∑ i, c i * ((fun _ => (1 : U.AA)) i : P)‖ := by
  intro c _ i
  rw [Fin.sum_univ_one, Subring.coe_one, mul_one, Subsingleton.elim i 0]

theorem norm_ofBoundedSeries (c : U.O) : ‖U.jO c‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp) (norm_coeff_le_norm_sum_mul_one U) (fun _ => c)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h
  exact le_antisymm ((h _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun _ => le_rfl)
    ((h _ (norm_nonneg _)).1 le_rfl 0)

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
  exact ⟨x, U.le₁ hx, hxr⟩

lemma supNorm_taylor (g : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (U.taylor g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(g : P)‖ := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => U.norm_coeff_taylor_le g I
  · have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ((U.O_eq _).1 (U.taylor g).2) 0
    rwa [coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor] at this

def ofSubfield (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

theorem norm_ofAdjoinRange (y : U.AA) : ‖U.jA y‖ = ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [hy, norm_zero, this, map_zero, norm_zero]
  obtain ⟨a, haK, ha⟩ := exists_mem_coeffField_norm_eq U ‖(y : P)‖ (norm_nonneg _)
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; exact hy (norm_eq_zero.1 ha.symm)
  set m : U.AA := ⟨a⁻¹ * y, U.AA.mul_mem (U.aff.2.2.1 (U.K'.inv_mem haK)) y.2⟩
  have hm1 : ‖(m : P)‖ = 1 := by
    show ‖a⁻¹ * (y : P)‖ = 1
    rw [norm_mul, norm_inv, ha, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hym : y = ofSubfield U ⟨a, haK⟩ * m := by
    apply Subtype.ext
    show (y : P) = a * (a⁻¹ * y)
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have horth : ∀ c : Fin 1 → P, (∀ i, c i ∈ U.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * ((fun _ => m) i : P)‖ := by
    intro c _ i
    rw [Fin.sum_univ_one, norm_mul, hm1, mul_one, Subsingleton.elim i 0]
  have h := U.orthO 1 (fun _ => m) (fun _ => hm1.le) horth (fun _ => U.taylor ⟨a, haK⟩)
  simp only [Fin.sum_univ_one] at h
  rw [supNorm_taylor] at h
  have e : U.jA y = U.jO (U.taylor ⟨a, haK⟩) * U.jA m := by
    rw [hym, map_mul]; congr 1; exact U.compat _
  rw [e, ← ha]
  exact le_antisymm ((h _ (norm_nonneg _)).2 fun _ => le_rfl) ((h _ (norm_nonneg _)).1 le_rfl 0)

noncomputable def evalBounded [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) : U.O →+* P where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum e (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  map_one' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one e
  map_mul' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he ((U.O_eq _).1 f.2) ((U.O_eq _).1 g.2)
  map_zero' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero e
  map_add' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he ((U.O_eq _).1 f.2) ((U.O_eq _).1 g.2)

lemma evalBounded_apply [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) (f : U.O) :
    evalBounded U e he f = Desingularization.NonarchimedeanAnalysis.evalTsum e (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

lemma isContractive_evalBounded [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) :
    IsContractive (O := U.O) (evalBounded U e he) :=
  ⟨fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (he m).le) _ ((U.O_eq _).1 f.2), fun b => by
    rw [evalBounded_apply, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]⟩

lemma evalBounded_X [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) (l : Fin j) :
    evalBounded U e he ⟨X l, (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ = e l := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X e l
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
