import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthogonalIndependence
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

structure Smallness (A : Subfield P) : Prop where
  K'A : S.K' ≤ A
  exA : ∀ h I, coeff I (S.ex h) ∈ A
  small : max #(residueFieldMap A) ℵ₀ < #(residue P)

noncomputable def etaleMap {D : ℕ} (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P) (t : Fin D) :
    MvPowerSeries (Fin m) P := ∑ l, A t l • S.ex (h' l)

lemma isRestriction {D : ℕ} (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P) (t : Fin D) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (S.etaleMap h' A t) := S.isRestricted_linear _ _

variable [CompleteSpace P]

lemma linear_eq_zero_of_spec {A : Subfield P} (hA : S.Smallness A) {ι : Type*} [Fintype ι] (c : ι → P)
    (hc : ∀ s, c s ∈ S.K') (h : ι → M) (h0 : ∑ s, c s * η (h s) = 0) : ∑ s, c s • S.ex (h s) = 0 := by
  set e := Fintype.equivFin ι
  have h1 := S.linear_eq_zero hA.K'A hA.exA hA.small (fun s => c (e.symm s)) (fun s => hc _)
    (fun s => h (e.symm s)) (by rw [← h0]; exact e.symm.sum_comp (fun s => c s * η (h s)))
  rw [← h1]; exact (e.symm.sum_comp (fun s => c s • S.ex (h s))).symm

lemma exists_of_mem_span {A : Subfield P} (hA : S.Smallness A) {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P)
    (hAm : ∀ a l, Am a l ∈ S.K') (g : M) (α : Fin D → P) (hα : ∀ t, α t ∈ S.K')
    (hg : η g = ∑ t, α t * ∑ l, Am t l * η (h' l)) : S.ex g = ∑ t, α t • S.etaleMap h' Am t := by
  classical
  have h0 := S.linear_eq_zero_of_spec hA (ι := Option (Fin D × Fin D))
    (fun o => o.elim 1 fun p => -(α p.1 * Am p.1 p.2)) (fun o => by
      cases o with
      | none => exact S.K'.one_mem
      | some p => exact S.K'.neg_mem (S.K'.mul_mem (hα _) (hAm _ _)))
    (fun o => o.elim g fun p => h' p.2) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, one_mul]
      rw [hg, Fintype.sum_prod_type]
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
      exact add_neg_cancel _)
  rw [Fintype.sum_option] at h0
  simp only [Option.elim, one_smul] at h0
  rw [Fintype.sum_prod_type] at h0
  simp only [etaleMap, Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib] at h0 ⊢
  exact eq_of_add_neg_eq_zero h0 |>.trans rfl

lemma lower_bound {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P) (hAm : ∀ a l, Am a l ∈ S.K')
    (hx : IsOrthogonal S.K' (fun t => ∑ l, Am t l * η (h' l))) (q : Fin D → P) (t : Fin D) :
    ‖q t‖ ≤ supNorm (∑ t, q t • S.etaleMap h' Am t) :=
  S.isPullback D h' Am hAm (fun y hy a => hx.2 y hy a) q t

lemma upper_bound {A : Subfield P} (hA : S.Smallness A) {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P)
    (hAm : ∀ a l, Am a l ∈ S.K') (hx : IsOrthogonal S.K' (fun t => ∑ l, Am t l * η (h' l))) (q : Fin D → P)
    {C : ℝ} (hC0 : 0 ≤ C) (hq : ∀ t, ‖q t‖ ≤ C) : supNorm (∑ t, q t • S.etaleMap h' Am t) ≤ C := by
  refine supNorm_le hC0 fun I => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 fun t _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul]
  have h1 : ‖coeff I (S.etaleMap h' Am t)‖ ≤ 1 := by
    have := norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (S.isRestriction h' Am t)) I
    refine this.trans ?_
    rw [etaleMap, S.supNorm_linear_eq hA.K'A hA.exA hA.small _ (fun l => hAm t l)]
    exact hx.1 t
  nlinarith [norm_nonneg (q t), norm_nonneg (coeff I (S.etaleMap h' Am t)), hq t]

lemma combination_spec {A : Subfield P} (hA : S.Smallness A) {r : ℕ} (h : Fin r → M) {D : ℕ} (h' : Fin D → M)
    (Am : Matrix (Fin D) (Fin D) P) (hAm : ∀ a l, Am a l ∈ S.K') (α : Fin r → Fin D → P)
    (hα : ∀ s t, α s t ∈ S.K') (hg : ∀ s, η (h s) = ∑ t, α s t * ∑ l, Am t l * η (h' l)) (p : Fin r → P) :
    ∑ s, p s • S.ex (h s) = ∑ t, (∑ s, p s * α s t) • S.etaleMap h' Am t := by
  simp_rw [fun s => S.exists_of_mem_span hA h' Am hAm (h s) (α s) (hα s) (hg s), Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
