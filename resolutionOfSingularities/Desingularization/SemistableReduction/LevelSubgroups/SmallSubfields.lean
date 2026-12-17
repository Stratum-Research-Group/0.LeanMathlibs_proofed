import Desingularization.SemistableReduction.LevelSubgroups.FrameOfOrthonormalFamily
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

structure IsSmallSubfield (A : Subfield P) : Prop where
  K'A : S.K' ≤ A
  exA : ∀ h I, coeff I (S.ex h) ∈ A
  small : max #(residueSubfield A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)

noncomputable def frameRow {D : ℕ} (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P) (t : Fin D) :
    MvPowerSeries (Fin m) P := ∑ l, A t l • S.ex (h' l)

lemma isRestricted_frameRow {D : ℕ} (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P) (t : Fin D) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (S.frameRow h' A t) := S.isRestricted_sum_smul_expansion _ _

variable [CompleteSpace P]

lemma sum_smul_expansion_eq_zero {A : Subfield P} (hA : S.IsSmallSubfield A) {ι : Type*} [Fintype ι] (c : ι → P)
    (hc : ∀ s, c s ∈ S.K') (h : ι → M) (h0 : ∑ s, c s * η (h s) = 0) : ∑ s, c s • S.ex (h s) = 0 := by
  set e := Fintype.equivFin ι
  have h1 := S.sum_smul_expansion_eq_zero_of_card_lt hA.K'A hA.exA hA.small (fun s => c (e.symm s)) (fun s => hc _)
    (fun s => h (e.symm s)) (by rw [← h0]; exact e.symm.sum_comp (fun s => c s * η (h s)))
  rw [← h1]
  exact (e.symm.sum_comp (fun s => c s • S.ex (h s))).symm

lemma expansion_eq_sum_smul_frameRow {A : Subfield P} (hA : S.IsSmallSubfield A) {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P)
    (hAm : ∀ a l, Am a l ∈ S.K') (g : M) (α : Fin D → P) (hα : ∀ t, α t ∈ S.K')
    (hg : η g = ∑ t, α t * ∑ l, Am t l * η (h' l)) : S.ex g = ∑ t, α t • S.frameRow h' Am t := by
  classical
  have h0 := S.sum_smul_expansion_eq_zero hA (ι := Option (Fin D × Fin D))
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
  simp only [frameRow, Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib] at h0 ⊢
  exact eq_of_add_neg_eq_zero h0 |>.trans rfl

lemma norm_le_supNorm_sum_smul_frameRow {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P) (hAm : ∀ a l, Am a l ∈ S.K')
    (hx : IsOrthonormal S.K' (fun t => ∑ l, Am t l * η (h' l))) (q : Fin D → P) (t : Fin D) :
    ‖q t‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ t, q t • S.frameRow h' Am t) :=
  S.norm_le_supNorm_of_isOrthogonal D h' Am hAm (fun y hy a => hx.2 y hy a) q t

lemma supNorm_sum_smul_frameRow_le {A : Subfield P} (hA : S.IsSmallSubfield A) {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P)
    (hAm : ∀ a l, Am a l ∈ S.K') (hx : IsOrthonormal S.K' (fun t => ∑ l, Am t l * η (h' l))) (q : Fin D → P)
    {C : ℝ} (hC0 : 0 ≤ C) (hq : ∀ t, ‖q t‖ ≤ C) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ t, q t • S.frameRow h' Am t) ≤ C := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC0 fun I => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 fun t _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul]
  have h1 : ‖coeff I (S.frameRow h' Am t)‖ ≤ 1 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted (S.isRestricted_frameRow h' Am t)) I
    refine this.trans ?_
    rw [frameRow, S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ (fun l => hAm t l)]
    exact hx.1 t
  nlinarith [norm_nonneg (q t), norm_nonneg (coeff I (S.frameRow h' Am t)), hq t]

lemma sum_smul_expansion_eq_sum_smul_frameRow {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (h : Fin r → M) {D : ℕ} (h' : Fin D → M)
    (Am : Matrix (Fin D) (Fin D) P) (hAm : ∀ a l, Am a l ∈ S.K') (α : Fin r → Fin D → P)
    (hα : ∀ s t, α s t ∈ S.K') (hg : ∀ s, η (h s) = ∑ t, α s t * ∑ l, Am t l * η (h' l)) (p : Fin r → P) :
    ∑ s, p s • S.ex (h s) = ∑ t, (∑ s, p s * α s t) • S.frameRow h' Am t := by
  simp_rw [fun s => S.expansion_eq_sum_smul_frameRow hA h' Am hAm (h s) (α s) (hα s) (hg s), Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
