import Desingularization.SemistableReduction.LevelSubgroups.OrbitCharpoly
import Desingularization.CompleteValuedFields.EvalTsum
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma exists_evalResidueFrame_eq_reduction (y : unitBall U) : ∃ Gb, evalResidueFrame U Gb = reduction U y := by
  classical
  obtain ⟨c, hcr, hcK, hcy⟩ := U.aff.2.2.2 y y.2.1
  have hy1 : ‖(y : P)‖ ≤ 1 := y.2.2
  have hT := hcr (1 / 2) (by norm_num)
  set F := hT.toFinset
  let G' : MvPolynomial (Fin U.M) (integers U) := ∑ I ∈ F, monomial I
    (⟨⟨MvPowerSeries.coeff I c, (hcK I).1⟩, mem_valuationSubring_iff_norm_le_one.2 ((hcK I).2.trans hy1)⟩ : integers U)
  refine ⟨map (IsLocalRing.residue _) G', ?_⟩
  rw [evalResidueFrame_map_residue, reduction_eq_reduction_iff]
  have hev : ((evalFrame U G' : unitBall U) : P) = ∑ I ∈ F, MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e := by
    simp only [G', map_sum, evalFrame, eval₂Hom_monomial, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    simp only [Finsupp.prod, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rfl
  have hmono : ∀ I : Fin U.M →₀ ℕ, ‖I.prod fun m e => U.x m ^ e‖ ≤ 1 := fun I =>
    norm_prod_pow_le_one U.x (norm_frame_le_one U) I
  by_cases hs : Summable fun I : Fin U.M →₀ ℕ => MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e
  · have hsplit := hs.sum_add_tsum_compl (s := F)
    rw [hev, ← norm_neg, neg_sub]
    have e : (y : P) = Desingularization.NonarchimedeanAnalysis.evalTsum U.x c := hcy.symm
    rw [e, Desingularization.NonarchimedeanAnalysis.evalTsum, ← hsplit, add_sub_cancel_left]
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (C := 1 / 2) (by norm_num) fun I => ?_)
      (by norm_num)
    have hI : (I : Fin U.M →₀ ℕ) ∉ F := I.2
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff (I : Fin U.M →₀ ℕ) c‖ * ‖(I : Fin U.M →₀ ℕ).prod fun m e => U.x m ^ e‖
        ≤ ‖MvPowerSeries.coeff (I : Fin U.M →₀ ℕ) c‖ * 1 :=
          mul_le_mul_of_nonneg_left (hmono I) (norm_nonneg _)
      _ ≤ 1 / 2 := by rw [mul_one]; exact hI.le
  · have hy0 : (y : P) = 0 := by rw [← hcy, Desingularization.NonarchimedeanAnalysis.evalTsum, tsum_eq_zero_of_not_summable hs]
    rw [hy0, sub_zero, hev]
    refine norm_sum_lt_of_forall_lt_of_pos _ _ one_pos fun I hI => ?_
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff I c‖ * ‖I.prod fun m e => U.x m ^ e‖ ≤ ‖MvPowerSeries.coeff I c‖ * 1 :=
          mul_le_mul_of_nonneg_left (hmono I) (norm_nonneg _)
      _ < 1 := by
          rw [mul_one]
          exact lt_of_le_of_lt ((hcK I).2.trans (le_of_eq (by rw [hy0, norm_zero]))) one_pos

variable (E : Subgroup (U.AA ≃+* U.AA))
  (hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U E ∧ reduction U y = residueFieldToResidueRing U r)

def invariantReductions : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) where
  carrier := {Gb | ∃ y : unitBall U, (y : P) ∈ invariantSubring U E ∧ reduction U y = evalResidueFrame U Gb}
  mul_mem' {a b} ha hb := by
    obtain ⟨y, hy, hya⟩ := ha; obtain ⟨z, hz, hzb⟩ := hb
    exact ⟨y * z, (invariantSubring U E).mul_mem hy hz, by rw [map_mul, map_mul, hya, hzb]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨y, hy, hya⟩ := ha; obtain ⟨z, hz, hzb⟩ := hb
    exact ⟨y + z, (invariantSubring U E).add_mem hy hz, by rw [map_add, map_add, hya, hzb]⟩
  algebraMap_mem' r := by
    obtain ⟨y, hy, hyr⟩ := hι r
    refine ⟨y, hy, ?_⟩
    rw [hyr, MvPolynomial.algebraMap_eq]
    simp [evalResidueFrame]

lemma mem_invariantReductions_iff_exists_unitBall {Gb} : Gb ∈ invariantReductions U E hι ↔ ∃ y : unitBall U, (y : P) ∈ invariantSubring U E ∧ reduction U y = evalResidueFrame U Gb := Iff.rfl

lemma mem_invariantReductions_iff_exists_norm_sub_lt_one (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) : Gb ∈ invariantReductions U E hι ↔
    ∃ G : MvPolynomial (Fin U.M) U.K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
      ∃ y ∈ invariantSubring U E, ‖evalCoeffField U.K' U.x G - y‖ < 1 := by
  rw [mem_invariantReductions_iff_exists_unitBall]
  constructor
  · rintro ⟨y, hy, hya⟩
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
    refine ⟨_, hasReduction_map_subtype U G', y, hy, ?_⟩
    rw [evalResidueFrame_map_residue, eq_comm, reduction_eq_reduction_iff, coe_evalFrame] at hya
    exact hya
  · rintro ⟨G, hG, y, hy, hlt⟩
    obtain ⟨G', rfl, rfl⟩ := exists_integers_lift_of_hasReduction U G Gb hG
    rw [← coe_evalFrame] at hlt
    have hev1 : ‖((evalFrame U G' : unitBall U) : P)‖ ≤ 1 := (evalFrame U G').2.2
    have hy1 : ‖y‖ ≤ 1 := by
      have e : y = (evalFrame U G' : P) + -((evalFrame U G' : P) - y) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hev1 (by rw [norm_neg]; exact hlt.le))
    refine ⟨⟨y, hy.1, hy1⟩, hy, ?_⟩
    rw [evalResidueFrame_map_residue, eq_comm, reduction_eq_reduction_iff]
    exact hlt

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
