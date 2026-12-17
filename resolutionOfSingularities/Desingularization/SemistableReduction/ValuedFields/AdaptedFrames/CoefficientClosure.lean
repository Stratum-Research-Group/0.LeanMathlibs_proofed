import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionCharpoly
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesEvaluation
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma residue_mem_range (y : residueSeriesRing U) : ∃ Gb, residueOfElement U Gb = reduction U y := by
  classical
  obtain ⟨c, hcr, hcK, hcy⟩ := U.aff.2.2.2 y y.2.1
  have hy1 : ‖(y : P)‖ ≤ 1 := y.2.2
  have hT := hcr (1 / 2) (by norm_num)
  set F := hT.toFinset
  let G' : MvPolynomial (Fin U.M) (integralStalk U) := ∑ I ∈ F, MvPolynomial.monomial I
    (⟨⟨MvPowerSeries.coeff I c, (hcK I).1⟩, mem_representatives.2 ((hcK I).2.trans hy1)⟩ : integralStalk U)
  refine ⟨map (IsLocalRing.residue _) G', ?_⟩
  rw [map_residueElement, residue_eq_iff]
  have hev : ((seriesEvaluation U G' : residueSeriesRing U) : P) = ∑ I ∈ F, MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e := by
    simp only [G', map_sum, seriesEvaluation, eval₂Hom_monomial, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    simp only [Finsupp.prod, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rfl
  have hmono : ∀ I : Fin U.M →₀ ℕ, ‖I.prod fun m e => U.x m ^ e‖ ≤ 1 := fun I =>
    norm_le_of_le U.x (X_le U) I
  by_cases hs : Summable fun I : Fin U.M →₀ ℕ => MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e
  · have hsplit := hs.sum_add_tsum_compl (s := F)
    rw [hev, ← norm_neg, neg_sub]
    have e : (y : P) = evalAt U.x c := hcy.symm
    rw [e, evalAt, ← hsplit, add_sub_cancel_left]
    refine lt_of_le_of_lt (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.norm_tsum_le_of_le (C := 1 / 2) (by norm_num) fun I => ?_)
      (by norm_num)
    have hI : (I : Fin U.M →₀ ℕ) ∉ F := I.2
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff (I : Fin U.M →₀ ℕ) c‖ * ‖(I : Fin U.M →₀ ℕ).prod fun m e => U.x m ^ e‖
        ≤ ‖MvPowerSeries.coeff (I : Fin U.M →₀ ℕ) c‖ * 1 :=
          mul_le_mul_of_nonneg_left (hmono I) (norm_nonneg _)
      _ ≤ 1 / 2 := by rw [mul_one]; exact hI.le
  · have hy0 : (y : P) = 0 := by rw [← hcy, evalAt, tsum_eq_zero_of_not_summable hs]
    rw [hy0, sub_zero, hev]
    refine norm_sum_lt _ _ one_pos fun I hI => ?_
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff I c‖ * ‖I.prod fun m e => U.x m ^ e‖ ≤ ‖MvPowerSeries.coeff I c‖ * 1 :=
          mul_le_mul_of_nonneg_left (hmono I) (norm_nonneg _)
      _ < 1 := by
          rw [mul_one]
          exact lt_of_le_of_lt ((hcK I).2.trans (le_of_eq (by rw [hy0, norm_zero]))) one_pos

variable (E : Subgroup (U.AA ≃+* U.AA))
  (hι : ∀ r : residue U.K', ∃ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U E ∧ reduction U y = residueFieldInclusion U r)

def extensionCoefficientBound : Subalgebra (residue U.K') (MvPolynomial (Fin U.M) (residue U.K')) where
  carrier := {Gb | ∃ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U E ∧ reduction U y = residueOfElement U Gb}
  mul_mem' {a b} ha hb := by
    obtain ⟨y, hy, hya⟩ := ha; obtain ⟨z, hz, hzb⟩ := hb
    exact ⟨y * z, (extensionCoefficient U E).mul_mem hy hz, by rw [map_mul, map_mul, hya, hzb]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨y, hy, hya⟩ := ha; obtain ⟨z, hz, hzb⟩ := hb
    exact ⟨y + z, (extensionCoefficient U E).add_mem hy hz, by rw [map_add, map_add, hya, hzb]⟩
  algebraMap_mem' r := by
    obtain ⟨y, hy, hyr⟩ := hι r
    refine ⟨y, hy, ?_⟩
    rw [hyr, MvPolynomial.algebraMap_eq]
    simp [residueOfElement]

lemma mem_closure {Gb} : Gb ∈ extensionCoefficientBound U E hι ↔ ∃ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U E ∧ reduction U y = residueOfElement U Gb := Iff.rfl

lemma closure_eq (Gb : MvPolynomial (Fin U.M) (residue U.K')) : Gb ∈ extensionCoefficientBound U E hι ↔
    ∃ G : MvPolynomial (Fin U.M) U.K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
      ∃ y ∈ extensionCoefficient U E, ‖evalAtField U.K' U.x G - y‖ < 1 := by
  rw [mem_closure]
  constructor
  · rintro ⟨y, hy, hya⟩
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
    refine ⟨_, residue_of_mem_integers U G', y, hy, ?_⟩
    rw [map_residueElement, eq_comm, residue_eq_iff, coe_evaluation] at hya
    exact hya
  · rintro ⟨G, hG, y, hy, hlt⟩
    obtain ⟨G', rfl, rfl⟩ := residue_mem_integers U G Gb hG
    rw [← coe_evaluation] at hlt
    have hev1 : ‖((seriesEvaluation U G' : residueSeriesRing U) : P)‖ ≤ 1 := (seriesEvaluation U G').2.2
    have hy1 : ‖y‖ ≤ 1 := by
      have e : y = (seriesEvaluation U G' : P) + -((seriesEvaluation U G' : P) - y) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hev1 (by rw [norm_neg]; exact hlt.le))
    refine ⟨⟨y, hy.1, hy1⟩, hy, ?_⟩
    rw [map_residueElement, eq_comm, residue_eq_iff]
    exact hlt

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
