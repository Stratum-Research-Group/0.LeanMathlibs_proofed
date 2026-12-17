import Desingularization.SemistableReduction.LevelSubgroups.PointsOfLifts
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open MvPowerSeries

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {K' : Subfield P} {CC : Subring P} {r : ℕ} {a : Fin r → P}

lemma hasSum_map_of_norm_le (ψ : CC →+ P) (hψ : ∀ z, ‖ψ z‖ ≤ ‖(z : P)‖) {ι : Type*} {F : ι → CC} {y : CC}
    (h : HasSum (fun i => (F i : P)) (y : P)) : HasSum (fun i => ψ (F i)) (ψ y) := by
  unfold HasSum at *
  rw [tendsto_iff_norm_sub_tendsto_zero] at *
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [← map_sum, ← map_sub]
  refine (hψ _).trans (le_of_eq ?_)
  simp

lemma summable_coeff_mul_monomial {cs : MvPowerSeries (Fin r) P} (hcs : Desingularization.NonarchimedeanAnalysis.IsRestricted cs) {w : Fin r → P}
    (hw : ∀ ν, ‖w ν‖ ≤ 1) : Summable (fun I => coeff I cs * I.prod fun m e => w m ^ e) := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hcs ε hε).subset fun I hI => ?_
  simp only [Set.mem_setOf_eq, norm_mul] at hI ⊢
  exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_finsuppProd_pow_le_one hw I))

lemma norm_sub_evalAt_le (haff : IsAffinoidPresentation K' CC a) (x : CC →+* P) (hb : ∀ y : CC, ‖x y‖ ≤ ‖(y : P)‖)
    {c δ : ℝ} (hc0 : 0 ≤ c) (hc : ∀ y : CC, (y : P) ∈ K' → ‖x y - y‖ ≤ c * ‖(y : P)‖)
    (w : Fin r → P) (hw : ∀ ν, ‖w ν‖ ≤ 1) (hδ0 : 0 ≤ δ)
    (hxw : ∀ ν, ‖x ⟨a ν, (haff.1 ν).1⟩ - w ν‖ ≤ δ) (y : CC)
    (cs : MvPowerSeries (Fin r) P) (hcs : Desingularization.NonarchimedeanAnalysis.IsRestricted cs) (hcK : ∀ I, coeff I cs ∈ K' ∧ ‖coeff I cs‖ ≤ ‖(y : P)‖)
    (hev : Desingularization.NonarchimedeanAnalysis.evalTsum a cs = y) : ‖x y - Desingularization.NonarchimedeanAnalysis.evalTsum w cs‖ ≤ max c δ * ‖(y : P)‖ := by
  classical
  let cI : (Fin r →₀ ℕ) → CC := fun I => ⟨coeff I cs, haff.2.2.1 (hcK I).1⟩
  let aC : Fin r → CC := fun ν => ⟨a ν, (haff.1 ν).1⟩
  let T : (Fin r →₀ ℕ) → CC := fun I => cI I * I.prod fun m e => aC m ^ e
  have hT : ∀ I, (T I : P) = coeff I cs * I.prod fun m e => a m ^ e := by
    intro I; simp [T, cI, aC, Finsupp.prod]
  have ha1 : ∀ ν, ‖a ν‖ ≤ 1 := fun ν => (haff.1 ν).2
  have h1 : HasSum (fun I => (T I : P)) (y : P) := by
    simp only [hT]; rw [← hev]; exact (summable_coeff_mul_monomial hcs ha1).hasSum
  have h2 : HasSum (fun I => x (T I)) (x y) := hasSum_map_of_norm_le x.toAddMonoidHom hb h1
  have h3 : HasSum (fun I => coeff I cs * I.prod fun m e => w m ^ e) (Desingularization.NonarchimedeanAnalysis.evalTsum w cs) :=
    (summable_coeff_mul_monomial hcs hw).hasSum
  have h4 := h2.sub h3
  rw [← h4.tsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (le_max_of_le_left hc0) (norm_nonneg _)) fun I => ?_
  have hxT : x (T I) = x (cI I) * I.prod fun m e => x (aC m) ^ e := by
    simp only [T, map_mul, map_finsuppProd, map_pow]
  rw [hxT]
  have hxa : ∀ ν, ‖x (aC ν)‖ ≤ 1 := fun ν => (hb _).trans (ha1 ν)
  refine norm_mul_sub_mul_le ?_ ?_
  · refine (mul_le_of_le_one_right (norm_nonneg _) (norm_finsuppProd_pow_le_one hxa I)).trans ?_
    refine (hc (cI I) (hcK I).1).trans ?_
    exact mul_le_mul (le_max_left _ _) (hcK I).2 (norm_nonneg _) (le_max_of_le_left hc0)
  · rw [mul_comm]
    exact mul_le_mul ((norm_finsuppProd_pow_sub_le hδ0 hxa hw hxw I).trans (le_max_right _ _)) (hcK I).2
      (norm_nonneg _) (le_max_of_le_left hc0)

lemma exists_norm_sub_le_of_isBoundedCloseToInclusion (haff : IsAffinoidPresentation K' CC a) {x x' : CC →+* P} (hx : IsBoundedCloseToInclusion K' CC x) (hx' : IsBoundedCloseToInclusion K' CC x')
    (h : ∀ ν, ‖x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩‖ < 1) :
    ∃ ρ, ρ < 1 ∧ ∀ y : CC, ‖x y - x' y‖ ≤ ρ * ‖(y : P)‖ := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_nonneg_lt_forall_le _ one_pos h
  obtain ⟨cx, hcx1, hcx⟩ := hx.2
  obtain ⟨cx', hcx'1, hcx'⟩ := hx'.2
  refine ⟨max (max cx 0) (max (max cx' 0) δ), max_lt (max_lt hcx1 one_pos)
    (max_lt (max_lt hcx'1 one_pos) hδ1), fun y => ?_⟩
  obtain ⟨cs, hcs, hcK, hev⟩ := haff.2.2.2 y y.2
  have hc1 : ∀ z : CC, (z : P) ∈ K' → ‖x z - z‖ ≤ max cx 0 * ‖(z : P)‖ := fun z hz =>
    (hcx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hc1' : ∀ z : CC, (z : P) ∈ K' → ‖x' z - z‖ ≤ max cx' 0 * ‖(z : P)‖ := fun z hz =>
    (hcx' z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let w : Fin r → P := fun ν => x ⟨a ν, (haff.1 ν).1⟩
  have hw : ∀ ν, ‖w ν‖ ≤ 1 := fun ν => (hx.1 _).trans (haff.1 ν).2
  have e1 := norm_sub_evalAt_le haff x hx.1 (le_max_right _ _) hc1 w hw le_rfl (fun ν => by simp [w]) y cs hcs hcK hev
  have e2 := norm_sub_evalAt_le haff x' hx'.1 (le_max_right _ _) hc1' w hw hδ0
    (fun ν => by rw [norm_sub_rev]; exact hδ ν) y cs hcs hcK hev
  have : x y - x' y = (x y - Desingularization.NonarchimedeanAnalysis.evalTsum w cs) - (x' y - Desingularization.NonarchimedeanAnalysis.evalTsum w cs) := by ring
  rw [this]
  refine norm_sub_le_of_norm_le (e1.trans ?_) (e2.trans ?_) <;>
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  · exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_max_right _ _

lemma norm_sub_lt_one_of_hasResidueFlowAt {D : ℕ → CC → CC} {t : P} (haff : IsAffinoidPresentation K' CC a) {x x' : CC →+* P}
    (hx : HasResidueFlowAt D t x) (hx' : HasResidueFlowAt D t x') (ν : Fin r) :
    ‖x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩‖ < 1 := by
  obtain ⟨M, hM⟩ := hx ⟨a ν, (haff.1 ν).1⟩ (haff.1 ν).2
  obtain ⟨M', hM'⟩ := hx' ⟨a ν, (haff.1 ν).1⟩ (haff.1 ν).2
  have e1 := hM (max M M') (le_max_left _ _)
  have e2 := hM' (max M M') (le_max_right _ _)
  have : x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩ =
      (x ⟨a ν, (haff.1 ν).1⟩ - ∑ m ∈ Finset.range (max M M'), (D m ⟨a ν, (haff.1 ν).1⟩ : P) * t ^ m) -
      (x' ⟨a ν, (haff.1 ν).1⟩ - ∑ m ∈ Finset.range (max M M'), (D m ⟨a ν, (haff.1 ν).1⟩ : P) * t ^ m) := by ring
  rw [this]; exact norm_sub_lt_of_norm_lt e1 e2

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
