import Foliation.Curves.Local.NormalModule.MonomialPowersInCharts
import Foliation.Curves.Local.NormalModule.ExponentArithmetic

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

abbrev denseLevel : Fin S.towerSnocDense.numBlocks := Fin.last S.tower.numBlocks

structure StandingChartFacts (c : TowerChart F S.towerSnocDense) : Prop where
  isStandard : S.IsStandard
  isInfiniteBreadthBlock_holds : S.IsInfiniteBreadthBlock
  isChart : c.IsTowerChart
  chartTaylorEstimate_holds : ChartTaylorEstimate K F
  chartEvaluationProperties_holds : ChartEvaluationProperties K F
  c1L7_holds : ChartRingsRegularHenselisation K F
  towerFieldsBasicFacts_holds : TowerFieldsBasicFacts K F

variable {S} {c : TowerChart F S.towerSnocDense}

namespace StandingChartFacts

variable (X : S.StandingChartFacts c)
include X

theorem isMonomialFrame : F.IsMonomialFrame := X.isStandard.standard.2
theorem base_isBase : c.toBaseChart.IsBaseChart := X.isChart.isBaseChart
theorem towerSnocDense_isTower : S.towerSnocDense.IsBlockTower F := (S.tower.isTower_snoc_iff S.denseBlock F).2 ⟨X.isStandard.tower_maxThick.1, X.isInfiniteBreadthBlock_holds.1⟩

theorem denseTopField_eq_ka : S.denseTopField = algClosureInCompletion K := X.isInfiniteBreadthBlock_holds.2.2

theorem tower_L_eq_towerTopField : S.towerSnocDense.stageField F S.tower.numBlocks = S.towerTopField := S.tower.L_snoc_of_le S.denseBlock F S.tower.numBlocks le_rfl

theorem mem_denseTopField_of_mem_R {x : Ω} (hx : x ∈ c.stageRing S.towerSnocDense.numBlocks) : x ∈ S.denseTopField :=
  (((X.c1L7_holds S.towerSnocDense X.towerSnocDense_isTower c X.isChart).2 S.towerSnocDense.numBlocks le_rfl).1 hx).1

theorem mem_towerTopField_of_mem_R {x : Ω} (hx : x ∈ c.stageRing S.tower.numBlocks) : x ∈ S.towerTopField := by
  have := (((X.c1L7_holds S.towerSnocDense X.towerSnocDense_isTower c X.isChart).2 S.tower.numBlocks (by simp)).1 hx).1
  rwa [X.tower_L_eq_towerTopField] at this

theorem norm_le_one_of_mem_R {j : ℕ} (hj : j ≤ S.towerSnocDense.numBlocks) {x : Ω} (hx : x ∈ c.stageRing j) : ‖x‖ ≤ 1 :=
  (((X.c1L7_holds S.towerSnocDense X.towerSnocDense_isTower c X.isChart).2 j hj).1 hx).2

theorem xpow_mem_frameFieldAlgClosure {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ∈ frameFieldAlgClosure F := X.towerFieldsBasicFacts_holds.1 γ hγ

theorem frameFieldAlgClosure_le_towerTopField : frameFieldAlgClosure F ≤ S.towerTopField := ((X.towerFieldsBasicFacts_holds.2.2.2.1 S.tower X.isStandard.tower_maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1)

theorem towerTopField_le_denseTopField : S.towerTopField ≤ S.denseTopField := by
  have := (X.towerFieldsBasicFacts_holds.2.2.2.1 S.towerSnocDense X.towerSnocDense_isTower S.tower.numBlocks S.towerSnocDense.numBlocks (by simp)).1
  rwa [X.tower_L_eq_towerTopField] at this

theorem towerTopField_le_ka : S.towerTopField ≤ algClosureInCompletion K := X.denseTopField_eq_ka ▸ X.towerTopField_le_denseTopField

theorem xpow_mem_towerTopField {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ∈ S.towerTopField := X.frameFieldAlgClosure_le_towerTopField (X.xpow_mem_frameFieldAlgClosure hγ)

theorem xpow_mem_denseTopField {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ∈ S.denseTopField :=
  X.towerTopField_le_denseTopField (X.xpow_mem_towerTopField hγ)

theorem mem_divisibleValueGroup_of_mem_lat {γ : ℝ} (h : γ ∈ c.lattice) : γ ∈ divisibleValueGroup K := chart_mem_divisibleValueGroup_of_mem_lat c X.base_isBase h

theorem mem_denseTopField_of_isLaurentMultiple {h : Ω} (H : IsLaurentMultiple c S.towerSnocDense.numBlocks h) : h ∈ S.denseTopField := by
  obtain ⟨C, hC, a⟩ := H
  have e : h = F.valuePow (-C) * (F.valuePow C * h) := by
    rw [← mul_assoc, xpow_neg_mul_xpow X.isMonomialFrame (X.mem_divisibleValueGroup_of_mem_lat hC), one_mul]
  rw [e]; exact S.denseTopField.mul_mem (X.xpow_mem_denseTopField (neg_mem (X.mem_divisibleValueGroup_of_mem_lat hC))) (X.mem_denseTopField_of_mem_R a)

theorem mem_towerTopField_of_isLaurentMultiple {h : Ω} (H : IsLaurentMultiple c S.tower.numBlocks h) : h ∈ S.towerTopField := by
  obtain ⟨C, hC, a⟩ := H
  have e : h = F.valuePow (-C) * (F.valuePow C * h) := by
    rw [← mul_assoc, xpow_neg_mul_xpow X.isMonomialFrame (X.mem_divisibleValueGroup_of_mem_lat hC), one_mul]
  rw [e]; exact S.towerTopField.mul_mem (X.xpow_mem_towerTopField (neg_mem (X.mem_divisibleValueGroup_of_mem_lat hC))) (X.mem_towerTopField_of_mem_R a)

theorem lastBlockData_rho_mem_lat (l : Fin S.trdeg) : c.lastBlockData.radius l ∈ c.lattice := X.isChart.radius_mem_lattice _

theorem denseCoordinate_eq_u {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd) (l : Fin S.trdeg) :
    S.denseCoordinate zd l = c.normalizedCoord (S.tower.lastIdx S.denseBlock l) := by
  subst hz; rw [TowerChart.u_lastIdx]; rfl

theorem denseCoordinate_mem_R {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd) (l : Fin S.trdeg) :
    S.denseCoordinate zd l ∈ c.stageRing S.towerSnocDense.numBlocks := by
  rw [X.denseCoordinate_eq_u hz]; exact chart_u_mem_R_succ c (S.tower.lastIdx S.denseBlock l)

theorem evalLevel_denseCoordinate {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd) (l : Fin S.trdeg) :
    c.evalLevel S.tower.numBlocks (S.denseCoordinate zd l) = 0 := by
  rw [X.denseCoordinate_eq_u hz]
  exact chart_evalLevel_u c X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel _

end StandingChartFacts

theorem blockEvaluation_denseLevel (c : TowerChart F S.towerSnocDense) :
    blockEvaluation F (S.towerSnocDense.stageField F (S.denseLevel : ℕ)) (S.towerSnocDense.generator S.denseLevel) (c.blockData S.denseLevel) = blockEvaluation F S.towerTopField S.denseBlock c.lastBlockData := by
  have hL : S.towerSnocDense.stageField F (S.denseLevel : ℕ) = S.towerTopField := S.tower.L_snoc_of_le S.denseBlock F S.tower.numBlocks le_rfl
  have hu : Set.range ((c.blockData S.denseLevel).normalizedCoord F (S.towerSnocDense.generator S.denseLevel)) = Set.range (c.lastBlockData.normalizedCoord F S.denseBlock) := by
    rw [← TowerChart.range_u_last c (by simp)]; rfl
  unfold blockEvaluation blockHenselization; rw [hL, hu]

namespace StandingChartFacts

variable (X : S.StandingChartFacts c)
include X

theorem evalLevel_eq_denseEval {h : Ω} {C : ℝ} (hC : C ∈ c.lattice) (H : F.valuePow C * h ∈ c.stageRing S.towerSnocDense.numBlocks) :
    c.evalLevel S.tower.numBlocks h = S.denseEval c.lastBlockData C h := by
  show c.evalLevel (S.denseLevel : ℕ) h = _
  rw [chart_evalLevel_eq_xpow_neg_mul c X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel hC H, chart_evalLevel_eq_blockEvaluation c X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel H, S.blockEvaluation_denseLevel c]
  rfl

theorem evalFrom_eq_evalLevel : c.evalFrom S.tower.numBlocks = c.evalLevel S.tower.numBlocks := by
  funext x; simp [TowerChart.evalFrom]

theorem taylor_bound_denseLevel {N : ℝ} (hN : N ∈ c.lattice) (h : S.denseTopField) (hx : (h : Ω) ∈ c.ringLocalizedMonomial S.towerSnocDense.numBlocks)
    (hd : ∀ q, F.valuePow (-N) * ((S.partialDenseCoordinate c q h : S.denseTopField) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks) :
    F.valuePow (-N) * ((h : Ω) - c.evalLevel S.tower.numBlocks h) ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hp : ∀ p : S.towerSnocDense.Index, S.tower.numBlocks ≤ p.1.val →
      F.valuePow (-N) * ((c.basisDerivation (.inr (.inr p)) h : S.denseTopField) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro p hp
    rcases S.tower.snoc_idx_cases S.denseBlock p with ⟨p', rfl⟩ | ⟨t, rfl⟩
    · exact absurd hp (not_le.2 p'.1.isLt)
    · exact hd t
  have := X.chartTaylorEstimate_holds S.towerSnocDense X.towerSnocDense_isTower c X.isChart S.tower.numBlocks (by simp) N hN h hx hp
  rw [← X.evalFrom_eq_evalLevel]; exact this.2

end StandingChartFacts

namespace StandingChartFacts

variable (X : S.StandingChartFacts c)
include X

theorem evalLevel_mul_denseCoordinate {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd) {b : Ω}
    (hb' : IsLaurentMultiple c S.tower.numBlocks b) (l : Fin S.trdeg) :
    c.evalLevel S.tower.numBlocks (b * S.denseCoordinate zd l) = 0 := by
  obtain ⟨C, hC, a⟩ := hb'
  have hCg := X.mem_divisibleValueGroup_of_mem_lat hC
  have e : b * S.denseCoordinate zd l = F.valuePow (-C) * ((F.valuePow C * b) * S.denseCoordinate zd l) := by
    rw [← mul_assoc, ← mul_assoc, xpow_neg_mul_xpow X.isMonomialFrame hCg, one_mul]
  have hzR := X.denseCoordinate_mem_R hz l
  rw [e]
  show c.evalLevel (S.denseLevel : ℕ) _ = 0
  rw [chart_evalLevel_xpow_mul c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel (neg_mem hC)
      (IsLaurentMultiple.of_mem c X.isMonomialFrame X.base_isBase (mul_mem (chart_R_le_succ c _ a) hzR)),
    chart_evalLevel_mul_left c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel a (IsLaurentMultiple.of_mem c X.isMonomialFrame X.base_isBase hzR)]
  have := X.evalLevel_denseCoordinate hz l
  simp only [Fin.val_last] at this ⊢
  rw [this, mul_zero, mul_zero]

end StandingChartFacts

theorem field_le_ka : K ≤ algClosureInCompletion K := fun x hx =>
  (IntermediateField.mem_restrictScalars _).2 ((algebraicClosure K Ω).algebraMap_mem ⟨x, hx⟩)

namespace StandingChartFacts

variable (X : S.StandingChartFacts c)
include X

theorem evalLevel_add {h1 h2 : Ω} (H1 : IsLaurentMultiple c S.towerSnocDense.numBlocks h1) (H2 : IsLaurentMultiple c S.towerSnocDense.numBlocks h2) :
    c.evalLevel S.tower.numBlocks (h1 + h2) = c.evalLevel S.tower.numBlocks h1 + c.evalLevel S.tower.numBlocks h2 :=
  chart_evalLevel_add c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel H1 H2

theorem evalLevel_sub {h1 h2 : Ω} (H1 : IsLaurentMultiple c S.towerSnocDense.numBlocks h1) (H2 : IsLaurentMultiple c S.towerSnocDense.numBlocks h2) :
    c.evalLevel S.tower.numBlocks (h1 - h2) = c.evalLevel S.tower.numBlocks h1 - c.evalLevel S.tower.numBlocks h2 :=
  chart_evalLevel_sub c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel H1 H2

theorem evalLevel_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (H : ∀ i ∈ s, IsLaurentMultiple c S.towerSnocDense.numBlocks (f i)) :
    c.evalLevel S.tower.numBlocks (∑ i ∈ s, f i) = ∑ i ∈ s, c.evalLevel S.tower.numBlocks (f i) :=
  chart_evalLevel_sum c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel s f H

theorem evalLevel_xpow_mul {h : Ω} {l : ℝ} (hl : l ∈ c.lattice) (H : IsLaurentMultiple c S.towerSnocDense.numBlocks h) :
    c.evalLevel S.tower.numBlocks (F.valuePow l * h) = F.valuePow l * c.evalLevel S.tower.numBlocks h :=
  chart_evalLevel_xpow_mul c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel hl H

theorem evalLevel_mul_left {b h : Ω} (hbR : b ∈ c.stageRing S.tower.numBlocks) (H : IsLaurentMultiple c S.towerSnocDense.numBlocks h) :
    c.evalLevel S.tower.numBlocks (b * h) = b * c.evalLevel S.tower.numBlocks h :=
  chart_evalLevel_mul_left c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel hbR H

theorem evalLevel_of_mem {b : Ω} (hbR : b ∈ c.stageRing S.tower.numBlocks) : c.evalLevel S.tower.numBlocks b = b :=
  chart_evalLevel_of_mem c X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel hbR

theorem isLaurentMultiple_evalLevel {h : Ω} (H : IsLaurentMultiple c S.towerSnocDense.numBlocks h) : IsLaurentMultiple c S.tower.numBlocks (c.evalLevel S.tower.numBlocks h) :=
  chart_isLaurentMultiple_evalLevel c X.isMonomialFrame X.base_isBase X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel H

theorem evalLevel_mem_R {a : Ω} (H : a ∈ c.stageRing S.towerSnocDense.numBlocks) : c.evalLevel S.tower.numBlocks a ∈ c.stageRing S.tower.numBlocks :=
  chart_evalLevel_mem_R c X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel H

theorem chart_R_tower_le_R_denseLevel : c.stageRing S.tower.numBlocks ≤ c.stageRing S.towerSnocDense.numBlocks := chart_R_mono c (by simp)

theorem chart_R_zero_le_R_denseLevel : c.stageRing 0 ≤ c.stageRing S.towerSnocDense.numBlocks := chart_R_mono c (Nat.zero_le _)

end StandingChartFacts

end DenseBlockData

end Foliation.Curves.Local.NormalModule
