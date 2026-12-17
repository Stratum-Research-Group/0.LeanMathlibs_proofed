import Desingularization.WeakFactorization.ToricDomination.MarkedMinimal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

noncomputable def markedMinimalFamily {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : ToricChartData X N sg R D) (Λ : Finset ℤ) (hH : LevelCondition T Λ Λ.card) (l : ℤ) : Fin X.dim → ℤ :=
  if hl : l ∈ Λ then Classical.choose (exists_marked_minimal_of_mem_weights T hH hl) else 0

lemma markedMinimalFamily_spec {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : ToricChartData X N sg R D) (Λ : Finset ℤ) (hH : LevelCondition T Λ Λ.card) {l : ℤ} (hl : l ∈ Λ) :
    markedMinimalFamily T Λ hH l ∈ X.exponentCone ∧ T.Marked (markedMinimalFamily T Λ hH l) ∧ X.weight (markedMinimalFamily T Λ hH l) = l ∧
      ∀ m ∈ X.exponentCone, X.weight m = l → ∀ i, T.coordinateExponent i (markedMinimalFamily T Λ hH l) ≤ T.coordinateExponent i m := by
  have h := Classical.choose_spec (exists_marked_minimal_of_mem_weights T hH hl)
  simp only [markedMinimalFamily, dif_pos hl]
  exact h

lemma exists_exponent_weight_eq_neg_variable_weight (S : WallSideData k K L) (hN : ∀ l ∈ S.weights, ∀ x ∈ S.wallSpace.space, ∃ f ∈ weightIdeal S.fieldMap S.wallSpace.charts l x, f ≠ 0)
    {x : Subalgebra k K} (hx : x ∈ S.wallSpace.space) {Ch : ToricChart k K} (hNorm : Ch.IsNormalized S.bound')
    (haa : ∀ l, weightIdeal S.fieldMap S.wallSpace.charts l x = _root_.Desingularization.LogRegularModels.spanIn x (Ch.monomial '' {m | m ∈ Ch.exponentCone ∧ Ch.weight m = l})) :
    ∀ j : Fin Ch.dim, ∃ q ∈ Ch.exponentCone, Ch.weight q = -Ch.coordWeight j := by
  intro j
  by_cases h0 : Ch.coordWeight j = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [ToricChart.exponentCone]
    · rw [h0, neg_zero, ToricChart.weight, map_zero]
  · have hl : -Ch.coordWeight j ∈ S.weights := by
      rw [WallSideData.weights, weightRange, Finset.mem_erase, Finset.mem_Icc]
      have hb := abs_le.mp (hNorm.1 j)
      exact ⟨neg_ne_zero.mpr h0, by linarith [hb.2], by linarith [hb.1]⟩
    obtain ⟨f, hf, hf0⟩ := hN _ hl x hx
    rw [haa] at hf
    by_contra hne
    push Not at hne
    have hemp : Ch.monomial '' {m | m ∈ Ch.exponentCone ∧ Ch.weight m = -Ch.coordWeight j} = ∅ := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, ⟨hm1, hm2⟩, -⟩
      exact hne m hm1 hm2
    rw [hemp, _root_.Desingularization.LogRegularModels.spanIn] at hf
    simp at hf
    exact hf0 hf

private lemma dc_mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {f : K} (h : f ∈ S) :
    f ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  rw [_root_.Desingularization.LogRegularModels.spanIn]
  exact Submodule.subset_span h

private lemma dc_spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ (R : Set K)) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro f hf
  rw [_root_.Desingularization.LogRegularModels.spanIn] at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => simpa [Subalgebra.smul_def] using R.mul_mem r.2 ha

private lemma dc_isLocal_of_mem (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, hRA⟩ := hR
  exact (hB.spec_iff.mp hRA).1

theorem exists_dominated_toric_chart (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hCh : GoodChartOfIsChartAt k) (S : WallSideData k K L) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hOK : S.Admissible) (hWD : S.WeightedDominates) (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hOver : S.LiesOver X) (hH : S.AllLevelsGood X D S.weights.card) (R : Subalgebra k K) (hR : R ∈ X) :
    (∃ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt) ∧ (∀ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k S.divisorAbove Rt R) ∧
      _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback S.weightedSpace S.divisorAbove R) := by
  classical
  obtain ⟨-, -, hnz, hcharts, -, -, hWMD⟩ := hOK
  obtain ⟨x, hx, hRx⟩ := hOver R hR
  obtain ⟨hChart, hNorm, hvar⟩ := hcharts x hx
  have hcen : (S.chamberIndex x).center = x := hChart.1
  have hspans : ∀ l, weightIdeal S.fieldMap S.wallSpace.charts l x =
      _root_.Desingularization.LogRegularModels.spanIn x ((S.chamberIndex x).monomial '' {m | m ∈ (S.chamberIndex x).exponentCone ∧ (S.chamberIndex x).weight m = l}) :=
    hChart.2.1
  have hGood : GoodChart (S.chamberIndex x) := hCh K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx hChart
  obtain ⟨T, hT⟩ := hH x hx R hR hRx
  have hRloc : IsLocalSubalgebra R := dc_isLocal_of_mem hB hXv hR
  have hNpos : 0 < S.bound := by rw [WallSideData.bound]; exact S.wallSpace.weightBound_pos
  have hgspec := fun (l : ℤ) (hl : l ∈ S.weights) => markedMinimalFamily_spec T S.weights hT hl
  have hcw : ∀ j, IsVariableCoordinate (S.chamberIndex x) j → (S.chamberIndex x).coordWeight j ∈ S.weights := by
    intro j hj
    have h := hvar j hj
    rwa [variableExponent, weight_single] at h
  have huniqW : ∀ R' : Subalgebra k K, IsLocalSubalgebra R' → _root_.Desingularization.LogRegularModels.Dominates R' x →
      ∀ R1 ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = x :=
    fun R' hl hd R1 h1 hd1 => center_eq_of_dominates hB S.wallSpace.isVariety_space hl h1 hx hd1 hd
  
  have hmonmem : ∀ l ∈ S.weights, (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l) ∈
      (S.chamberIndex x).monomial '' {m | m ∈ (S.chamberIndex x).exponentCone ∧ (S.chamberIndex x).weight m = l} := by
    intro l hl
    obtain ⟨h1, -, h3, -⟩ := hgspec l hl
    exact ⟨_, ⟨h1, h3⟩, rfl⟩
  have hdivR : ∀ l ∈ S.weights, ∀ s ∈ (S.chamberIndex x).monomial '' {m | m ∈ (S.chamberIndex x).exponentCone ∧ (S.chamberIndex x).weight m = l},
      s / (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l) ∈ R := by
    rintro l hl s ⟨m, ⟨hm, hwm⟩, rfl⟩
    obtain ⟨-, hMk, hwg, hmin⟩ := hgspec l hl
    rw [← laurentMonomial_sub]
    exact monomial_sub_mem_of_marked_minimal hB T hNpos hMk (by rw [hwg]; exact hmin) hm (by rw [hwg, hwm])
  
  have hγP : (∏ l ∈ weightRange S.bound', (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l)) ∈
      {f : K | ∃ h : ℤ → K, (∀ l ∈ weightRange S.bound', h l ∈ weightIdeal S.fieldMap S.wallSpace.charts l x) ∧
        f = ∏ l ∈ weightRange S.bound', h l} :=
    ⟨fun l => (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l),
      fun l hl => by rw [hspans l]; exact dc_mem_spanIn_of_mem (hmonmem l hl), rfl⟩
  have hγne : (∏ l ∈ weightRange S.bound', (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l _ => laurentMonomial_ne_zero _ _)
  have hPdivR : ∀ s ∈ {f : K | ∃ h : ℤ → K, (∀ l ∈ weightRange S.bound', h l ∈ weightIdeal S.fieldMap S.wallSpace.charts l x) ∧
        f = ∏ l ∈ weightRange S.bound', h l},
      s / (∏ l ∈ weightRange S.bound', (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l)) ∈ R := by
    rintro s ⟨h, hh, rfl⟩
    rw [← Finset.prod_div_distrib]
    refine Subalgebra.prod_mem R (fun l hl => ?_)
    have hhl := hh l hl
    rw [hspans l] at hhl
    exact div_mem_of_mem_span hRx.1 (hdivR l hl) _ hhl
  have hpullR : _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
      (idealProduct (weightIdeal S.fieldMap S.wallSpace.charts) (weightRange S.bound')) R =
      _root_.Desingularization.LogRegularModels.spanIn R
        {∏ l ∈ weightRange S.bound', (S.chamberIndex x).monomial (markedMinimalFamily T S.weights hT l)} := by
    rw [pullback_eq_span_of_unique_dominated hx hRx (huniqW R hRloc hRx), idealProduct, span_span_of_le_subalgebra hRx.1]
    exact span_eq_span_singleton_of_div_mem hγP hγne hPdivR
  have part1 : ∃ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt :=
    hWD X R x hXv hR hx hRx ⟨_, hpullR⟩
  obtain ⟨hWtnorm, hDtcoh, -, -, -, -, -, -, -, hlast⟩ := hWMD
  have key : ∀ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt →
      Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k S.divisorAbove Rt R ∧
      _root_.Desingularization.LogRegularModels.radical R {∏ i, T.coordinate i} =
        _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R (S.divisorAbove Rt)) := by
    intro Rt hRt hRRt
    have hRtloc : IsLocalSubalgebra Rt := dc_isLocal_of_mem hB hWtnorm hRt
    
    have hRt' := hRt
    rw [WallSideData.weightedSpace, weightedModel, _root_.Desingularization.LogRegularModels.normalizedBlowup] at hRt'
    obtain ⟨R0, hR0, j, hj, hj0, A, rfl, hRtA, hRtR0⟩ := hRt'
    have hR0x : R0 = x := huniqW R hRloc hRx R0 hR0 (dominates_trans hRRt hRtR0)
    subst hR0x
    have hfj : ∀ f ∈ idealProduct (weightIdeal S.fieldMap S.wallSpace.charts) (weightRange S.bound') R0, f / j ∈ Rt := by
      intro f hf
      have hA := le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩) :
        f / j ∈ Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' idealProduct (weightIdeal S.fieldMap S.wallSpace.charts) (weightRange S.bound') R0))
      exact (hB.mem_local.mp hA) Rt hRtA
    have hj' := hj
    rw [idealProduct] at hj'
    have hjγR := div_mem_of_mem_span hRx.1 hPdivR j hj'
    have hγj : (∏ l ∈ weightRange S.bound', (S.chamberIndex R0).monomial (markedMinimalFamily T S.weights hT l)) / j ∈ Rt := by
      apply hfj
      rw [idealProduct]
      exact dc_mem_spanIn_of_mem hγP
    have hjγ : j / (∏ l ∈ weightRange S.bound', (S.chamberIndex R0).monomial (markedMinimalFamily T S.weights hT l)) ∈ Rt := by
      by_contra hcon
      have hnu : (∏ l ∈ weightRange S.bound', (S.chamberIndex R0).monomial (markedMinimalFamily T S.weights hT l)) / j ∈
          _root_.Desingularization.LogRegularModels.nonUnits Rt :=
        ⟨hγj, fun hu => hcon (by have h2 := hu.2.2; rwa [inv_div] at h2)⟩
      have hnuR := hRRt.2 hnu
      exact hnuR.2 ⟨hRRt.1 hγj, div_ne_zero hγne hj0, by rw [inv_div]; exact hjγR⟩
    have hg : ∀ l ∈ weightRange S.bound', markedMinimalFamily T S.weights hT l ∈ (S.chamberIndex R0).exponentCone ∧
        (S.chamberIndex R0).weight (markedMinimalFamily T S.weights hT l) = l ∧
        _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space (weightIdeal S.fieldMap S.wallSpace.charts l) Rt =
          _root_.Desingularization.LogRegularModels.spanIn Rt {(S.chamberIndex R0).monomial (markedMinimalFamily T S.weights hT l)} := by
      intro l hl
      obtain ⟨h1, -, h3, -⟩ := hgspec l hl
      refine ⟨h1, h3, ?_⟩
      rw [pullback_eq_span_of_unique_dominated hR0 hRtR0 (huniqW Rt hRtloc hRtR0), hspans l, span_span_of_le_subalgebra hRtR0.1]
      refine span_eq_span_singleton_of_div_mem (hmonmem l hl) (laurentMonomial_ne_zero _ _) ?_
      rintro s ⟨m, ⟨hm, hwm⟩, rfl⟩
      have hfP : (∏ l' ∈ weightRange S.bound', Function.update
          (fun l' => (S.chamberIndex R0).monomial (markedMinimalFamily T S.weights hT l')) l ((S.chamberIndex R0).monomial m) l') ∈
          {f : K | ∃ h : ℤ → K, (∀ l ∈ weightRange S.bound', h l ∈ weightIdeal S.fieldMap S.wallSpace.charts l R0) ∧
            f = ∏ l ∈ weightRange S.bound', h l} := by
        refine ⟨_, fun l' hl' => ?_, rfl⟩
        by_cases hll : l' = l
        · subst hll
          rw [Function.update_self, hspans]
          exact dc_mem_spanIn_of_mem ⟨m, ⟨hm, hwm⟩, rfl⟩
        · rw [Function.update_of_ne hll, hspans]
          exact dc_mem_spanIn_of_mem (hmonmem l' hl')
      have hfj' := hfj _ (by rw [idealProduct]; exact dc_mem_spanIn_of_mem hfP)
      have hprod := Subalgebra.mul_mem Rt hfj' hjγ
      rw [div_mul_div_cancel₀ hj0, Finset.prod_update_of_mem hl,
        Finset.prod_eq_mul_prod_sdiff_singleton (s := weightRange S.bound') l
          (fun l' => (S.chamberIndex R0).monomial (markedMinimalFamily T S.weights hT l')) (fun h => absurd hl h),
        mul_div_mul_right _ _
          (Finset.prod_ne_zero_iff.mpr (fun l _ => laurentMonomial_ne_zero _ _))] at hprod
      exact hprod
    have hκ : ∀ j : Fin (S.chamberIndex R0).dim, (S.chamberIndex R0).numBoundaryCoords ≤ (j : ℕ) →
        (j : ℕ) < (S.chamberIndex R0).numPolynomialCoords →
        (S.chamberIndex R0).coordWeight j ∈ weightRange S.bound' ∧
          (∀ i : Fin (S.chamberIndex R0).dim, (i : ℕ) < (S.chamberIndex R0).numPolynomialCoords →
            (0 : Fin (S.chamberIndex R0).dim → Fin (S.chamberIndex R0).dim → ℤ) j i = 0) ∧
          (S.chamberIndex R0).coordWeight j = (S.chamberIndex R0).coordWeight j +
            (S.chamberIndex R0).weight ((0 : Fin (S.chamberIndex R0).dim → Fin (S.chamberIndex R0).dim → ℤ) j) := by
      intro j h1 h2
      exact ⟨hcw j ⟨h1, h2⟩, fun _ _ => rfl, by rw [Pi.zero_apply, weight_zero, add_zero]⟩
    obtain ⟨Tt, hfree, hgen⟩ := (hlast Rt hRt R0 hR0 hRtR0 (S.chamberIndex R0) hChart hNorm).2
      (markedMinimalFamily T S.weights hT) 0 (S.chamberIndex R0).coordWeight hg hκ
    have hDt : S.divisorAbove Rt ⊆ (Rt : Set K) := by
      obtain ⟨⟨s, -, -, haff, hWs⟩, -⟩ := hWtnorm
      have hRts := hRt
      rw [WallSideData.weightedSpace, hWs] at hRts
      simp only [Set.mem_iUnion] at hRts
      obtain ⟨B, hBs, hRtB⟩ := hRts
      have hsub : _root_.Desingularization.LogRegularModels.spec B ⊆ weightedModel S.fieldMap S.wallSpace S.bound' := by
        rw [hWs]
        exact Set.subset_biUnion_of_mem (u := fun B => _root_.Desingularization.LogRegularModels.spec B) hBs
      obtain ⟨S', -, hS'B, -, hS'⟩ := hDtcoh B (haff B hBs) hsub
      rw [hS' Rt hRtB]
      exact dc_spanIn_subset (fun y hy => (hB.mem_local.mp (hS'B hy)) Rt hRtB)
    have hxRt : (S.chamberIndex R0).center ≤ Rt := by rw [hcen]; exact hRtR0.1
    let p : ComparisonPair (S.chamberIndex R0) S.bound S.sign R Rt D S.divisorAbove :=
      { toricStructure := T
        toricPoint := Tt
        weightSection := markedMinimalFamily T S.weights hT
        chart_condition := hGood
        dominates := hRRt
        weightSection_spec := fun j hj => by
          obtain ⟨h1, h2, h3, -⟩ := hgspec _ (hcw j hj)
          exact ⟨h1, h3, h2⟩
        mem_point_free_iff := fun j => by rw [hfree j, Pi.zero_apply, sub_zero]
        freeVector_eq := fun j hj => by rw [hgen j hj, Pi.zero_apply, sub_zero]
        weight_zero_mem_closure := mem_closure_of_weight_zero _
          (exists_exponent_weight_eq_neg_variable_weight S hnz hR0 hNorm hspans) }
    exact ⟨p.toric_chart_over hB hDt hxRt, p.radical_boundary_eq hB hDt⟩
  refine ⟨part1, fun Rt hRt hRRt => (key Rt hRt hRRt).1, ?_⟩
  obtain ⟨Rt, hRt, hRRt⟩ := part1
  rw [pullback_eq_span_of_unique_dominated hRt hRRt
    (fun R1 h1 hd1 => center_eq_of_dominates hB hWtnorm hRloc h1 hRt hd1 hRRt), T.8, (key Rt hRt hRRt).2]

end

end Desingularization.WeakFactorization.ToricDomination
