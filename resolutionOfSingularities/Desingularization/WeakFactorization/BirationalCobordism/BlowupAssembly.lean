import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedSeminormSpace
import Desingularization.WeakFactorization.BirationalCobordism.HalfIntegerSlices
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.WeakFactorization.WeightProductOffLocus
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u
variable (k : Type u) [Field k]

theorem subvariety_property : ChartUnionIsVariety k := by
  intro K _ _ X W s hX hs hne haff hW hWX
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hX ⊢
  obtain ⟨-, hsep⟩ := hX
  exact ⟨⟨s, hs, hne, haff, hW⟩, fun R hR R' hR' O hO h1 h2 => hsep R (hWX hR) R' (hWX hR') O hO h1 h2⟩

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem levelSet_subset_normalizedBlowup (a : ℚ) : quotientAtWeight k F Y a₀ b₀ J0 Jinf a ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
  intro R hR
  simp only [quotientAtWeight, weightSliceSpace, Set.mem_ofPred_eq] at hR
  exact hR.1

private lemma chart_facts_bc (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {d e : ℕ} (hd : 0 < d) {A : Subalgebra k L} (hA : A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) :
    Desingularization.LogRegularModels.IsAffineChart A ∧ F.grading.IsInvariant A := by
  obtain ⟨V, hV, hVY, h, hprod, rfl⟩ := hA
  exact ⟨(hD hH V hV hVY d e hd h hprod).1, (hD hH V hV hVY d e hd h hprod).2.1⟩

private lemma isCover_of_charts_bc (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hS : HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D)
    (hSQ : QuotientSaturated k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    (q : ℚ) (d e : ℕ) (hd : 0 < d) (hq : (e : ℚ) / d = q) (charts : Set (Subalgebra k L)) (hfin : charts.Finite)
    (hsub : charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
    (hQA : ∀ A ∈ charts, Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A))
    (hcovB : quotientAtWeight k F Y a₀ b₀ J0 Jinf q = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A)
    (hcovW : weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) :
    F.IsCover (quotientAtWeight k F Y a₀ b₀ J0 Jinf q) (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) charts := by
  refine ⟨hfin, fun A hA => ⟨(chart_facts_bc k F Y I a₀ b₀ J0 Jinf D hD hH hd (hsub hA)).1,
    (chart_facts_bc k F Y I a₀ b₀ J0 Jinf D hD hH hd (hsub hA)).2, hQA A hA⟩, hcovB, hcovW,
    fun A hA A' hA' R hR hR' m => hS hH d e hd A (hsub hA) A' (hsub hA') R hR hR' m,
    fun A hA R hR hle => hSQ hH d e hd A (hsub hA) R (by rw [hq]; exact hR) hle⟩

private lemma base_facts_bc (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    (hN : SlicesNonempty k F Y I a₀ b₀ J0 Jinf D) (q : ℚ) (hq0 : 0 < q) (hqn : q < a₀ + b₀ + 1) (d e : ℕ) (hd : 0 < d)
    (charts : Set (Subalgebra k L)) (hfin : charts.Finite) (hsub : charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
    (hcovB : quotientAtWeight k F Y a₀ b₀ J0 Jinf q = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A) :
    _root_.Desingularization.LogRegularModels.IsNormalVariety (quotientAtWeight k F Y a₀ b₀ J0 Jinf q) ∧
      F.grading.IsCoveredByInvariantCharts (quotientAtWeight k F Y a₀ b₀ J0 Jinf q) ∧
      _root_.Desingularization.LogRegularModels.IsCoherentIdeal (quotientAtWeight k F Y a₀ b₀ J0 Jinf q) D ∧
      F.grading.IsInvariantIdeal (quotientAtWeight k F Y a₀ b₀ J0 Jinf q) D ∧
      ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf q, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R := by
  have hsubX := levelSet_subset_normalizedBlowup k F Y a₀ b₀ J0 Jinf q
  have hne : charts.Nonempty := by
    obtain ⟨R, hR⟩ := hN hH q hq0 hqn
    rw [hcovB] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, hA, -⟩ := hR
    exact ⟨A, hA⟩
  refine ⟨subvariety_property k _ _ charts hH.is_variety_blowup hfin hne
      (fun A hA => (chart_facts_bc k F Y I a₀ b₀ J0 Jinf D hD hH hd (hsub hA)).1) hcovB hsubX, ?_,
    fun A hA hsp => hH.is_ideal_divisor A hA (hsp.trans hsubX),
    fun A hA hinv hsp => hH.invertible_divisor A hA hinv (hsp.trans hsubX),
    fun R hR => hH.snc R (hsubX hR)⟩
  intro R hR
  have hR' := hR
  rw [hcovB] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  obtain ⟨haff, hinv⟩ := chart_facts_bc k F Y I a₀ b₀ J0 Jinf D hD hH hd (hsub hA)
  refine ⟨A, haff, hinv, hRA, ?_⟩
  intro R' hR'
  rw [hcovB]
  exact Set.mem_biUnion hA hR'

private lemma space_facts_bc [Desingularization.PerfectBaseField k] (hM : WeightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D)
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (d e : ℕ) (hd : 0 < d) (hle : e ≤ (a₀ + b₀ + 1) * d) :
    _root_.Desingularization.LogRegularModels.IsNormalVariety (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) ∧ IsModel Y I (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) := by
  obtain ⟨hcoh, hone⟩ := hM hH d e hd hle
  exact ⟨(NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup (subalgebraSpectrumProperties k)
    (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (normalizationFinite k)
    (ChartProperties.normalizationInvariant k) (ChartProperties.gradingProperties k) hH.is_variety hcoh).1, ⟨_, hcoh, hone, rfl⟩⟩

theorem chamber_of_charts [Desingularization.PerfectBaseField k] (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D)
    (hQ : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D) (hS : HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D) (hSQ : QuotientSaturated k F Y I a₀ b₀ J0 Jinf D)
    (hU : ChartsHaveHomogeneousUnit k F Y I a₀ b₀ J0 Jinf D) (hE : EndsOfCobordism k F Y I a₀ b₀ J0 Jinf D)
    (hM : WeightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D) (hF : FreeWhereBoundaryTrivial k F Y I a₀ b₀ J0 Jinf D)
    (hI : QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D) (hN : SlicesNonempty k F Y I a₀ b₀ J0 Jinf D) :
    ChambersOfCobordism k F Y I a₀ b₀ J0 Jinf D := by
  intro hH i hi
  have hq0 : (0 : ℚ) < (i : ℚ) + 1 / 2 := by positivity
  have hqn : (i : ℚ) + 1 / 2 < a₀ + b₀ + 1 := by
    have : (i : ℚ) + 1 ≤ a₀ + b₀ + 1 := by exact_mod_cast hi
    linarith
  obtain ⟨dC, hdC, hCf⟩ := hC hH _ hq0 hqn
  obtain ⟨dQ, hdQ, hQf⟩ := hQ hH _ hq0 hqn
  obtain ⟨dI, hdI, hIf⟩ := hI hH _ hq0 hqn
  obtain ⟨dE, hdE, hEf⟩ := hE hH
  obtain ⟨M, hMdef⟩ : ∃ M, M = dC * dQ * dI * dE := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdC hdQ) hdI) hdE
  have hd : 0 < 2 * M := by omega
  have he : (((2 * i + 1) * M : ℕ) : ℚ) = ((i : ℚ) + 1 / 2) * ((2 * M : ℕ) : ℚ) := by push_cast; ring
  have hdvd : ∀ c, c ∣ dC * dQ * dI * dE → c ∣ 2 * M := fun c hc => by rw [hMdef]; exact Dvd.dvd.mul_left hc 2
  obtain ⟨charts, hfin, hsub, hcovB, hcovW⟩ := hCf (2 * M) ((2 * i + 1) * M) (hdvd _ ⟨dQ * dI * dE, by ring⟩) hd he
  have hQA : ∀ A ∈ charts, Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A) :=
    fun A hA => hQf (2 * M) ((2 * i + 1) * M) (hdvd _ ⟨dC * dI * dE, by ring⟩) hd he A (hsub hA)
  have hq : (((2 * i + 1) * M : ℕ) : ℚ) / ((2 * M : ℕ) : ℚ) = (i : ℚ) + 1 / 2 := by
    rw [he, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hd.ne'), mul_one]
  have hle : (2 * i + 1) * M ≤ (a₀ + b₀ + 1) * (2 * M) := by
    have h2 : 2 * i + 1 ≤ 2 * (a₀ + b₀ + 1) := by omega
    calc (2 * i + 1) * M ≤ (2 * (a₀ + b₀ + 1)) * M := Nat.mul_le_mul_right M h2
      _ = (a₀ + b₀ + 1) * (2 * M) := by ring
  obtain ⟨hvarS, hmodel⟩ := space_facts_bc k F Y I a₀ b₀ J0 Jinf D hM hH (2 * M) ((2 * i + 1) * M) hd hle
  obtain ⟨hvarB, hinvB, hcohD, hinvD, hsnc⟩ :=
    base_facts_bc k F Y I a₀ b₀ J0 Jinf D hD hH hN _ hq0 hqn (2 * M) ((2 * i + 1) * M) hd charts hfin hsub hcovB
  have hdE' : dE ∣ 2 * M := hdvd _ ⟨dC * dQ * dI, by ring⟩
  refine ⟨⟨quotientAtWeight k F Y a₀ b₀ J0 Jinf ((i : ℚ) + 1 / 2), D,
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (2 * M) ((2 * i + 1) * M), charts,
    isCover_of_charts_bc k F Y I a₀ b₀ J0 Jinf D hD hS hSQ hH _ _ _ hd hq charts hfin hsub hQA hcovB hcovW,
    fun A hA => hU hH i hi (2 * M) ((2 * i + 1) * M) hd he A (hsub hA),
    hvarB, hvarS, hinvB, hcohD, hinvD, hsnc, hF hH _ hq0 hqn⟩, rfl, rfl, hmodel, ?_, ?_, ?_⟩
  · exact ⟨dI, hdI, fun d' e' hd' hd'0 he' => hIf _ _ d' e' (hdvd _ ⟨dC * dQ * dE, by ring⟩) hd' hd hd'0 he he'⟩
  · intro hi0
    subst hi0
    have he0 : (((2 * 0 + 1) * M : ℕ) : ℚ) = 1 / 2 * ((2 * M : ℕ) : ℚ) := by push_cast; ring
    refine ⟨(hEf (2 * M) ((2 * 0 + 1) * M) hdE' hd).1 he0, fun R hR => (hEf (2 * M) ((2 * 0 + 1) * M) hdE' hd).2.2.1 R ?_⟩
    have hR' : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (((0 : ℕ) : ℚ) + 1 / 2) := hR
    rwa [show ((0 : ℕ) : ℚ) + 1 / 2 = 1 / 2 by norm_num] at hR'
  · intro hlast
    have hi' : (i : ℚ) = a₀ + b₀ := by exact_mod_cast (by omega : i = a₀ + b₀)
    have heL : (((2 * i + 1) * M : ℕ) : ℚ) = ((a₀ : ℚ) + b₀ + 1 - 1 / 2) * ((2 * M : ℕ) : ℚ) := by
      push_cast; rw [hi']; ring
    refine ⟨(hEf (2 * M) ((2 * i + 1) * M) hdE' hd).2.1 heL, fun R hR => (hEf (2 * M) ((2 * i + 1) * M) hdE' hd).2.2.2 R ?_⟩
    have hR' : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf ((i : ℚ) + 1 / 2) := hR
    rwa [show (i : ℚ) + 1 / 2 = (a₀ : ℚ) + b₀ + 1 - 1 / 2 by rw [hi']; ring] at hR'

theorem levelSet_half_subset (a : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + (s : ℚ) / 2) ⊆ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ) := by
  have hs' : -1 ≤ (s : ℚ) ∧ (s : ℚ) ≤ 1 := by
    rcases hs with rfl | rfl <;> norm_num
  intro R hR
  simp only [quotientAtWeight, weightSliceSpace, Set.mem_ofPred_eq] at hR ⊢
  obtain ⟨hB, a₁, h₁, a₂, h₂, hl, hu⟩ := hR
  refine ⟨hB, a₁, h₁, a₂, h₂, ?_, ?_⟩
  · have : a₁ ≤ a := by
      by_contra hc
      have hc' : (a : ℚ) + 1 ≤ a₁ := by exact_mod_cast (by omega : a + 1 ≤ a₁)
      linarith [hs'.2]
    exact_mod_cast this
  · have : a ≤ a₂ := by
      by_contra hc
      have hc' : (a₂ : ℚ) + 1 ≤ a := by exact_mod_cast (by omega : a₂ + 1 ≤ a)
      linarith [hs'.1]
    exact_mod_cast this

theorem exists_isUnitIn_of_one_mem_spanIn (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {S : Set M} (hS : S ⊆ R) (h1 : (1 : M) ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : ∃ f ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R f := by
  classical
  unfold _root_.Desingularization.LogRegularModels.spanIn at h1
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hR
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hR ⊢
  by_contra hno
  push Not at hno
  have key : ∀ x ∈ Submodule.span R S, x ∈ R ∧ ¬ (x ∈ R ∧ x ≠ 0 ∧ x⁻¹ ∈ R) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hS hx, fun hu => hno x hx hu.1 hu.2.1 hu.2.2⟩
    | zero => exact ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨R.add_mem hx.1 hy.1, ?_⟩
      rintro ⟨-, hu0, huinv⟩
      rcases hR _ (R.mul_mem hx.1 huinv) with ⟨-, h0, hinv⟩ | ⟨-, h0, hinv⟩
      · apply hx.2
        refine ⟨hx.1, fun hx0 => h0 (by rw [hx0, zero_mul]), ?_⟩
        have e : (x + y)⁻¹ * (x * (x + y)⁻¹)⁻¹ = x⁻¹ := by
          rw [mul_inv, inv_inv, mul_comm x⁻¹, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        rw [← e]
        exact R.mul_mem huinv hinv
      · have e : y * (x + y)⁻¹ = 1 - x * (x + y)⁻¹ := by
          rw [eq_sub_iff_add_eq, ← add_mul, add_comm y x, mul_inv_cancel₀ hu0]
        rw [← e] at h0 hinv
        apply hy.2
        refine ⟨hy.1, fun hy0 => h0 (by rw [hy0, zero_mul]), ?_⟩
        have e' : (x + y)⁻¹ * (y * (x + y)⁻¹)⁻¹ = y⁻¹ := by
          rw [mul_inv, inv_inv, mul_comm y⁻¹, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        rw [← e']
        exact R.mul_mem huinv hinv
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨R.mul_mem r.2 hx.1, ?_⟩
      rintro ⟨-, h0, hinv⟩
      have hr0 : (r : M) ≠ 0 := fun hr => h0 (by rw [hr, zero_mul])
      apply hx.2
      refine ⟨hx.1, fun hx0 => h0 (by rw [hx0, mul_zero]), ?_⟩
      have e : (r : M) * ((r : M) * x)⁻¹ = x⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
      rw [← e]
      exact R.mul_mem r.2 hinv
  exact (key 1 h1).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem side_levelSet_eq [Desingularization.PerfectBaseField k] (hSide : SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    (a : ℕ) (ha1 : 1 ≤ a) (han : a < a₀ + b₀ + 1) (d e : ℕ) (hd0 : 0 < d) (he : e = a * d)
    (charts : Set (Subalgebra k L))
    (hsub : charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
    (hcov : quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ) = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    F.side charts (quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ)) s = quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + (s : ℚ) / 2) := by
  ext R
  rw [GradedExtension.side, Set.mem_ofPred_eq, GradedExtension.sideIdeal, GradedExtension.degreeIdeal]
  constructor
  · rintro ⟨hR, h1⟩
    rw [hcov] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, hA, hRA⟩ := hR
    have hloc := IdealSheaves.isLocalSubalgebra_of_mem_spec (subalgebraSpectrumProperties k) hRA
    have hSR : {f | ∃ A ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ f ∈ A ∧ ∃ n ∈ {n : ℤ | 0 < s * n}, f ∈ F.homogeneousPart n} ⊆ (R : Set L) := by
      intro f hf
      obtain ⟨B, -, hRB, hfB, -⟩ := hf
      exact Localizations.le_of_mem_spec hRB hfB
    obtain ⟨f, ⟨A', hA', hRA', hfA', m, hm, hfm⟩, hfu⟩ :=
      exists_isUnitIn_of_one_mem_spanIn k (subalgebraSpectrumProperties k) hloc hSR h1
    exact (hSide hH a ha1 han d e hd0 he A' (hsub hA') R hRA' s hs).2 ⟨f, hfA', hfu, m, hm, hfm⟩
  · intro hR
    have hR' := levelSet_half_subset k F Y a₀ b₀ J0 Jinf a s hs hR
    refine ⟨hR', ?_⟩
    rw [hcov] at hR'
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    obtain ⟨f, hfA, hfu, m, hm, hfm⟩ := (hSide hH a ha1 han d e hd0 he A (hsub hA) R hRA s hs).1 hR
    obtain ⟨-, hf0, hfinv⟩ := hfu
    unfold _root_.Desingularization.LogRegularModels.spanIn
    have e1 : (1 : L) = (⟨f⁻¹, hfinv⟩ : R) • f := by
      rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hf0]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hA, hRA, hfA, m, hm, hfm⟩)

theorem pow_mem_deg {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) {h : L} {n : ℤ}
    (hh : h ∈ F.homogeneousPart n) (q : ℕ) : h ^ q ∈ F.homogeneousPart (q * n) := by
  rw [GradedExtension.homogeneousPart, F.mem_grading_iff, HasMuWeight] at hh ⊢
  obtain ⟨g, rfl⟩ := hh
  refine ⟨g ^ q, ?_⟩
  rw [map_pow, mul_pow, ← zpow_natCast (F.gradingElement ^ n) q, ← zpow_mul, mul_comm n]

private lemma inv_mem_homogeneousPart_bc {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) {h : L} {n : ℤ}
    (hh : h ∈ F.homogeneousPart n) : h⁻¹ ∈ F.homogeneousPart (-n) := by
  rw [GradedExtension.homogeneousPart, F.mem_grading_iff, HasMuWeight] at hh ⊢
  obtain ⟨g, rfl⟩ := hh
  exact ⟨g⁻¹, by rw [map_inv₀, mul_inv, zpow_neg]⟩

theorem exists_common_weight {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (S : Set (Subalgebra k L)) (hS : S.Finite)
    (hst : ∀ A ∈ S, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ ∃ n : ℤ, n ≠ 0 ∧ h ∈ F.homogeneousPart n) :
    ∃ Nw : ℕ, 0 < Nw ∧ ∀ A ∈ S, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ h ∈ F.homogeneousPart Nw := by
  classical
  have hst' : ∀ A ∈ S, ∃ m : ℕ, 0 < m ∧ ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ h ∈ F.homogeneousPart (m : ℤ) := by
    intro A hA
    obtain ⟨h, hA', h0, hinv, n, hn0, hh⟩ := hst A hA
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · refine ⟨(-n).toNat, by omega, h⁻¹, hinv, inv_ne_zero h0, by rw [inv_inv]; exact hA', ?_⟩
      have := inv_mem_homogeneousPart_bc k F hh
      rwa [show (((-n).toNat : ℕ) : ℤ) = -n by omega]
    · refine ⟨n.toNat, by omega, h, hA', h0, hinv, ?_⟩
      rwa [show ((n.toNat : ℕ) : ℤ) = n by omega]
  choose! m hm0 hm using hst'
  refine ⟨∏ A ∈ hS.toFinset, m A, Finset.prod_pos (fun A hA => hm0 A (hS.mem_toFinset.1 hA)), ?_⟩
  intro A hA
  obtain ⟨h, hA', h0, hinv, hh⟩ := hm A hA
  obtain ⟨c, hc⟩ : m A ∣ ∏ B ∈ hS.toFinset, m B := Finset.dvd_prod_of_mem m (hS.mem_toFinset.2 hA)
  refine ⟨h ^ c, A.pow_mem hA' c, pow_ne_zero c h0, ?_, ?_⟩
  · rw [← inv_pow]
    exact A.pow_mem hinv c
  · rw [hc]
    have := pow_mem_deg k F hh c
    rwa [show ((c : ℤ) * ((m A : ℕ) : ℤ)) = ((m A * c : ℕ) : ℤ) by push_cast; ring] at this

theorem wall_of_charts [Desingularization.PerfectBaseField k] (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D)
    (hQ : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D) (hS : HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D) (hSQ : QuotientSaturated k F Y I a₀ b₀ J0 Jinf D)
    (hSide : SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D) (hM : WeightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D)
    (hO : UnitOffBoundary k F Y I a₀ b₀ J0 Jinf D) (hF : FreeWhereBoundaryTrivial k F Y I a₀ b₀ J0 Jinf D)
    (hSB : SideQuotientsAreBlowups k F Y I a₀ b₀ J0 Jinf D) (hA : DegreeIdealsNonzero k F Y I a₀ b₀ J0 Jinf D)
    (hN : SlicesNonempty k F Y I a₀ b₀ J0 Jinf D) (hAO : DegreeIdealsTrivialOffBoundary k F Y I a₀ b₀ J0 Jinf D) : WallCrossing k F Y I a₀ b₀ J0 Jinf D := by
  intro hH a ha1 han Cm Cp hCmb hCpb hCmD hCpD hmM hmP hCmS hCpS
  have hq0 : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hqn : (a : ℚ) < a₀ + b₀ + 1 := by exact_mod_cast han
  obtain ⟨dC, hdC, hCf⟩ := hC hH _ hq0 hqn
  obtain ⟨dQ, hdQ, hQf⟩ := hQ hH _ hq0 hqn
  obtain ⟨M, hMdef⟩ : ∃ M, M = dC * dQ := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; exact Nat.mul_pos hdC hdQ
  have he : ((a * M : ℕ) : ℚ) = (a : ℚ) * (M : ℚ) := by push_cast; ring
  obtain ⟨charts, hfin, hsub, hcovB, hcovW⟩ := hCf M (a * M) (by rw [hMdef]; exact Dvd.intro _ rfl) hM0 he
  have hQA : ∀ A ∈ charts, Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A) :=
    fun A hA => hQf M (a * M) (by rw [hMdef]; exact Dvd.intro_left _ rfl) hM0 he A (hsub hA)
  have hq : ((a * M : ℕ) : ℚ) / (M : ℚ) = a := by
    rw [he, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hM0.ne'), mul_one]
  have hle : a * M ≤ (a₀ + b₀ + 1) * M := Nat.mul_le_mul_right M han.le
  obtain ⟨hvarS, hmodel⟩ := space_facts_bc k F Y I a₀ b₀ J0 Jinf D hM hH M (a * M) hM0 hle
  obtain ⟨hvarB, hinvB, hcohD, hinvD, hsnc⟩ :=
    base_facts_bc k F Y I a₀ b₀ J0 Jinf D hD hH hN _ hq0 hqn M (a * M) hM0 charts hfin hsub hcovB
  have hcover := isCover_of_charts_bc k F Y I a₀ b₀ J0 Jinf D hD hS hSQ hH _ M (a * M) hM0 hq charts hfin hsub hQA hcovB hcovW
  obtain ⟨N₀, hN₀, hSBf⟩ := hSB hH a ha1 han M (a * M) hM0 rfl charts hfin hsub hcovB hcovW
  obtain ⟨M', hM', hMf⟩ := one_mem_chartIdeal_of_half_integer_slice k F Y I a₀ b₀ J0 Jinf D hD hSide hH a ha1 han M (a * M) hM0 rfl
    charts hfin hsub hcovB
  have hfinC : (Cm.charts ∪ Cp.charts).Finite := by
    obtain ⟨h1, -⟩ := Cm.cover
    obtain ⟨h2, -⟩ := Cp.cover
    exact h1.union h2
  obtain ⟨Nc, hNc, hNcf⟩ := exists_common_weight k F (Cm.charts ∪ Cp.charts) hfinC
    (fun A hA => hA.elim (Cm.exists_homogeneous_unit A) (Cp.exists_homogeneous_unit A))
  have hNw : 0 < Nc * (N₀ * M') := Nat.mul_pos hNc (Nat.mul_pos hN₀ hM')
  obtain ⟨d₁, hd₁, hd₁f⟩ := hSBf (Nc * (N₀ * M')) hNw ⟨Nc * M', by ring⟩
  obtain ⟨dp, hdp, hCpSf⟩ := hCpS
  obtain ⟨dm, hdm, hCmSf⟩ := hCmS
  have hplus : Cp.space = _root_.Desingularization.LogRegularModels.normalizedBlowup
      (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) M (a * M))
      (weightIdeal F charts ((Nc * (N₀ * M') : ℕ) : ℤ)) := by
    have hpos : 0 < 2 * (d₁ * dp) := by have := Nat.mul_pos hd₁ hdp; omega
    have hep : (((2 * a + 1) * (d₁ * dp) : ℕ) : ℚ) = ((a : ℚ) + 1 / 2) * ((2 * (d₁ * dp) : ℕ) : ℚ) := by push_cast; ring
    rw [hCpSf _ _ ⟨2 * d₁, by ring⟩ hpos hep]
    exact (hd₁f _ _ ⟨2 * dp, by ring⟩ hpos).1 hep
  have hminus : Cm.space = _root_.Desingularization.LogRegularModels.normalizedBlowup
      (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) M (a * M))
      (weightIdeal F charts (-((Nc * (N₀ * M') : ℕ) : ℤ))) := by
    have hpos : 0 < 2 * (d₁ * dm) := by have := Nat.mul_pos hd₁ hdm; omega
    have hem : (((2 * a - 1) * (d₁ * dm) : ℕ) : ℚ) = ((a : ℚ) - 1 / 2) * ((2 * (d₁ * dm) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hCmSf _ _ ⟨2 * d₁, by ring⟩ hpos hem]
    exact (hd₁f _ _ ⟨2 * dm, by ring⟩ hpos).2 hem
  refine ⟨⟨quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ), D,
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) M (a * M), charts, Cm, Cp, hcover,
    hvarB, hvarS, hinvB, hcohD, hinvD, hsnc, ?_, ?_, hCmD, hCpD,
    fun R hR h1 => hO hH _ hq0 hqn R hR h1, fun R hR h1 => hF hH _ hq0 hqn R hR h1,
    Nc * (N₀ * M'), hNw, ?_, ?_, hplus, hminus,
    fun l R0 hR0 => hA hH a ha1 han M (a * M) hM0 rfl charts hsub hcovW l R0 hR0,
    fun l R0 hR0 h1 => hAO hH a ha1 han M (a * M) hM0 rfl charts hsub hcovW l R0 hR0 h1,
    hmodel, hmM, hmP⟩, rfl, rfl, rfl, rfl⟩
  · show Cm.base = _
    rw [hCmb, side_levelSet_eq k F Y I a₀ b₀ J0 Jinf D hSide hH a ha1 han M (a * M) hM0 rfl charts hsub hcovB (-1) (Or.inr rfl),
      show (a : ℚ) + ((-1 : ℤ) : ℚ) / 2 = a - 1 / 2 by push_cast; ring]
  · show Cp.base = _
    rw [hCpb, side_levelSet_eq k F Y I a₀ b₀ J0 Jinf D hSide hH a ha1 han M (a * M) hM0 rfl charts hsub hcovB 1 (Or.inl rfl),
      show (a : ℚ) + ((1 : ℤ) : ℚ) / 2 = a + 1 / 2 by norm_num]
  · intro A hA
    obtain ⟨h, hA', h0, hinv, hh⟩ := hNcf A hA
    refine ⟨h ^ (N₀ * M'), A.pow_mem hA' _, pow_ne_zero _ h0, by rw [← inv_pow]; exact A.pow_mem hinv _, ?_⟩
    have := pow_mem_deg k F hh (N₀ * M')
    rwa [show (((N₀ * M' : ℕ) : ℤ) * ((Nc : ℕ) : ℤ)) = ((Nc * (N₀ * M') : ℕ) : ℤ) by push_cast; ring] at this
  · refine ⟨fun R hR => ?_, fun R hR => ?_⟩
    · have hR' : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + ((1 : ℤ) : ℚ) / 2) := by
        rw [show (a : ℚ) + ((1 : ℤ) : ℚ) / 2 = a + 1 / 2 by norm_num, ← hCpb]
        exact hR
      have := hMf (Nc * (N₀ * M')) ⟨Nc * N₀, by ring⟩ 1 (Or.inl rfl) R hR'
      rwa [one_mul] at this
    · have hR' : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + ((-1 : ℤ) : ℚ) / 2) := by
        rw [show (a : ℚ) + ((-1 : ℤ) : ℚ) / 2 = a - 1 / 2 by push_cast; ring, ← hCmb]
        exact hR
      have := hMf (Nc * (N₀ * M')) ⟨Nc * N₀, by ring⟩ (-1) (Or.inr rfl) R hR'
      rwa [neg_one_mul] at this

end

theorem blowup_assembly : LinksFromSteps k := by
  intro h _ K L _ _ _ _ F Y I a₀ b₀ J0 Jinf D
  haveI : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  obtain ⟨-, hD, hC, hQ, hS, hSide, hU, hE, hM, hO, hSQ, hF, hSB, hA, hI, hN, hAO⟩ := h K L F Y I a₀ b₀ J0 Jinf D
  exact ⟨chamber_of_charts k F Y I a₀ b₀ J0 Jinf D hD hC hQ hS hSQ hU hE hM hF hI hN,
    wall_of_charts k F Y I a₀ b₀ J0 Jinf D hD hC hQ hS hSQ hSide hM hO hF hSB hA hN hAO⟩

end Desingularization.WeakFactorization.BirationalCobordism
