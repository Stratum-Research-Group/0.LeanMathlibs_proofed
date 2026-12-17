import Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange.LogCoordinates
import Desingularization.WeakFactorization.MonomialTowers.ZigzagOfPermissibleTower
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]

theorem ideal_subset_nonunits_of_one_notMem {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D) {R : Subalgebra k K} (hR : R ∈ X)
    (h1 : (1 : K) ∉ D R) : D R ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
  intro f hf
  refine ⟨SemistableReduction.SchemeModels.ValuationCenters.idl_subset hX hD hR hf, fun hu => h1 ?_⟩
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem hA
  obtain ⟨S, -, -, -, hSpan⟩ := hD A (hs A hA) hsub
  rw [hSpan R hRA] at hf ⊢
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
  obtain ⟨-, hf0, hfi⟩ := hu
  unfold _root_.Desingularization.LogRegularModels.spanIn at hf ⊢
  have := Submodule.smul_mem (Submodule.span (↥R) S) (⟨f⁻¹, hfi⟩ : R) hf
  rw [Subalgebra.smul_def] at this
  simpa [inv_mul_cancel₀ hf0] using this

private theorem towers_mul_mem_nonUnits {S : Subalgebra k K} {r a : K} (hr : r ∈ S)
    (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits S) : r * a ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
  refine ⟨S.mul_mem hr ha.1, fun hu => ha.2 ⟨ha.1, ?_, ?_⟩⟩
  · rintro rfl
    exact hu.2.1 (by simp)
  · have hr0 : r ≠ 0 := by
      rintro rfl
      exact hu.2.1 (by simp)
    have e : a⁻¹ = r * (r * a)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    rw [e]
    exact S.mul_mem hr hu.2.2

private theorem towers_add_mem_nonUnits {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {a b : K}
    (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits S) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits S) : a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
  refine ⟨S.add_mem ha.1 hb.1, fun hu => ?_⟩
  obtain ⟨-, hu0, hui⟩ := hu
  rcases hS _ (S.mul_mem hui ha.1) with h | h
  · exact (towers_mul_mem_nonUnits hui ha).2 h
  · have e : 1 - (a + b)⁻¹ * a = (a + b)⁻¹ * b := by
      field_simp
      ring
    rw [e] at h
    exact (towers_mul_mem_nonUnits hui hb).2 h

private theorem towers_spanIn_subset_nonUnits {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {T : Set K}
    (hT : T ⊆ _root_.Desingularization.LogRegularModels.nonUnits S) : _root_.Desingularization.LogRegularModels.spanIn S T ⊆ _root_.Desingularization.LogRegularModels.nonUnits S := by
  intro x hx
  change x ∈ Submodule.span S T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact ⟨S.zero_mem, fun h => h.2.1 rfl⟩
  | add a b _ _ ha hb => exact towers_add_mem_nonUnits hS ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def]
    exact towers_mul_mem_nonUnits r.2 ha

private theorem towers_spanIn_subset {R R' : Subalgebra k K} (h : R ≤ R') {S T : Set K}
    (hST : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' T
  induction hx using Submodule.span_induction with
  | mem y hy => exact hST hy
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha =>
    have hm := Submodule.smul_mem (Submodule.span R' T) (⟨r, h r.2⟩ : R') ha
    rw [Subalgebra.smul_def] at hm ⊢
    exact hm

private theorem towers_subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S :=
  fun _ hx => Submodule.subset_span hx

private theorem towers_eq_of_dominates {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {S R₁ R₂ : Subalgebra k K} (hS : IsLocalSubalgebra S) (h₁ : R₁ ∈ W) (h₂ : R₂ ∈ W)
    (d₁ : _root_.Desingularization.LogRegularModels.Dominates S R₁) (d₂ : _root_.Desingularization.LogRegularModels.Dominates S R₂) : R₁ = R₂ := by
  obtain ⟨O, hO, dO⟩ := AwaySubalgebras.exists_isValuationSubalgebra_dominates hS
  exact hW.2 R₁ h₁ R₂ h₂ O hO (Localizations.dominates_trans dO d₁) (Localizations.dominates_trans dO d₂)

private theorem towers_pullback_eq {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S Q : Subalgebra k K} (hS : IsLocalSubalgebra S) (hQ : Q ∈ W)
    (hd : _root_.Desingularization.LogRegularModels.Dominates S Q) : _root_.Desingularization.LogRegularModels.pullback W D S = _root_.Desingularization.LogRegularModels.spanIn S (D Q) := by
  have e : {f | ∃ Q' ∈ W, _root_.Desingularization.LogRegularModels.Dominates S Q' ∧ f ∈ D Q'} = D Q := by
    ext f
    constructor
    · rintro ⟨Q', hQ', hd', hf⟩
      rwa [towers_eq_of_dominates hW hS hQ' hQ hd' hd] at hf
    · intro hf
      exact ⟨Q, hQ, hd, hf⟩
  show _root_.Desingularization.LogRegularModels.spanIn S {f | ∃ Q' ∈ W, _root_.Desingularization.LogRegularModels.Dominates S Q' ∧ f ∈ D Q'} = _
  rw [e]

theorem tower_invariants_principal_boundary (hP : PermissibleBlowup k) {Y X : _root_.Desingularization.LogRegularModels.Model k K} {D₂ π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y)
    (hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y) (hS : SncSpace X π) (hpr : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D₂) R)
    (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π (_root_.Desingularization.LogRegularModels.pullback Y D₂)) :
    ∀ i, SncSpace (T.spaces i) (T.divisors i) ∧ Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (T.spaces i) Y ∧ (∀ R ∈ T.spaces i, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) ∧
      Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i) (T.divisors i) (_root_.Desingularization.LogRegularModels.pullback Y D₂) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [T.5, T.6]
    exact ⟨hS, hXY, hpr, hO⟩
  | succ i ih =>
    obtain ⟨hSi, hLi, hPi, hOi⟩ := ih
    have hperm := T.9 i
    rw [T.7 i, T.8 i]
    have hSnc := (hP K _ _ _ hSi hperm).1
    refine ⟨hSnc, ?_, ?_, ?_⟩
    · intro R' hR'
      obtain ⟨R₀, hR₀, hd⟩ := LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR'
      obtain ⟨Q, hQ, hdQ⟩ := hLi R₀ hR₀
      exact ⟨Q, hQ, Localizations.dominates_trans hd hdQ⟩
    · intro R' hR'
      obtain ⟨R₀, hR₀, hd⟩ := LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR'
      obtain ⟨Q, hQ, hdQ⟩ := hLi R₀ hR₀
      have hl' := TowerComposition.isLocal_of_mem hSnc.is_variety hR'
      have hl₀ := TowerComposition.isLocal_of_mem hSi.is_variety hR₀
      obtain ⟨g, hg⟩ := hPi R₀ hR₀
      rw [towers_pullback_eq hY hl₀ hQ hdQ] at hg
      refine ⟨g, ?_⟩
      rw [towers_pullback_eq hY hl' hQ (Localizations.dominates_trans hd hdQ)]
      apply Set.Subset.antisymm
      · refine towers_spanIn_subset le_rfl (fun y hy => ?_)
        have hy' : y ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ {g} := hg ▸ towers_subset_spanIn R₀ _ hy
        exact towers_spanIn_subset hd.1 (towers_subset_spanIn R' {g}) hy'
      · refine towers_spanIn_subset le_rfl (fun y hy => ?_)
        have hy' : y ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ (D₂ Q) := hg.symm ▸ towers_subset_spanIn R₀ {g} hy
        exact towers_spanIn_subset hd.1 (towers_subset_spanIn R' (D₂ Q)) hy'
    · intro R' hR' h1
      obtain ⟨R₀, hR₀, hd⟩ := LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR'
      obtain ⟨Q, hQ, hdQ⟩ := hLi R₀ hR₀
      have hl' := TowerComposition.isLocal_of_mem hSnc.is_variety hR'
      have hl₀ := TowerComposition.isLocal_of_mem hSi.is_variety hR₀
      by_cases hπ : (1 : K) ∈ T.divisors i.castSucc R₀
      · have h₀ := hOi R₀ hR₀ hπ
        rw [towers_pullback_eq hY hl₀ hQ hdQ] at h₀
        rw [towers_pullback_eq hY hl' hQ (Localizations.dominates_trans hd hdQ)]
        exact towers_spanIn_subset hd.1 (towers_subset_spanIn R' _) h₀
      · exfalso
        have hnu := ideal_subset_nonunits_of_one_notMem hSi.is_variety hSi.is_ideal hR₀ hπ
        have hCR := (hperm.1.2 R₀ hR₀).1
        rw [towers_pullback_eq hSi.is_variety hl' hR₀ hd] at h1
        have hsub : mulIdeal (T.divisors i.castSucc) (T.centers i) R₀ ⊆ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          intro f hf
          unfold mulIdeal at hf
          refine hd.2 (towers_spanIn_subset_nonUnits hl₀ ?_ hf)
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [mul_comm]
          exact towers_mul_mem_nonUnits (hCR hb) (hnu ha)
        exact (towers_spanIn_subset_nonUnits hl' hsub h1).2 ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩

end

private theorem towers_zigzag_ends {K : Type u} [Field K] [Algebra k K] {Y X Z : _root_.Desingularization.LogRegularModels.Model k K}
    {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : Zigzag Y I X Z) :
    Z = X ∨ (IsModel Y I X ∧ IsRegularSpace X ∧ IsModel Y I Z ∧ IsRegularSpace Z) := by
  rcases Relation.ReflTransGen.cases_tail h with hZ | ⟨c, -, hcZ⟩
  · exact Or.inl hZ
  · right
    rcases Relation.ReflTransGen.cases_head h with hXZ | ⟨c', hXc, -⟩
    · subst hXZ
      exact ⟨hcZ.2.1, hcZ.2.2.2.1, hcZ.2.1, hcZ.2.2.2.1⟩
    · exact ⟨hXc.1, hXc.2.2.1, hcZ.2.1, hcZ.2.2.2.1⟩

theorem towers_change_principal_boundary : TowerZigzagWithDivisor k := by
  intro hP K _ _ Y I D₂ X π T hY hI hD₂ hM hS hpr hO hT
  have hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y := by
    obtain ⟨J, -, -, rfl⟩ := hM
    intro R hR
    exact LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR
  have inv := tower_invariants_principal_boundary hP T hY hXY hS hpr hO
  have key : ∀ j (hj : j ≤ T.length), Zigzag Y I X (T.spaces ⟨j, by omega⟩) := by
    intro j hj
    let T' : BlowupTower X π :=
      ⟨j, fun m => T.spaces ⟨m, by omega⟩, fun m => T.divisors ⟨m, by omega⟩,
        fun m => T.centers ⟨m, by omega⟩, (congrArg T.spaces (Fin.ext rfl)).trans T.5,
        (congrArg T.divisors (Fin.ext rfl)).trans T.6, fun m => T.7 ⟨m, by omega⟩,
        fun m => T.8 ⟨m, by omega⟩, fun m => T.9 ⟨m, by omega⟩⟩
    exact zigzag_of_permissible_tower k hP K Y I X π T' hY hI hM hS (fun m => hT ⟨m, lt_of_lt_of_le (m.2 : (m : ℕ) < j) hj⟩)
  have chain : ∀ j (hj : j ≤ T.length),
      ZigzagWithBoundary Y I D₂ X (T.spaces ⟨j, by omega⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : T.spaces ⟨0, by omega⟩ = X := (congrArg T.spaces (Fin.ext rfl)).trans T.5
      rw [h0]
      exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      by_cases hAB : T.spaces ⟨j + 1, by omega⟩ = T.spaces ⟨j, by omega⟩
      · rw [hAB]
        exact ihj
      have hmr : IsModel Y I (T.spaces ⟨j, by omega⟩) ∧ IsRegularSpace (T.spaces ⟨j, by omega⟩) ∧
          IsModel Y I (T.spaces ⟨j + 1, by omega⟩) ∧ IsRegularSpace (T.spaces ⟨j + 1, by omega⟩) := by
        rcases towers_zigzag_ends k (key j (by omega)) with hA | ⟨mX, rX, mA, rA⟩ <;>
          rcases towers_zigzag_ends k (key (j + 1) hj) with hB | ⟨mX', rX', mB, rB⟩
        · exact absurd (hB.trans hA.symm) hAB
        · rw [hA]
          exact ⟨mX', rX', mB, rB⟩
        · rw [hB]
          exact ⟨mA, rA, mX, rX⟩
        · exact ⟨mA, rA, mB, rB⟩
      obtain ⟨hSj, hLj, hPj, hOj⟩ := inv ⟨j, by omega⟩
      have hDj : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (T.spaces ⟨j, by omega⟩)
          (_root_.Desingularization.LogRegularModels.pullback Y D₂) :=
        ((ChartProperties.idealSheafAxioms k).pull_idl hY
          (NormalizedBlowupModelProperties.isOpenSubspace_self hSj.is_variety) hLj hD₂).1
      have hC := PrincipalBoundaryChange.permissible_of_principal_boundary hSj hDj hPj hOj (T.9 ⟨j, by omega⟩)
      refine Relation.ReflTransGen.tail ihj ⟨hmr.1, hmr.2.2.1, hmr.2.1, hmr.2.2.2, Or.inl ?_⟩
      exact ⟨T.centers ⟨j, by omega⟩, hC, hT ⟨j, by omega⟩, T.7 ⟨j, by omega⟩⟩
  exact chain T.length le_rfl

end Desingularization.WeakFactorization.MonomialTowers
