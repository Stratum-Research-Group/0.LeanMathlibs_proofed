import Desingularization.WeakFactorization.WallCrossing.BoundaryConditions
import Desingularization.WeakFactorization.Gluing.SideCanonical
import Desingularization.WeakFactorization.Gluing.PullbackUnits
import Desingularization.WeakFactorization.Gluing.RelativeModels
import Desingularization.WeakFactorization.ToricTowers.ToroidalizingTower
import Desingularization.WeakFactorization.ToricTowers.CentersAvoidBoundary
import Desingularization.WeakFactorization.SimpleNormalCrossings.OfToric
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
import Desingularization.WeakFactorization.ChamberResolutionModel.ChamberBoundary
import Desingularization.WeakFactorization.ToroidalFans.AwayFromComponents
import Desingularization.WeakFactorization.LogChartChanges.PermissibleBlowupSnc
import Desingularization.WeakFactorization.MonomialTowers.Towers
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing.SideModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates R'' R') (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    _root_.Desingularization.LogRegularModels.Dominates R'' R := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at *
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem one_mem_radical_iff {R : Subalgebra k K} {I : Set K} : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R I ↔ (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R I := by
  unfold _root_.Desingularization.LogRegularModels.radical
  constructor
  · rintro ⟨-, n, hn⟩
    rw [one_pow] at hn
    exact hn
  · intro h
    refine ⟨R.one_mem, 1, ?_⟩
    rw [one_pow]
    exact h

private theorem one_mem_radical_of_mem {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ I) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R I := by
  rw [one_mem_radical_iff]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span h

private theorem span_span (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

private theorem one_mem_pull_of_one_mem_radical {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback W J R)) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W J R := by
  rw [one_mem_radical_iff] at h
  unfold _root_.Desingularization.LogRegularModels.pullback at h ⊢
  rw [span_span] at h
  exact h

private theorem one_mem_ideal_of_one_mem_radical {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (J R)) : (1 : K) ∈ J R := by
  obtain ⟨⟨s, -, -, hs, hWeq⟩, -⟩ := hW
  have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hWeq ▸ hR
  rw [Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ W := by
    rw [hWeq]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hJ
  obtain ⟨S, -, -, -, hS⟩ := hJ A (hs A hA) hsub
  rw [hS R hRA] at h ⊢
  rw [one_mem_radical_iff, span_span] at h
  exact h

private theorem span_span_singleton_of_le {R0 R' : Subalgebra k K} (hle : R0 ≤ R') (g : K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R0 {g}) = _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr ⟨⟨a, hle a.2⟩, rfl⟩
  · apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span hx

theorem principal_pull [Desingularization.PerfectBaseField k] {Y X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y)
    (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D R) : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D) R := by
  intro R' hR'
  obtain ⟨R0, hR0, hdom⟩ := hXY R' hR'
  have hloc := Desingularization.WeakFactorization.Gluing.isLocal_of_mem_variety
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) hX hR'
  have huniq : ∀ R1 ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = R0 := fun R1 hR1 h1 =>
    Desingularization.WeakFactorization.MonomialTowers.TowerComposition.eq_of_dominates_both hY hR1 hR0 hloc h1 hdom
  obtain ⟨g, hg⟩ := hpr R0 hR0
  refine ⟨g, ?_⟩
  rw [Desingularization.WeakFactorization.ToricDomination.pullback_eq_span_of_unique_dominated hR0 hdom huniq, hg]
  exact span_span_singleton_of_le hdom.1 g

end

private theorem exists_wall_point_dominated {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (S : Desingularization.WeakFactorization.ToricTowers.WallSideData k K L) {Rt : Subalgebra k K} (h : Rt ∈ S.weightedSpace) : ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates Rt x := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

end Desingularization.WeakFactorization.WallCrossing.SideModels

namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCrossing.SideModels

universe u

theorem side_canonical (k : Type u) [Field k] : SideCanonicalWithBoundary k := by
  unfold SideCanonicalWithBoundary
  intro K L _ _ _ _ _ S D₂ hadm hwd hY hI hmod hreg hcham hD₂c hD₂p hone
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hPB := Desingularization.WeakFactorization.LogChartChanges.snc_normalizedBlowup_of_permissible k
  obtain ⟨T, hTsp, hTone, -, -, -, hTlast⟩ :=
    Desingularization.WeakFactorization.ToricTowers.exists_toroidalizing_tower k K L S hadm hwd hI hY hmod hreg
  have hA := hadm
  obtain ⟨-, hbd, -, -, hchw, hcr, hwm⟩ := hA
  obtain ⟨hXn, hXc, hXsnc, hXpr, ⟨J0, hJ0c, hXeq, hJ0one⟩, -, -⟩ := hcr
  obtain ⟨hWn, hDtc, -, -, -, -, hWdc, -, hrad, -⟩ := hwm
  have hCn := S.chamber.isVariety_space
  have hWalln := S.wallSpace.isVariety_space
  have hside : S.wallSpace.minus = S.chamber ∨ S.wallSpace.plus = S.chamber := by
    unfold Desingularization.WeakFactorization.ToricTowers.WallSideData.chamber
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  
  have hdivA : ∀ Rt ∈ S.weightedSpace,
      1 ∈ _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
        (Desingularization.WeakFactorization.weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts
          S.wallSpace.boundary S.bound') Rt → 1 ∈ S.divisorAbove Rt := by
    intro Rt hRt h1
    apply SideModels.one_mem_ideal_of_one_mem_radical hWn hDtc hRt
    rw [hrad Rt hRt]
    exact SideModels.one_mem_radical_of_mem h1
  have hdivB : ∀ Rt ∈ S.weightedSpace, 1 ∈ S.divisorAbove Rt →
      1 ∈ _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
        (Desingularization.WeakFactorization.weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts
          S.wallSpace.boundary S.bound') Rt := by
    intro Rt hRt h1
    apply SideModels.one_mem_pull_of_one_mem_radical
    rw [← hrad Rt hRt]
    exact SideModels.one_mem_radical_of_mem h1
  have hDZc := Desingularization.WeakFactorization.Gluing.isIdeal_pull_of_over S.wallSpace.space S.chamber.space
    (Desingularization.WeakFactorization.weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts
      S.wallSpace.boundary S.bound') hWalln hWdc hCn hchw
  have hTover : S.LiesOver T.last := by
    intro R hR
    obtain ⟨Rt, hRt, hd⟩ := (hTlast R hR).1
    obtain ⟨x, hx, hd2⟩ := SideModels.exists_wall_point_dominated S hRt
    exact ⟨x, hx, SideModels.dominates_trans hd hd2⟩
  
  obtain ⟨J₁, hJ₁c, hJ₁one, hJ₁eq⟩ :=
    Desingularization.WeakFactorization.ToroidalFans.away_from_components k K S.chamber.space
      (_root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
        (Desingularization.WeakFactorization.weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts
          S.wallSpace.boundary S.bound'))
      (T.length + 1) (Fin.cons S.chamber.space T.spaces) (Fin.cons J0 T.centers) hCn hDZc (by rw [Fin.cons_zero])
      (by
        intro i
        refine Fin.cases ?_ (fun q => ?_) i
        · simp only [Fin.castSucc_zero, Fin.cons_zero]
          refine ⟨hCn, hJ0c, ?_, ?_⟩
          · intro R1 hR1 h
            have h1 := Desingularization.WeakFactorization.Gluing.one_mem_pull_of_one_mem_pull_pull
              S.wallSpace.space S.chamber.space S.chamber.space _ R1 hWalln hWdc hCn hCn hR1 h
            exact hJ0one R1 hR1 (fun A hA hR1A R' hR' hle =>
              Desingularization.WeakFactorization.ChamberResolutionModel.one_mem_chamber_boundary_of_one_mem_pull
                S.fieldMap S.baseSpace S.centerIdeal S.wallSpace S.chamber S.bound' hbd hside R1 hR1 h1 A hA hR1A R' hR' hle)
          · rw [Fin.cons_succ, T.space_zero]
            exact hXeq
        · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
          refine ⟨(hTsp q.castSucc).2, (T.permissible q).1.1, ?_, T.blowup q⟩
          intro R hR h
          have h1 := Desingularization.WeakFactorization.Gluing.one_mem_pull_of_one_mem_pull_pull
            S.wallSpace.space S.chamber.space (T.spaces q.castSucc) _ R hWalln hWdc hCn (hTsp q.castSucc).2 hR h
          exact Desingularization.WeakFactorization.ToricTowers.centers_avoid_boundary k K L S T _ hadm hWdc hTsp hTover
            (fun R hR => ⟨(hTlast R hR).1, (hTlast R hR).2.2⟩) hdivA q R hR h1)
  have hlast : T.last = _root_.Desingularization.LogRegularModels.normalizedBlowup S.chamber.space J₁ := by
    rw [← hJ₁eq, ← Fin.succ_last, Fin.cons_succ]
    rfl
  
  obtain ⟨hJc, hJone, hJeq⟩ := Desingularization.WeakFactorization.Gluing.relative_model_of_over
    S.chamber.space S.weightedSpace
    (_root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
      (Desingularization.WeakFactorization.weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts
        S.wallSpace.boundary S.bound'))
    J₁ S.divisorAbove hCn hDZc hJ₁c (hlast ▸ (hTsp (Fin.last _)).2) hWn hcham
    (by
      rw [← hlast]
      intro R hR
      exact (hTlast R hR).1)
    hJ₁one
    (by
      intro R hR h
      exact Desingularization.WeakFactorization.Gluing.one_mem_pull_pull_of_one_mem_pull
        S.wallSpace.space S.chamber.space S.weightedSpace _ R hWalln hWdc hCn hchw hWn hR (hcham R hR) (hdivB R hR h))
  have hZ : _root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace
      (_root_.Desingularization.LogRegularModels.pullback S.chamber.space J₁) = T.last := by
    rw [hJeq, hlast]
  
  have hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver S.restrictedSpace S.baseSpace := by
    obtain ⟨J', -, -, hJ'⟩ := id hmod
    intro R hR
    rw [hJ'] at hR
    obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR
    exact ⟨R0, hR0, hd⟩
  have hSnc : Desingularization.WeakFactorization.MonomialTowers.SncSpace S.restrictedSpace S.restrictedDivisor :=
    ⟨hXn, hXc, hXpr, hXsnc⟩
  have hprinc := SideModels.principal_pull hY hXn hXY hD₂p
  refine ⟨_root_.Desingularization.LogRegularModels.pullback S.chamber.space J₁, hJc, hJone, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ]
    exact (hTsp (Fin.last _)).1
  · rw [hZ]
    exact (hTsp (Fin.last _)).2
  · rw [hZ]
    exact Desingularization.WeakFactorization.MonomialTowers.towers_change_principal_boundary k hPB K S.baseSpace
      S.centerIdeal D₂ S.restrictedSpace S.restrictedDivisor T hY hI hD₂c hmod hSnc hprinc hone hTone
  · rw [hZ]
    intro R hR
    obtain ⟨C, hC⟩ := ((Desingularization.WeakFactorization.MonomialTowers.tower_invariants_principal_boundary hPB T
      hY hXY hSnc hprinc hone (Fin.last _)).1.snc R hR)
    exact ⟨Desingularization.WeakFactorization.SimpleNormalCrossings.logCoordinatesOfRadicalEq C
      (hTlast R hR).2.2.symm, hC⟩
  · rw [hZ]
    intro R' hR' R hR hd
    exact (hTlast R' hR').2.1 R hR hd

end Desingularization.WeakFactorization.WallCrossing
