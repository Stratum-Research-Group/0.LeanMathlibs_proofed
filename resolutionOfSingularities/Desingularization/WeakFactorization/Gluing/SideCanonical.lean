import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Gluing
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
    simpa using hn
  · intro h
    exact ⟨R.one_mem, 1, by simpa using h⟩

private theorem one_mem_radical_of_mem {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ I) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R I := by
  refine one_mem_radical_iff.mpr ?_
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span h

private theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

private theorem one_mem_pull_of_one_mem_radical {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback W J R)) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W J R := by
  have h' := one_mem_radical_iff.mp h
  simp only [_root_.Desingularization.LogRegularModels.pullback] at h' ⊢
  rwa [spanIn_spanIn] at h'

private theorem one_mem_of_one_mem_radical {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (J R)) : (1 : K) ∈ J R := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hW
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hJ
  obtain ⟨⟨s, -, -, hA, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ W := by
    rw [hWs]
    exact Set.subset_biUnion_of_mem (u := _root_.Desingularization.LogRegularModels.spec) hAs
  obtain ⟨S, -, -, -, hS⟩ := hJ A (hA A hAs) hsub
  have h' := one_mem_radical_iff.mp h
  rw [hS R hRA] at h' ⊢
  rwa [spanIn_spanIn] at h'

end

private theorem exists_dominated_of_mem_weighted {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (S : Desingularization.WeakFactorization.ToricTowers.WallSideData k K L) {Rt : Subalgebra k K} (h : Rt ∈ S.weightedSpace) : ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates Rt x := by
  unfold Desingularization.WeakFactorization.ToricTowers.WallSideData.weightedSpace weightedModel
    _root_.Desingularization.LogRegularModels.normalizedBlowup at h
  obtain ⟨R, hR, -, -, -, -, -, -, hD⟩ := h
  exact ⟨R, hR, hD⟩

theorem side_canonical_of
    (hTE : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.ToricOutcome.{u} k)
    (hCO : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.CentersOff.{u} k)
    (hST : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.SncOfToric.{u} k)
    (hCK : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.GoodChartOfIsChartAt.{u} k)
    (hXD : Desingularization.WeakFactorization.ChamberDivisorTrivialAwayFromWall.{u})
    (hOC : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToroidalFans.CentersOffComponents.{u} k)
    (hPV : PullbackIdealOnVariety.{u}) (hPP : PullbackPullbackUnit.{u}) (hPP' : PullbackPullbackUnit'.{u}) (hRM : RelativeModelIsVariety.{u}) :
    CanonicalSides.{u} := by
  unfold CanonicalSides
  intro k K L _ _ _ _ _ _ S hA hWD hBn hBc hMod hReg hDom
  unfold PullbackIdealOnVariety at hPV
  unfold PullbackPullbackUnit at hPP
  unfold PullbackPullbackUnit' at hPP'
  unfold RelativeModelIsVariety at hRM
  unfold Desingularization.WeakFactorization.ChamberDivisorTrivialAwayFromWall at hXD
  have hTEk := hTE k
  have hCOk := hCO k
  have hSTk := hST k
  have hCKk := hCK k
  have hOCk := hOC k
  unfold Desingularization.WeakFactorization.ToricTowers.ToricOutcome at hTEk
  unfold Desingularization.WeakFactorization.ToricTowers.CentersOff at hCOk
  unfold Desingularization.WeakFactorization.ToricTowers.SncOfToric at hSTk
  unfold Desingularization.WeakFactorization.ToricTowers.GoodChartOfIsChartAt at hCKk
  unfold Desingularization.WeakFactorization.ToroidalFans.CentersOffComponents at hOCk
  have hA' := hA
  unfold Desingularization.WeakFactorization.ToricTowers.WallSideData.Admissible at hA'
  obtain ⟨-, hN', -, hChart, hCW, hCR, hWM⟩ := hA'
  unfold IsWeightedModelData at hWM
  obtain ⟨hWn, hDAc, -, -, -, -, hWWDc, -, hRad, -⟩ := hWM
  unfold IsChamberResolution at hCR
  obtain ⟨hRn, -, -, -, ⟨Jc, hJcc, hRes, hJc1⟩, -, -⟩ := hCR
  have hWalln := S.wallSpace.isVariety_space
  have hChn := S.chamber.isVariety_space
  have hSide : S.wallSpace.minus = S.chamber ∨ S.wallSpace.plus = S.chamber := by
    unfold Desingularization.WeakFactorization.ToricTowers.WallSideData.chamber
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  
  have hDZc := hPV _ _ _ hWalln hWWDc hChn hCW
  have hRC : ∀ R ∈ S.restrictedSpace, ∃ R0 ∈ S.chamber.space,
      _root_.Desingularization.LogRegularModels.Dominates R R0 := by
    rw [hRes]
    intro R hR
    unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR
    obtain ⟨R0, hR0, -, -, -, -, -, -, hD⟩ := hR
    exact ⟨R0, hR0, hD⟩
  have hD1c := hPV _ _ _ hChn hDZc hRn hRC
  
  have hWtoDA : ∀ Rt ∈ S.weightedSpace,
      1 ∈ _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
        (weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts S.wallSpace.boundary S.bound') Rt →
      1 ∈ S.divisorAbove Rt := by
    intro Rt hRt h1
    apply one_mem_of_one_mem_radical hWn hDAc hRt
    rw [hRad Rt hRt]
    exact one_mem_radical_of_mem h1
  
  obtain ⟨T, hTreg, -, hZig, hTor, -, hLast⟩ := hTEk K L S hA hWD hBc hBn hMod hReg
  have hTlastWall : ∀ R ∈ T.last, ∃ x ∈ S.wallSpace.space,
      _root_.Desingularization.LogRegularModels.Dominates R x := by
    intro R hR
    obtain ⟨Rt, hRt, hD⟩ := (hLast R hR).1
    obtain ⟨x, hx, hD'⟩ := exists_dominated_of_mem_weighted S hRt
    exact ⟨x, hx, dominates_trans hD hD'⟩
  have hCen := hCOk K L S T _ hA hWWDc hTreg hTlastWall
    (fun R hR => ⟨(hLast R hR).1, (hLast R hR).2.2⟩) hWtoDA
  have hCoh : ∀ i : Fin T.length,
      _root_.Desingularization.LogRegularModels.IsCoherentIdeal (T.spaces i.castSucc) (T.centers i) := by
    intro i
    have := T.permissible i
    unfold IsPermissibleCenter IsRegularCenter at this
    exact this.1.1
  
  obtain ⟨J0, hJ0c, hJ0, hJ0eq⟩ := hOCk K S.restrictedSpace
    (_root_.Desingularization.LogRegularModels.pullback S.chamber.space
      (_root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
        (weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts S.wallSpace.boundary S.bound')))
    T.length T.spaces T.centers hRn hD1c T.space_zero (fun i => by
      refine ⟨(hTreg i.castSucc).2, hCoh i, fun R hR h1 => ?_, T.blowup i⟩
      have h2 := hPP _ _ _ _ R hChn hDZc hRn (hTreg i.castSucc).2 hR h1
      have h3 := hPP _ _ _ _ R hWalln hWWDc hChn (hTreg i.castSucc).2 hR h2
      exact hCen i R hR h3)
  
  obtain ⟨J1, hJ1c, hJ1, hJ1eq⟩ := hOCk K S.chamber.space
    (_root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
      (weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts S.wallSpace.boundary S.bound'))
    2 ![S.chamber.space, S.restrictedSpace, T.last] ![Jc, J0] hChn hDZc rfl (fun i => by
      fin_cases i
      · refine ⟨hChn, hJcc, fun R hR h1 => ?_, hRes⟩
        have h2 := hPP _ _ _ _ R hWalln hWWDc hChn hChn hR h1
        exact hJc1 R hR (hXD S.fieldMap S.baseSpace S.centerIdeal S.wallSpace S.chamber S.bound'
          hN' hSide R hR h2)
      · exact ⟨hRn, hJ0c, fun R hR h1 => hJ0 R hR h1, hJ0eq⟩)
  have hL : T.last = _root_.Desingularization.LogRegularModels.normalizedBlowup S.chamber.space J1 := hJ1eq
  have hLn : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hTreg (Fin.last _)).2
  obtain ⟨hJc', hJ1', hBeq⟩ := hRM S.chamber.space S.weightedSpace _ J1 S.divisorAbove hChn hDZc hJ1c
    (hL ▸ hLn) hWn hDom
    (by
      rw [← hL]
      exact fun R hR => (hLast R hR).1)
    hJ1
    (fun R hR h1 => by
      have h2 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R
          (_root_.Desingularization.LogRegularModels.pullback S.wallSpace.space
            (weightedWallDivisorIdeal S.fieldMap S.wallSpace.charts S.wallSpace.boundary S.bound') R) := by
        rw [← hRad R hR]
        exact one_mem_radical_of_mem h1
      exact hPP' _ _ _ _ R hWalln hWWDc hChn hCW hWn hR (hDom R hR)
        (one_mem_pull_of_one_mem_radical h2))
  refine ⟨_, hJc', hJ1', ?_⟩
  rw [hBeq, ← hL]
  refine ⟨(hTreg (Fin.last _)).1, hLn, hZig, fun R hR => ?_, fun R' hR' R hR hD => (hLast R' hR').2.1 R hR hD⟩
  obtain ⟨Rt, hRt, hD⟩ := (hLast R hR).1
  obtain ⟨x, hx, hD'⟩ := exists_dominated_of_mem_weighted S hRt
  have hTorL := hTor (Fin.last _)
  unfold Desingularization.WeakFactorization.ToricTowers.WallSideData.ToricEverywhere at hTorL
  obtain ⟨C⟩ := hTorL x hx R hR (dominates_trans hD hD')
  have hGood := hCKk K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (hChart x hx).1
  have hPt : SemistableReduction.BirationalAlgebra.IsPoint R := by
    have hn := hLn
    unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hn
    obtain ⟨⟨s, -, -, hAs, hEq⟩, -⟩ := hn
    have hR2 := hR
    rw [hEq] at hR2
    simp only [Set.mem_iUnion] at hR2
    obtain ⟨A, hA, hRA⟩ := hR2
    unfold SemistableReduction.BirationalAlgebra.IsPoint
    exact ⟨A, hAs A hA, hRA⟩
  exact hSTk K (S.chamberIndex x) S.bound S.sign R _ _ C hGood hPt (hLast R hR).2.2.symm

end Desingularization.WeakFactorization.Gluing
