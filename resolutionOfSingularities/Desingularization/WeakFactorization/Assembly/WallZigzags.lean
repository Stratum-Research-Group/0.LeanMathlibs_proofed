import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Assembly
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.Gluing

universe u

def trivialChart (k K : Type u) [Field k] [Field K] [Algebra k K] : ToricChart k K where
  center := ⊥
  dim := 0
  numBoundaryCoords := 0
  numPolynomialCoords := 0
  numBoundaryCoords_le := le_rfl
  hv := le_rfl
  coordWeight := fun _ => 0
  monomialHom := 1

theorem side_canonical_at (hSide : CanonicalSides.{u}) (hWDC : WeightedModelDominatesChambers.{u}) (hXM : ChamberResolutionIsModel.{u}) (hWD : DominatesWeightedModel.{u})
    (hVW : WeightedVarietyAtLambda.{u})
    {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (N' : ℕ)
    (ch : Subalgebra k K → ToricChart k K) (Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hN : 0 < N')
    (hNw : Wd.weightBound ≤ N') (hch : ∀ x ∈ Wd.space, (ch x).IsChartAt F Wd x ∧ (ch x).IsNormalized N')
    (hWt : IsWeightedModelData F Wd N' Dt) (s : ℤ) (hs : s = 1 ∨ s = -1) (Xr : _root_.Desingularization.LogRegularModels.Model k K) (Dr : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hX : IsChamberResolution F (if s = 1 then Wd.plus else Wd.minus) Xr Dr) :
    ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal (weightedModel F Wd N') J ∧ (∀ R ∈ weightedModel F Wd N', (1 : K) ∈ Dt R → (1 : K) ∈ J R) ∧
      IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J) ∧
      Zigzag Y I Xr (_root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J) ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback (weightedModel F Wd N') Dt) R) ∧
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J, ∀ R ∈ weightedModel F Wd N', _root_.Desingularization.LogRegularModels.Dominates R' R →
        Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k Dt R R' := by
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  have hreg : IsRegularSpace Xr := by
    intro R hR
    have := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hX.1 hR
    exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc
      (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
      Dr R (Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hX.1 hR)
      (hX.2.2.1 R hR)).1
  have hModel : IsModel Y I Xr := by
    by_cases h1 : s = 1
    · rw [if_pos h1] at hX
      exact hXM F Y I Wd _ Xr Dr hY hI (Or.inr rfl) hX
    · rw [if_neg h1] at hX
      exact hXM F Y I Wd _ Xr Dr hY hI (Or.inl rfl) hX
  let S : ToricTowers.WallSideData k K L :=
    { fieldMap := F, baseSpace := Y, centerIdeal := I, wallSpace := Wd, sign := s, bound' := N',
      chamberIndex := ch, restrictedSpace := Xr, restrictedDivisor := Dr, divisorAbove := Dt }
  have hDomCh : ∀ R ∈ S.chamber.space, ∃ x ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R x := by
    intro R hR
    change R ∈ (if s = 1 then Wd.plus else Wd.minus).space at hR
    split_ifs at hR
    · rw [Wd.plus_space] at hR
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR
      exact ⟨R0, hR0, hdom⟩
    · rw [Wd.minus_space] at hR
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR
      exact ⟨R0, hR0, hdom⟩
  have hAdm : S.Admissible :=
    ⟨hs, hN, fun l _ x hx => Wd.weightIdeal_ne_zero l x hx,
      fun x hx => ⟨(hch x hx).1, (hch x hx).2,
        fun j hj => hVW F Y I Wd x (ch x) N' (hch x hx).1 (hch x hx).2 j hj⟩,
      hDomCh, hX, hWt⟩
  have hWDom : S.WeightedDominates := fun X R R0 hXn hR hR0 hdom hprin =>
    hWD F Y I Wd N' X R R0 hXn hR hR0 hdom hprin
  have hUp : ∀ Rt ∈ S.weightedSpace, ∃ R1 ∈ S.chamber.space,
      _root_.Desingularization.LogRegularModels.Dominates Rt R1 := by
    intro Rt hRt
    obtain ⟨hp, hm⟩ := hWDC F Y I Wd N' hNw Rt hRt
    change ∃ R1 ∈ (if s = 1 then Wd.plus else Wd.minus).space, _
    split_ifs
    · exact hp
    · exact hm
  exact hSide S hAdm hWDom hY hI hModel hreg hUp

theorem zigzag_across_wall_of (hSide : CanonicalSides.{u}) (hWt : WeightedModelExists.{u}) (hWDC : WeightedModelDominatesChambers.{u})
    (hXM : ChamberResolutionIsModel.{u}) (hWD : DominatesWeightedModel.{u}) (hVW : WeightedVarietyAtLambda.{u})
    (hZ : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToroidalFans.WallZigzagOfFans'.{u} k) : Desingularization.WeakFactorization.ToricWeakFactorization → WallJoin.{u} := by
  intro hTWF k K L _ _ _ _ _ _ F Y I Wd Xm Xp Dm Dp hY _ hI hXm hXp
  obtain ⟨N', hN, hNw, hcharts, Dt, hWtD⟩ := hWt F Y I Wd hY hI
  classical
  let ch : Subalgebra k K → ToricChart k K := fun x =>
    if hx : x ∈ Wd.space then Classical.choose (hcharts x hx) else trivialChart k K
  have hch : ∀ x ∈ Wd.space, (ch x).IsChartAt F Wd x ∧ (ch x).IsNormalized N' := by
    intro x hx
    have hc : ch x = Classical.choose (hcharts x hx) := dif_pos hx
    rw [hc]
    exact Classical.choose_spec (hcharts x hx)
  obtain ⟨Jp, hJp1, hJp2, hJp3, -, hZp, hJp6, hJp7⟩ :=
    side_canonical_at hSide hWDC hXM hWD hVW F Y I Wd N' ch Dt hY hI hN hNw hch hWtD 1 (Or.inl rfl)
      Xp Dp (by rw [if_pos rfl]; exact hXp)
  obtain ⟨Jm, hJm1, hJm2, hJm3, -, hZm, hJm6, hJm7⟩ :=
    side_canonical_at hSide hWDC hXM hWD hVW F Y I Wd N' ch Dt hY hI hN hNw hch hWtD (-1) (Or.inr rfl)
      Xm Dm (by rw [if_neg (by norm_num)]; exact hXm)
  have hPM := hZ k hTWF K Y I (weightedModel F Wd N') Dt Jp Jm hY hI hWtD.1 hWtD.2.1 hWtD.2.2.1
    hWtD.2.2.2.2.1 hWtD.2.2.2.2.2.1 hJp1 hJp2 hJp3 hJp6 hJp7 hJm1 hJm2 hJm3 hJm6 hJm7
  exact hZm.trans (hPM.symm.trans hZp.symm)

end Desingularization.WeakFactorization.Assembly
