import Desingularization.WeakFactorization.ToroidalFans.WallZigzags
import Desingularization.WeakFactorization.WallCrossing.BoundaryConditions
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
namespace Desingularization.WeakFactorization.WallCrossing.Zigzags
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.MonomialFans.ModelComposition

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem dominates_refl' (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates R R := by
  unfold _root_.Desingularization.LogRegularModels.Dominates
  exact ⟨le_rfl, subset_rfl⟩

theorem over_refl (X : _root_.Desingularization.LogRegularModels.Model k K) : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X X := by
  intro R hR
  exact ⟨R, hR, dominates_refl' R⟩

theorem zigzag_step_symm {Y : _root_.Desingularization.LogRegularModels.Model k K} {π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' : _root_.Desingularization.LogRegularModels.Model k K} (h : ZigzagStepWithBoundary Y π D₂ X X') :
    ZigzagStepWithBoundary Y π D₂ X' X := by
  unfold ZigzagStepWithBoundary at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₂, h₁, h₄, h₃, h₅.symm⟩

theorem zigzag_symm {Y : _root_.Desingularization.LogRegularModels.Model k K} {π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' : _root_.Desingularization.LogRegularModels.Model k K} (h : ZigzagWithBoundary Y π D₂ X X') :
    ZigzagWithBoundary Y π D₂ X' X := by
  unfold ZigzagWithBoundary at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (zigzag_step_symm hs) ih

theorem isModel_of_zigzag {Y : _root_.Desingularization.LogRegularModels.Model k K} {I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {A B : _root_.Desingularization.LogRegularModels.Model k K} (h : ZigzagWithBoundary Y I D₂ A B)
    (hA : IsModel Y I A) : IsModel Y I B := by
  unfold ZigzagWithBoundary at h
  induction h with
  | refl => exact hA
  | tail _ hs _ =>
    unfold ZigzagStepWithBoundary at hs
    obtain ⟨-, hB, -⟩ := hs
    exact hB

private theorem isLocalSubalgebra_of_mem_normal' {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k SSP GP
  obtain ⟨A, -, hRA, -⟩ := NVP.pt hW hR
  exact (SSP.spec_iff.1 hRA).1

private theorem isPrincipalAt_pullback_self' {Y : _root_.Desingularization.LogRegularModels.Model k K} {D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y)
    (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R)
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ Y) :
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D₂) R₀ := by
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k SSP GP
  obtain ⟨g, hg⟩ := hpr R₀ hR₀
  have hloc := isLocalSubalgebra_of_mem_normal' hY hR₀
  have hT : {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R₀ R ∧ f ∈ D₂ R} = D₂ R₀ := by
    ext f
    constructor
    · rintro ⟨R, hR, hd, hf⟩
      have hRR : R₀ = R := NVP.dom_eq hY hR₀ hR hloc (dominates_refl' R₀) hd
      rw [hRR]
      exact hf
    · intro hf
      exact ⟨R₀, hR₀, dominates_refl' R₀, hf⟩
  refine ⟨g, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.pullback
  rw [hT, hg]
  simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_span]

theorem principal_pull {Y V : _root_.Desingularization.LogRegularModels.Model k K} {D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hVY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver V Y)
    (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) : ∀ R ∈ V, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D₂) R := by
  intro R hR
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k SSP GP
  have CIP := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties SSP GP NVP
  obtain ⟨R₀, hR₀, hdom⟩ := hVY R hR
  exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.isPrincipalAt_pull_of_dominates SSP NVP CIP hY hY (over_refl Y) hR₀
    (isLocalSubalgebra_of_mem_normal' hV hR) hdom (isPrincipalAt_pullback_self' hY hpr hR₀)

theorem transverse_pull {Y X V : _root_.Desingularization.LogRegularModels.Model k K} {D D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D)
    (hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hVX : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver V X) (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X D (_root_.Desingularization.LogRegularModels.pullback Y D₂)) :
    Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem V (_root_.Desingularization.LogRegularModels.pullback X D) (_root_.Desingularization.LogRegularModels.pullback Y D₂) := by
  intro R hR h₁
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k SSP GP
  have CIP := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties SSP GP NVP
  obtain ⟨R₀, hR₀, hdom⟩ := hVX R hR
  have hloc := isLocalSubalgebra_of_mem_normal' hV hR
  have h₀ : (1 : K) ∈ D R₀ :=
    Desingularization.SemistableReduction.SchemeModels.ValuationCenters.one_mem_of_one_mem_pullback hX hD hloc hR₀ hdom h₁
  have h₂ := hO R₀ hR₀ h₀
  have heq := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.pull_pull_of_liesOver SSP GP NVP (J := D₂) hY hX hXY hloc ⟨R₀, hR₀, hdom⟩
  rw [← heq]
  exact Submodule.subset_span ⟨R₀, hR₀, hdom, h₂⟩

theorem permissible_pull_of_permissible (hSub : PermissibleCenterOfSubDivisor.{u} k) {Y V : _root_.Desingularization.LogRegularModels.Model k K} {B D₂ C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V)
    (hVY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver V Y) (hB : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V B) (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings B R) (hD₂ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂) (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R)
    (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem V B (_root_.Desingularization.LogRegularModels.pullback Y D₂)) (hC : IsPermissibleCenter V B C) : IsPermissibleCenter V (_root_.Desingularization.LogRegularModels.pullback Y D₂) C := by
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k SSP GP
  have CIP := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties SSP GP NVP
  exact hSub K V B (_root_.Desingularization.LogRegularModels.pullback Y D₂) C hV hB
    (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices.isIdealSheaf_pullback CIP hY hV hVY hD₂)
    (principal_pull hY hV hVY hpr)
    (fun R _ => Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.pullback_subset_of_isIdealSheaf hY hD₂ R) hO hsnc hC

theorem permissible_of_coordinate_center {V : _root_.Desingularization.LogRegularModels.Model k K} {B C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hC : CoordinateCenter k V B C) (hR : IsRegularCenter V C) :
    IsPermissibleCenter V B C := by
  obtain ⟨-, hpt⟩ := hC
  unfold IsPermissibleCenter
  refine ⟨hR, fun R hRV h₁ => ?_⟩
  obtain ⟨-, h | ⟨Cd, hQ, S, -, hS⟩⟩ := hpt R hRV
  · exact absurd h h₁
  · exact ⟨Cd, hQ, S, ∅, by simpa using hS⟩

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem zigzag_of_blowup_tower {K : Type u} [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ)
    (Xs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin n → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I)
    (hM0 : IsModel Y I (Xs 0)) (hXs : ∀ i, _root_.Desingularization.LogRegularModels.IsNormalVariety (Xs i) ∧ IsRegularSpace (Xs i))
    (hD : ∀ R ∈ Xs 0, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R)
    (hst : ∀ i : Fin n, IsPermissibleCenter (Xs i.castSucc) (_root_.Desingularization.LogRegularModels.pullback Y D₂) (Cs i) ∧
      (∀ R ∈ Xs i.castSucc, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback (Xs 0) D R → (1 : K) ∈ Cs i R) ∧ Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i)) :
    ZigzagWithBoundary Y I D₂ (Xs (Fin.last n)) (Xs 0) := by
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k SSP GP
  have CIP := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties SSP GP NVP
  have hblow : ∀ i : Fin n, Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i) :=
    fun i => (hst i).2.2
  have hX₀Y : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs 0) Y := by
    obtain ⟨J, -, -, hJ⟩ := hM0
    intro R hR
    rw [hJ] at hR
    exact (Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup SSP hR).2
  have hone : ∀ i : Fin n, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (Xs i.castSucc)
      (_root_.Desingularization.LogRegularModels.pullback Y I) (Cs i) := by
    intro i R hR h₁
    exact (hst i).2.1 R hR
      (Desingularization.WeakFactorization.MonomialFans.ModelComposition.one_mem_pullback_transfer SSP NVP CIP hY hI hX₀Y
        (tower_over_base Xs Cs hblow i.castSucc) (hXs _).1 hD R hR h₁)
  have hmodel : ∀ i : Fin (n + 1), IsModel Y I (Xs i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hM0
    | succ i hi =>
      obtain ⟨⟨hcoh, -⟩, -⟩ := (hst i).1
      rw [hblow i]
      exact Desingularization.WeakFactorization.ToroidalFans.model_composition k K Y I (Xs i.castSucc) (Cs i) hY hI hi hcoh (hone i)
  have hstep : ∀ i : Fin n, ZigzagStepWithBoundary Y I D₂ (Xs i.succ) (Xs i.castSucc) := by
    intro i
    unfold ZigzagStepWithBoundary
    exact ⟨hmodel _, hmodel _, (hXs _).2, (hXs _).2, Or.inr ⟨Cs i, (hst i).1, hone i, hblow i⟩⟩
  have hchain : ∀ (j : ℕ) (hj : j < n + 1), ZigzagWithBoundary Y I D₂ (Xs ⟨j, hj⟩) (Xs 0) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (⟨0, hj⟩ : Fin (n + 1)) = 0 := by ext; simp
      rw [h0]
      exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      have hjn : j < n := by omega
      exact Relation.ReflTransGen.head (hstep ⟨j, hjn⟩) (ih (by omega))
  exact hchain n (Nat.lt_succ_self n)

end Desingularization.WeakFactorization.WallCrossing.Zigzags
