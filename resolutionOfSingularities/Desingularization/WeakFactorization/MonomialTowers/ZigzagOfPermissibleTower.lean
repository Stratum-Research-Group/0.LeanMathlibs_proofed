import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.ClosedUnderComposition
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

private theorem zz_isLocalRing_of_snc {K : Type u} [Field K] [Algebra k K]
    {π : LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : LogRegularModels.IsRegularWithNormalCrossings π R) : IsLocalRing R := by
  obtain ⟨C, -⟩ := h
  have key : ∀ x : R, IsUnit x ↔ LogRegularModels.IsUnitIn R (x : K) := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]
        rfl
      have h0 : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
      have h2 : (((u⁻¹ : Rˣ) : R) : K) = ((u : R) : K)⁻¹ := eq_inv_of_mul_eq_one_right h1
      refine ⟨(u : R).2, h0, ?_⟩
      rw [← h2]
      exact ((u⁻¹ : Rˣ) : R).2
    · rintro ⟨-, h0, hinv⟩
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, ?_⟩
      apply Subtype.ext
      show (x : K) * (x : K)⁻¹ = 1
      exact mul_inv_cancel₀ h0
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have hS : ∀ x : R, x ∈ nonunits R → (x : K) ∈ LogRegularModels.nonUnits R :=
    fun x hx => ⟨x.2, fun hu => hx ((key x).2 hu)⟩
  have ha' := hS a ha
  have hb' := hS b hb
  rw [C.maxl] at ha' hb'
  have hab : ((a + b : R) : K) ∈ LogRegularModels.nonUnits R := by
    rw [C.maxl]
    unfold LogRegularModels.spanIn at ha' hb' ⊢
    rw [SetLike.mem_coe] at ha' hb' ⊢
    rw [Subalgebra.coe_add]
    exact Submodule.add_mem _ ha' hb'
  exact fun hu => hab.2 ((key _).1 hu)

private theorem zz_isRegularSpace_of_snc {K : Type u} [Field K] [Algebra k K]
    {X : LogRegularModels.Model k K} {π : LogRegularModels.IdealSheaf k K}
    (h : SncSpace X π) : IsRegularSpace X := by
  intro R hR
  obtain ⟨hN, -, -, hS⟩ := h
  obtain ⟨⟨s, -, -, hA, hXs⟩, -⟩ := hN
  have hR' := hR
  rw [hXs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  haveI := zz_isLocalRing_of_snc k (hS R hR)
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters
    k K π R ⟨A, hA A hAs, hRA⟩).1 (hS R hR)).1

theorem zigzag_of_permissible_tower : TowerZigzag k := by
  intro hP K _ _ Y I X π T hY hI hX hsnc hone
  have main : ∀ n (hn : n ≤ T.length),
      IsModel Y I (T.spaces ⟨n, Nat.lt_succ_of_le hn⟩) ∧
      SncSpace (T.spaces ⟨n, Nat.lt_succ_of_le hn⟩) (T.divisors ⟨n, Nat.lt_succ_of_le hn⟩) ∧
      Zigzag Y I X (T.spaces ⟨n, Nat.lt_succ_of_le hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hs : T.spaces ⟨0, Nat.succ_pos _⟩ = X := T.space_zero
      have hd : T.divisors ⟨0, Nat.succ_pos _⟩ = π := T.divisor_zero
      rw [hs, hd]
      exact ⟨hX, hsnc, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      intro hn
      obtain ⟨hM, hS, hZ⟩ := ih (Nat.le_of_succ_le hn)
      let i : Fin T.length := ⟨n, hn⟩
      have hc : (i.castSucc : Fin (T.length + 1)) = ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ := rfl
      have hsu : (i.succ : Fin (T.length + 1)) = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
      rw [← hc] at hM hS hZ
      rw [← hsu]
      have hperm := T.permissible i
      have hsp : T.spaces i.succ = LogRegularModels.normalizedBlowup (T.spaces i.castSucc) (T.centers i) :=
        T.blowup i
      have hdv := T.boundary i
      have hSnext : SncSpace (T.spaces i.succ) (T.divisors i.succ) := by
        rw [hsp, hdv]
        exact (hP K _ _ _ hS hperm).1
      have hreg : IsRegularCenter (T.spaces i.castSucc) (T.centers i) := hperm.1
      obtain ⟨J, hJ, hJ1, hJX⟩ := hM
      have hMnext : IsModel Y I (T.spaces i.succ) := by
        have hCoh : LogRegularModels.IsCoherentIdeal (LogRegularModels.normalizedBlowup Y J) (T.centers i) := by
          rw [← hJX]
          exact hreg.1
        have hOne : LogResolution.RegularSystemMonomials.OneMemOfOneMem (LogRegularModels.normalizedBlowup Y J)
            (LogRegularModels.pullback Y I) (T.centers i) := by
          rw [← hJX]
          exact hone i
        obtain ⟨J'', h1, h2, h3⟩ :=
          LogResolution.RegularSystemMonomials.normalizedBlowupCompClosed k K Y I J (T.centers i)
            hY hI hJ hJ1 hCoh hOne
        refine ⟨J'', h1, h2, ?_⟩
        rw [hsp, hJX, h3]
      have hstep : ZigzagStep Y I (T.spaces i.castSucc) (T.spaces i.succ) :=
        ⟨⟨J, hJ, hJ1, hJX⟩, hMnext, zz_isRegularSpace_of_snc k hS, zz_isRegularSpace_of_snc k hSnext,
          Or.inl ⟨T.centers i, hreg, hone i, hsp⟩⟩
      exact ⟨hMnext, hSnext, Relation.ReflTransGen.tail hZ hstep⟩
  exact (main T.length le_rfl).2.2

end Desingularization.WeakFactorization.MonomialTowers
