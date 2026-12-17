import Desingularization.WeakFactorization.MonomialFans.ModelComposition.ModelComposition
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
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition

universe u

end Desingularization.WeakFactorization.ToroidalFans

namespace Desingularization.WeakFactorization.Toric.MonomialIdeals
open Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_of_monomial_ideal (hIs : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hVr : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} {D KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) {R : Subalgebra k K} (hR : R ∈ X) (hm : _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) (h1 : (1 : K) ∈ D R) :
    (1 : K) ∈ KK R := by
  obtain ⟨-, hsp, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hIs.at_pt (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isOpenIn_self hVr hX) hKK hR
  by_contra hn
  have hempty : KK R ∩ _root_.Desingularization.LogRegularModels.monomials D R = ∅ := by
    ext mm
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hmK hmM
    obtain ⟨-, n, hn1⟩ := hmM.2.2 h1
    rw [one_pow] at hn1
    apply hn
    have hsub : _root_.Desingularization.LogRegularModels.spanIn R {mm} ⊆ _root_.Desingularization.LogRegularModels.spanIn R (KK R) :=
      SetLike.coe_subset_coe.mpr (Submodule.span_mono (Set.singleton_subset_iff.mpr hmK))
    rw [hsp] at hsub
    exact hsub hn1
  have hfK : f ∈ KK R := by rw [hT]; exact Submodule.subset_span hfT
  unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hm
  rw [hm, hempty] at hfK
  unfold _root_.Desingularization.LogRegularModels.spanIn at hfK
  rw [Submodule.span_empty] at hfK
  exact hf0 ((Submodule.mem_bot R).1 hfK)

end Desingularization.WeakFactorization.Toric.MonomialIdeals

namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition
universe u

open Desingularization.WeakFactorization.Toric.MonomialIdeals

variable (k : Type u) [Field k]

theorem toric_link_of_ingredients [Desingularization.PerfectBaseField k] (hF : FanExists.{u} k) (hS : ToricModelOfOwnFan.{u} k) (hN : NormalizedBlowupFan'.{u} k)
    (hR : ToricModelRealization.{u} k) (hT : StarSubdivisionStep.{u} k) (hM : ModelComparison.{u} k) : ToricLink'.{u} k := by
  intro hW K _ _ Y I X D m ξ KK hY hI hX hXM hXD hKK hKKm hreg hsnc
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hVr := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hIs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hNb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  obtain ⟨Δ₀, hΔ₀⟩ := hF K X D m ξ hX
  obtain ⟨Δ', hr', hp', he'⟩ := hN K X D m ξ Δ₀ KK hX hΔ₀ hKK hKKm hreg hsnc
  obtain ⟨l, F, h0, hl, hFi, hst⟩ := hW m Δ₀ Δ' hr' hp'
  have hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y := by
    obtain ⟨J₀, -, -, e⟩ := hXM
    rw [e]; exact normalizedBlowup_over
  have good : ∀ i, IsModel Y I (toricModel X D ξ (F i)) ∧ IsRegularSpace (toricModel X D ξ (F i)) ∧
      ∀ R ∈ toricModel X D ξ (F i), (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X D R := by
    intro i
    obtain ⟨KKi, hKi, hKim, hei, hregi⟩ := hR K X D m ξ Δ₀ (F i) hX hΔ₀ (hFi i).1 (hFi i).2
    have hoff : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback Y I) KKi := fun R₁ hR₁ h₁ =>
      one_mem_of_monomial_ideal hIs hVr hX.is_variety hKi hR₁ (hKim R₁ hR₁) (hXD R₁ hR₁ h₁)
    refine ⟨?_, hregi, ?_⟩
    · rw [hei]; exact hM K Y I X KKi hY hI hXM hKi hoff
    · rw [hei]
      exact one_mem_pullback_transfer hB hVr hIs hY hI hXY normalizedBlowup_over (hNb.var hX.is_variety hKi).1 hXD
  have step : ∀ i : Fin l, ZigzagStep Y I (toricModel X D ξ (F i.castSucc)) (toricModel X D ξ (F i.succ)) := by
    intro i
    obtain ⟨τ, hτ | hτ⟩ := hst i
    · obtain ⟨C, hC, hCo, hCe⟩ := hT K X D m ξ Δ₀ (F i.castSucc) (F i.succ) τ hX hΔ₀ (hFi _).1 (hFi _).2
        (hFi _).1 (hFi _).2 hτ
      exact ⟨(good _).1, (good _).1, (good _).2.1, (good _).2.1,
        Or.inl ⟨C, hC, fun R₁ hR₁ h₁ => hCo R₁ hR₁ ((good _).2.2 R₁ hR₁ h₁), hCe⟩⟩
    · obtain ⟨C, hC, hCo, hCe⟩ := hT K X D m ξ Δ₀ (F i.succ) (F i.castSucc) τ hX hΔ₀ (hFi _).1 (hFi _).2
        (hFi _).1 (hFi _).2 hτ
      exact ⟨(good _).1, (good _).1, (good _).2.1, (good _).2.1,
        Or.inr ⟨C, hC, fun R₁ hR₁ h₁ => hCo R₁ hR₁ ((good _).2.2 R₁ hR₁ h₁), hCe⟩⟩
  have chain : ∀ j (hj : j ≤ l), Zigzag Y I (toricModel X D ξ (F 0)) (toricModel X D ξ (F ⟨j, Nat.lt_succ_of_le hj⟩)) := by
    intro j
    induction j with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := step ⟨j, hj⟩
      exact Relation.ReflTransGen.tail h1 h2
  have e0 : _root_.Desingularization.LogRegularModels.normalizedBlowup X KK = toricModel X D ξ (F 0) := he'.trans (toricModel_congr X D ξ h0.symm)
  have eL : toricModel X D ξ (F (Fin.last l)) = X := (toricModel_congr X D ξ hl).trans (hS K X D m ξ Δ₀ hX hΔ₀)
  have hc : Zigzag Y I (toricModel X D ξ (F 0)) (toricModel X D ξ (F (Fin.last l))) := chain l le_rfl
  rw [eL] at hc
  rw [e0]
  exact hc

end Desingularization.WeakFactorization.ToroidalFans
