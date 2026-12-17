import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_generator_of_span_eq_singleton {L : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra L) {T : Set K} {g : K}
    (hg : g ≠ 0) (h : _root_.Desingularization.LogRegularModels.spanIn L T = _root_.Desingularization.LogRegularModels.spanIn L {g}) : ∃ t ∈ T, t ≠ 0 ∧ T ⊆ _root_.Desingularization.LogRegularModels.spanIn L {t} := by
  classical
  have hgT : g ∈ _root_.Desingularization.LogRegularModels.spanIn L T := by
    rw [h]
    exact Submodule.subset_span rfl
  have hTg : ∀ t ∈ T, ∃ c ∈ L, t = c * g := by
    intro t ht
    apply Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.1
    rw [← h]
    exact Submodule.subset_span ht
  by_cases hu : ∃ t ∈ T, ∃ c, Desingularization.LogRegularModels.IsUnitIn L c ∧ t = c * g
  · obtain ⟨t, ht, c, ⟨hcL, hc0, hciL⟩, rfl⟩ := hu
    refine ⟨c * g, ht, mul_ne_zero hc0 hg, ?_⟩
    intro x hx
    have hxg : x ∈ _root_.Desingularization.LogRegularModels.spanIn L {g} := by
      rw [← h]
      exact Submodule.subset_span hx
    obtain ⟨d, hdL, rfl⟩ :=
      Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.1 hxg
    refine Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.2
      ⟨d * c⁻¹, L.mul_mem hdL hciL, ?_⟩
    rw [mul_assoc, inv_mul_cancel_left₀ hc0]
  · exfalso
    push Not at hu
    have key : ∀ x ∈ Submodule.span L T,
        ∃ c ∈ Desingularization.LogRegularModels.nonUnits L, x = c * g := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨c, hcL, rfl⟩ := hTg y hy
        exact ⟨c, ⟨hcL, fun hc => hu _ hy c hc rfl⟩, rfl⟩
      | zero =>
        exact ⟨0, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.zero_mem_nonU L,
          by rw [zero_mul]⟩
      | add x y _ _ hx hy =>
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨d, hd, rfl⟩ := hy
        exact ⟨c + d, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.add_mem_nonU hL hc hd,
          by rw [add_mul]⟩
      | smul a x _ hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        exact ⟨a * c, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mul_mem_nonU hL a.2 hc,
          by rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]⟩
    obtain ⟨c, hc, hcg⟩ := key g hgT
    have hc1 : c = 1 := mul_right_cancel₀ hg (hcg.symm.trans (one_mul g).symm)
    exact hc.2 (hc1 ▸ Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one L)

end Domination

open Domination in
theorem exists_weightedModel_dominated_of_principal : DominatesWeightedModel.{u} := by
  intro k K L _ _ _ _ _ _ F Y I Wd N' X R R0 hX hRX hR0 hD hP
  obtain ⟨g, hg⟩ := hP
  have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R :=
    Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isLocalSubalgebra_of_mem hX hRX
  have hpull := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates
    Wd.isVariety_space (J := idealProduct (weightIdeal F Wd.charts) (weightRange N')) hRloc hR0 hD
  rw [hpull] at hg
  
  have hne : ∃ p ∈ idealProduct (weightIdeal F Wd.charts) (weightRange N') R0, p ≠ 0 := by
    choose φ hφ hφ0 using fun l => Wd.weightIdeal_ne_zero l R0 hR0
    refine ⟨∏ l ∈ weightRange N', φ l, ?_, Finset.prod_ne_zero_iff.2 fun l _ => hφ0 l⟩
    unfold idealProduct
    exact Submodule.subset_span ⟨φ, fun l _ => hφ l, rfl⟩
  obtain ⟨p, hpJ, hp0⟩ := hne
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hp : p ∈ _root_.Desingularization.LogRegularModels.spanIn R {(0 : K)} := by
      rw [← hg]
      exact Submodule.subset_span hpJ
    obtain ⟨c, -, hc⟩ :=
      Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.1 hp
    exact hp0 (by rw [hc, mul_zero])
  obtain ⟨t, htJ, ht0, hsub⟩ := Domination.exists_generator_of_span_eq_singleton hRloc hg0 hg
  
  have hA'le := Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.adjoin_div_le
    (k := k) hD.1 ht0 hsub
  set A' := Algebra.adjoin k ((R0 : Set K) ∪
    (fun f => f / t) '' idealProduct (weightIdeal F Wd.charts) (weightRange N') R0)
  
  have hRnorm : ∀ x : K, IsIntegral R x → x ∈ R := by
    intro x hx
    have hX' := hX
    unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hX'
    obtain ⟨⟨s, -, -, hs, hXeq⟩, -⟩ := hX'
    have hmem : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXeq ▸ hRX
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨A, hAs, hRA⟩ := hmem
    obtain ⟨m, hmA, hmu, hint⟩ :=
      Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec
        hRA hx
    obtain ⟨-, hm0, hmiR⟩ := hmu
    have hmx : m * x ∈ A := (hs A hAs).2.2 _ hint
    have hx' : x = m⁻¹ * (m * x) := by rw [inv_mul_cancel_left₀ hm0]
    rw [hx']
    exact R.mul_mem hmiR
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA hmx)
  have hAle : _root_.Desingularization.LogRegularModels.normalization A' ≤ R := by
    unfold _root_.Desingularization.LogRegularModels.normalization
    refine Algebra.adjoin_le fun x hx => hRnorm x ?_
    exact Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.isIntegral_of_le
      hA'le hx
  obtain ⟨Rt, ⟨hRt, hDt⟩, -⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hRloc hAle
  have hR0A : R0 ≤ _root_.Desingularization.LogRegularModels.normalization A' :=
    le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize A')
  refine ⟨Rt, ?_, hDt⟩
  unfold weightedModel _root_.Desingularization.LogRegularModels.normalizedBlowup
  exact ⟨R0, hR0, t, htJ, ht0, _, rfl, hRt,
    Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.dominates_of_le_of_mem_spec hR0A hRt hDt hD⟩

end Desingularization.WeakFactorization
