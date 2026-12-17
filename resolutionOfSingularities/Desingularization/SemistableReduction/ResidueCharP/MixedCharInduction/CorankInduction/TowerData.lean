import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerDataExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerDataDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsCondition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open MvPolynomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart hiding ExistsTowerData TowerData.existsTowerData existsTowerData wordEvaluationProperty
namespace TowerConstruction
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart hiding ExistsTowerData TowerData.existsTowerData existsTowerData wordEvaluationProperty
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.TowerData hiding existsTowerData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts
theorem existsTowerData : ExistsTowerData.{u} := by
  classical
  intro k Ω _ _ _ _ p _ hp1 _ _ _ hB hDiv hMemLocalHenselizationEventually hDV K hV hE hF hPC N a hG n FF nA ℓA hℓ e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := isGround_of_isLargeExtension hB
  have hK : Algebra.EssFiniteType k K := hV.1
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  obtain ⟨hEx, hLo, θW, hθW, z₀, hz₀, hN⟩ :=
    wordsCondition k Ω p hp1 hB K hV N a hG n FF nA ℓA hℓ e Θ Θi TH Lt
  obtain ⟨C₁, hDen, hSees, hEps⟩ := exists_chart_hasMonomialDenominatorsOver_isAdaptedMonomial hw hDiv hE hF hA S₁ hS₁ (max_lt hθ₀ hθW)
  obtain ⟨θ', hθ'1, hθ'2⟩ := exists_between hEps
  obtain ⟨C'a, -, -⟩ := existsProductChart hw K C₁ N a hG
  have hLarge : ContainsGaussPoints k (adjoinValuation K a) Ω := ExistsGradedTrivialExtension.containsGaussPoints_of_isLargeExtension hB (adjoinParams K a) C'a
  have hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r : adjoinParams K a, x < adjoinValuation K a r ∧ adjoinValuation K a r < y := by
    intro x y hxy hy
    obtain ⟨r, hr, h1, h2⟩ := hDV hB K hV hE hF hPC x y hxy hy
    exact ⟨⟨r, (le_sup_left : K ≤ adjoinParams K a) hr⟩, h1, h2⟩
  obtain ⟨tt, htt⟩ : ∃ tt : Finset (adjoinParams K a), ∀ i (f : adjoinParams K a),
      (f : Ω) = Sum.elim C₁.y C₁.W i → f ∈ tt := by
    have hyW : ∀ i, Sum.elim C₁.y C₁.W i ∈ adjoinParams K a := by
      rintro (i | i)
      · exact (le_sup_left : K ≤ adjoinParams K a) (mem_of_mem_ring C₁ _ (C₁.y_mem i).1)
      · exact (le_sup_left : K ≤ adjoinParams K a) (mem_of_mem_ring C₁ _ (C₁.W_mem i))
    exact ⟨Finset.univ.image fun i => (⟨Sum.elim C₁.y C₁.W i, hyW i⟩ : adjoinParams K a),
      fun i f hf => Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext hf.symm⟩⟩
  obtain ⟨ψs, hψs0, hψs⟩ : ∃ ψs : Finset (adjoinParams K a), (0 : adjoinParams K a) ∉ ψs ∧ ∀ t l jj i,
      (TH.ψ t l jj).coeff i ≠ 0 →
        (⟨(TH.ψ t l jj).coeff i, (TH.ψ_mem t l jj i).1⟩ : adjoinParams K a) ∈ ψs := by
    refine ⟨(Finset.univ.biUnion fun x : Fin n × Fin e × (Fin e ⊕ Fin e) =>
      (Finset.range (TH.D + 1)).image fun i =>
        (⟨(TH.ψ x.1 x.2.1 x.2.2).coeff i, (TH.ψ_mem x.1 x.2.1 x.2.2 i).1⟩ : adjoinParams K a)).filter (· ≠ 0),
      by simp, fun t l jj i h0 => ?_⟩
    have hi : i ≤ TH.D := (Polynomial.le_natDegree_of_ne_zero h0).trans (TH.ψ_deg t l jj)
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨(t, l, jj), Finset.mem_univ _,
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩⟩, fun h => h0 ?_⟩
    exact congrArg (fun y : adjoinParams K a => (y : Ω)) h
  obtain ⟨j, ρ, m, hj0, hρ, hj, hind, hΨ, hex, Lo', hLo', hnear⟩ :=
    existsChartTowerInducingWords k (adjoinParams K a) (adjoinValuation K a) Ω S.𝒜 (numLetters n nA) e (e + e) e 4
      (words TH Lt hq hEx hLo θW hθW z₀ hz₀ hN)
      hLarge hdense (S.eA.symm C₁) tt θ' (lt_of_le_of_lt (le_max_right _ _) hθ'1) 31 (fun _ _ => ψs)
      (by norm_num) (fun _ _ => hψs0)
  have hC1 : S.eA (j 0) = C₁ := by rw [hj0, Equiv.apply_symm_apply]
  subst hC1
  have ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinParams K a) : Ω) = (TH.ψ t l jj).coeff i := by
    intro t l jj i
    by_cases h0 : (TH.ψ t l jj).coeff i = 0
    · exact ⟨0, by simp [h0]⟩
    · have h1 : adjoinValuation K a ⟨(TH.ψ t l jj).coeff i, (TH.ψ_mem t l jj i).1⟩ ≤ 1 := by
        change ‖(TH.ψ t l jj).coeff i‖₊ ≤ 1
        exact_mod_cast (TH.ψ_mem t l jj i).2
      exact ⟨⟨_, (hΨ 4 (by norm_num) _ (hψs t l jj i h0)).1 h1⟩, rfl⟩
  obtain ⟨Ctop, htop, hg, hψg⟩ := exists_upperChart_mem_localHenselization hw hMemLocalHenselizationEventually hV hE hG TH (S.eA (j 0)) (S.eA (j 31))
  have h5 : (S.eA (j 5)).IsRefinedBy Ctop :=
    ValuationChart.IsRefinedBy.trans ((S.le_iff _ _).1 (le_chartIndex_of_le hj (by norm_num : 5 ≤ 31))) htop
  refine ⟨
    { hB := hB
      hK := hK
      hG := hG
      hL := hLarge
      j := j
      ρ := ρ
      ρ_gt := hρ
      m := m
      hj := hj
      ind := hind
      ex := hex
      θ := θ'
      tt := tt
      tt_mem := htt
      Lo' := Lo'
      hLo := hLo'
      near := hnear
      ψR := ψR
      Ctop := Ctop
      top := htop
      g_mem := hg
      ψ_mem := fun t l jj i => ⟨?_, hψg t l jj i⟩ },
    hDen, hSees, lt_of_le_of_lt (le_max_left _ _) hθ'1, hθ'2⟩
  obtain ⟨f, hf⟩ := ψR t l jj i
  rw [← hf]
  exact productChartRing_mono h5 a (((S.same (j 5)).mem f).1 f.2)

end TowerConstruction
theorem existsTowerData : ExistsTowerData.{u} := Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData.TowerConstruction.existsTowerData

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
