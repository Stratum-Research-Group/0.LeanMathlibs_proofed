import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedChartTwoPointCentered
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionCompIsometry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

def chartTwoRingHom (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂ →+* Ω :=
  (Y.Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] →+* Ω).comp
    (((IntermediateField.inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])) : K →+* Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂).subtype)

theorem chartTwoRingHom_apply (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y b = Y.Q ⟨((b : K) : Ω), (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (b : K).2⟩ := rfl

theorem secondChart_ring_le_productChartRing (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : X.C₂.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := le_trans le_sup_left (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _)

theorem restrictToChartRing_extendedChartTwoPoint_apply [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (j : Ω ≃ₐ[k] Ω) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val)) b = j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y b) := by
  have hb : ((b : K) : Ω) ∈ X.C₂.R := b.2
  have hS : ((b : K) : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinA X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a))) hb
  show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ _ ⟨((b : K) : Ω), _⟩ = _
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint_of_mem_chartTwoAdjoinA hB Z hIsGaussTuple hGQ _ _ hS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinPoint_of_mem_secondChart Z hIsGaussTuple _ _ hb]
  show j (Z.Qb ⟨((b : K) : Ω), _⟩) = _
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_apply, Z.Qb_Q ⟨((b : K) : Ω), (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (b : K).2⟩ _ rfl]

theorem restrictToChartRing_extendedChartTwoPoint_eq_comp [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (j : Ω ≃ₐ[k] Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val)) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) :=
  RingHom.ext fun b => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.restrictToChartRing_extendedChartTwoPoint_apply hB Z hIsGaussTuple hGQ j b

theorem letterMove_eq_secondExtension_of_liesOver [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (ho : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) Q) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ)
    (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) :
    X.mΘ true c Q.1 ⟨((b : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X b.2⟩ =
      X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y))
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y)) X.ν₂ * c i) b := by
  set π := (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val
  have hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_isometry hB Y Z.R₁ j hj
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_extendedChartTwoPoint_comp_of_liesUnder hB Z hIsGaussTuple hGQ π Q.1 ho.1
  have hm := (X.mΘ_eq Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCenteredPoint_extendedChartTwoPoint hB Z hIsGaussTuple hGQ π hπ)).1 true c hc
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.restrictToChartRing_extendedChartTwoPoint_eq_comp hB Z hIsGaussTuple hGQ j] at hm
  rw [← hm, e]
  rfl

theorem chartTwoRingHom_eq_extensionEmbedding (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r = Z.Qb ⟨((r : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ r.2⟩ := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_apply, Z.Qb_Q ⟨((r : K) : Ω), (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (r : K).2⟩ _ rfl]

theorem chartTwoRingHom_mem_fieldRange (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r ∈ Z.Qb.fieldRange :=
  ⟨_, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r).symm⟩

theorem isAdmissiblePoint_evalPoint_chartTwoRingHom (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (t : Fin X.e → Ω) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) t) := by
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun r => ⟨?_, fun hr => ?_⟩) t ht
  · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r]
    have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X r.2))
    exact_mod_cast this
  · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r]
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((r : K) : Ω) < 1 := hr
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at this; exact_mod_cast this
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_extensionEmbedding_lt_one Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X r.2) hr'

theorem thirdChart_isMonomial_secondScale (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : X.C₃.IsMonomial ((X.ν₂ : K) : Ω) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_isRefinedBy (X.h₃ true).le (X.h₂ true).mono

theorem norm_chartTwoRingHom_secondScale [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂‖ = ‖((X.ν₂ : K) : Ω)‖ := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_apply]
  have h3 : ((X.ν₂ : K) : Ω) ∈ X.C₃.R := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X X.ν₂.2
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨X.ν₂.1, h3⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₃) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.thirdChart_isMonomial_secondScale X) _ rfl

theorem norm_shiftVar (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin X.e) : ‖Y.c i‖ = 1 := by
  have h := Y.gauss₁.1 (Fin.natAdd N i)
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply, Fin.append_right] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem norm_secondScale_mul_shiftVar_div_le_one [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin X.e) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u)‖ ≤ 1 := by
  rw [norm_mul, norm_div, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_chartTwoRingHom_secondScale, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_shiftVar]
  have hu : ‖Y.u‖ = Y.ru := by rw [← coe_nnnorm, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar]
  rw [hu]
  have h1 := X.ν_le.1
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
  have h1' : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by exact_mod_cast h1
  rw [mul_one_div, div_le_one hr]
  nlinarith [norm_nonneg ((X.ν₂ : K) : Ω)]
