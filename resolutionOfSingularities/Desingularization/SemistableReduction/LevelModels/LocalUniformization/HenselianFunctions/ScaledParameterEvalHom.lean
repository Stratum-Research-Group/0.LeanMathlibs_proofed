import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselSolutionCoord
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartTwoRingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem letterMove_eq_secondExtension_extendedChartTwoPoint [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π) (Q₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hU : Z.LiesUnder π Q₀)
    (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) :
    X.mΘ true c Q₀ ⟨((b : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X b.2⟩ =
      X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ π))
        fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ π) X.ν₂ * c i) b := by
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_extendedChartTwoPoint_comp_of_liesUnder hB Z hIsGaussTuple hGQ π Q₀ hU
  have hm := (X.mΘ_eq Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCenteredPoint_extendedChartTwoPoint hB Z hIsGaussTuple hGQ π hπ)).1 true c hc
  rw [← hm, e]
  rfl

theorem chartTwoRingHom_mem_subalgebra (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r ∈ E.S := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r]
  exact E.adjoin_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X r.2)))

theorem restrictToChartRing_extendedChartTwoPoint_restrictPoint [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ (E.restrictPoint σ)) r = σ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.chartTwoRingHom_mem_subalgebra E r⟩ := by
  have hb : ((r : K) : Ω) ∈ X.C₂.R := r.2
  have hS : ((r : K) : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinA X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a))) hb
  show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ _ ⟨((r : K) : Ω), _⟩ = _
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint_of_mem_chartTwoAdjoinA hB Z hIsGaussTuple hGQ _ _ hS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinPoint_of_mem_secondChart Z hIsGaussTuple _ _ hb, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply]
  congr 1
  apply Subtype.ext
  show Z.Qb _ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r]

theorem secondScale_div_distinguishedVar_mem_chart (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u ∈ Z.R₁.R := by
  have h3 : X.C₃.IsMonomial ((X.ν₃ : K) : Ω) := (X.h₃ true).mono
  have hν3 : ((X.ν₃ : K) : Ω) ≠ 0 := h3.ne_zero
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  let f23 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z X.ratio.1⟩
  let f3 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z X.ν₃.2⟩
  let f2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ X.ν₂.2⟩
  let fu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z⟩
  have hnu := Z.nu (f3 / fu) rfl
  have m1 : Z.Qb (f3 / fu) ∈ Z.R₁.R := by
    obtain ⟨ϖ, hϖ, g', hg', e⟩ := hnu
    rw [e]
    exact mul_mem (Z.R₁.R.algebraMap_mem (⟨ϖ, hϖ.le⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) hg'
  have m2 : Z.Qb f23 ∈ Z.R₁.R := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z X.ratio.1
  have key : f23 * (f3 / fu) = f2 / fu := by
    apply Subtype.ext
    show ((X.ν₂ : K) : Ω) / ((X.ν₃ : K) : Ω) * (((X.ν₃ : K) : Ω) / Y.u) = ((X.ν₂ : K) : Ω) / Y.u
    field_simp
  have e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u = Z.Qb f23 * Z.Qb (f3 / fu) := by
    rw [← map_mul, key, map_div₀, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z X.ν₂]
    show _ = _ / Z.Qb ⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z⟩
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_distinguishedVar Z]
    rfl
  rw [e]
  exact mul_mem m2 m1

theorem secondScale_mul_shiftVar_div_mem_subalgebra (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (i : Fin X.e) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u) ∈ E.S := by
  have e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u * Y.c i := by ring
  rw [e]
  exact mul_mem (E.adjoin_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.secondScale_div_distinguishedVar_mem_chart Z))) (E.parameter i).2

def baseHom (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂ →+* E.S := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y).codRestrict E.S (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.chartTwoRingHom_mem_subalgebra E)

def scaledParameter (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (i : Fin X.e) : E.S := ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.secondScale_mul_shiftVar_div_mem_subalgebra E i⟩

def evalHom (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) : MvPolynomial (Fin X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) →+* E.S := eval₂Hom (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter E)

theorem subalgebra_val_comp_evalHom (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) : (E.S.val : E.S →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom E) =
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom]
  · intro i; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter]

theorem point_comp_evalHom (E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) : (σ : E.S →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom E) =
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint ((σ : E.S →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E)) (fun i => σ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter E i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint]
  · intro i; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint]

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
