import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MonomialVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionOfNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem secondChart_ring_le_thirdChart_ring (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1

theorem firstChart_ring_le_secondChart_ring (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1

theorem mem_adjoinParams_of_mem_thirdChart (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {f : Ω} (hf : f ∈ X.C₃.R) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₃ hf)

theorem extensionEmbedding_mem_chart_ring (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {f : Ω} (hf : f ∈ X.C₃.R) : Z.Qb ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z hf⟩ ∈ Z.R₁.R :=
  (Z.above ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z hf⟩ hf).1

def chartTwoToChartOne (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Z.R₁.R where
  toFun f := ⟨Z.Qb ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X f.2)⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X f.2)⟩
  map_one' := Subtype.ext (by
    show Z.Qb ⟨1, _⟩ = 1
    exact (congrArg Z.Qb (Subtype.ext rfl : (⟨1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (one_mem _))⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) = 1)).trans
      (map_one _))
  map_mul' f g := Subtype.ext (by
    show Z.Qb ⟨f * g, _⟩ = Z.Qb ⟨f, _⟩ * Z.Qb ⟨g, _⟩
    rw [← map_mul]; rfl)
  map_zero' := Subtype.ext (by
    show Z.Qb ⟨0, _⟩ = 0
    exact (congrArg Z.Qb (Subtype.ext rfl : (⟨0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (zero_mem _))⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) = 0)).trans
      (map_zero _))
  map_add' f g := Subtype.ext (by
    show Z.Qb ⟨f + g, _⟩ = Z.Qb ⟨f, _⟩ + Z.Qb ⟨g, _⟩
    rw [← map_add]; rfl)
  commutes' c := Subtype.ext (by
    show Z.Qb ⟨algebraMap k Ω c, _⟩ = algebraMap k Ω c
    exact (congrArg Z.Qb (Subtype.ext rfl :
      (⟨algebraMap k Ω c, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Subalgebra.algebraMap_mem _ c))⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) =
        algebraMap k _ c)).trans (Z.Qb.commutes c))

theorem coe_chartTwoToChartOne (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (f : X.C₂.R) : ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z f : Z.R₁.R) : Ω) = Z.Qb ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X f.2)⟩ := rfl

def evalThroughQ (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (Pg : MvPolynomial (Fin N) X.C₂.R) : Ω :=
  eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) a (Pg.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z : X.C₂.R →+* Z.R₁.R))

theorem evalThroughQ_mem_sup_adjoin (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (Pg : MvPolynomial (Fin N) X.C₂.R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg ∈ Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_mem_sup_adjoin Z.R₁.R a _

theorem evalThroughQ_mem_productChartRing (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (Pg : MvPolynomial (Fin N) X.C₂.R) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ_mem_sup_adjoin Z Pg)

theorem nnnorm_coeff_le_nnnorm_evalThroughQ (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (Pg : MvPolynomial (Fin N) X.C₂.R) (d : Fin N →₀ ℕ) :
    ‖((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z (Pg.coeff d) : Z.R₁.R) : Ω)‖₊ ≤ ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg‖₊ := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple Z.R₁.R (fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring Z.R₁ hf) hGQ
    (Pg.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z : X.C₂.R →+* Z.R₁.R)) d
  rwa [MvPolynomial.coeff_map] at h

def chartTwoPoint (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
  (π.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z))).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z)

def valuesAtA (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) : Fin N → Ω := fun i => π ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩

theorem map_evalThroughQ (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (Pg : MvPolynomial (Fin N) X.C₂.R) :
    π ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ_mem_productChartRing Z Pg⟩ = eval₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoPoint Z π : X.C₂.R →+* Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.valuesAtA Z π) Pg := by
  let g : X.C₂.R →+* Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := ((Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z)).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z) : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a)
  let aR : Fin N → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := fun i => ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩
  have e : (⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ_mem_productChartRing Z Pg⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) = eval₂ g aR Pg := by
    apply Subtype.ext
    have := MvPolynomial.eval₂_comp_left ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →+* Ω) g aR Pg
    show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg = ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →+* Ω) (eval₂ g aR Pg)
    rw [this]
    unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ
    rw [MvPolynomial.eval₂_map]
    rfl
  rw [e]
  exact MvPolynomial.eval₂_comp_left (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →+* Ω) g aR Pg

theorem mem_adjoinParams_of_mem_secondChart (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : ∀ f ∈ X.C₂.R, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := fun _ hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X hf)

theorem norm_eval₂_lt_one_of_norm_coeff_lt_one (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h : ∀ d, ‖((Pg.coeff d : X.C₂.R) : Ω)‖ < 1) : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖ < 1 := by
  rw [eval₂_eq']
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod]
  have : ∏ i, ‖a i ^ d i‖ = 1 := Finset.prod_eq_one fun i _ => by rw [norm_pow, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_param_eq_one Y i, one_pow]
  rw [this, mul_one]
  exact h d

theorem norm_chartTwoToChartOne_of_norm_eq_one [CompleteSpace Ω] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (e : X.C₂.R) (h1 : ‖(e : Ω)‖₊ = 1) :
    ‖((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z e : Z.R₁.R) : Ω)‖ = 1 := by
  have h3 : (e : Ω) ∈ X.C₃.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X e.2
  have hK : (e : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₃ h3
  have hm : X.C₃.IsMonomial (e : Ω) := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_norm_eq_one X.C₃ h3 h1
  let f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨e, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.coe_chartTwoToChartOne, Z.Qb_Q f _ rfl]
  have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨⟨e, hK⟩, h3⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₃) hm f rfl
  rw [this]
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1
  simpa using this

theorem nnnorm_evalThroughQ_eq_one [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (Pg : MvPolynomial (Fin N) X.C₂.R) (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) :
    ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg‖₊ = 1 := by
  have hd : ∃ d, ‖((Pg.coeff d : X.C₂.R) : Ω)‖₊ = 1 := by
    by_contra hc
    push Not at hc
    have hlt : ∀ d, ‖((Pg.coeff d : X.C₂.R) : Ω)‖ < 1 := fun d => by
      have a1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₂ (Pg.coeff d).2
      have : ‖((Pg.coeff d : X.C₂.R) : Ω)‖₊ < 1 := lt_of_le_of_ne a1 (hc d)
      exact_mod_cast this
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_eval₂_lt_one_of_norm_coeff_lt_one Y Pg hlt
    have h1' : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖ = 1 := by
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1
      simpa using this
    linarith
  obtain ⟨d, hd⟩ := hd
  have hge := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_coeff_le_nnnorm_evalThroughQ Z hGQ Pg d
  have hn : ‖((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoToChartOne Z (Pg.coeff d) : Z.R₁.R) : Ω)‖₊ = 1 := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_chartTwoToChartOne_of_norm_eq_one Z (Pg.coeff d) hd
    ext
    simpa using this
  rw [hn] at hge
  have hle : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_le_one_of_mem_productChartRing hB Y Z.R₁ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ_mem_productChartRing Z Pg)
  refine le_antisymm ?_ hge
  exact_mod_cast hle

theorem norm_extensionEmbedding_lt_one (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {f : Ω} (hf : f ∈ X.C₃.R) (h : ‖f‖ < 1) : ‖Z.Qb ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z hf⟩‖ < 1 := by
  obtain ⟨ϖ, hϖ, g, hg, hq⟩ := (Z.above ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z hf⟩ hf).2.1 h
  rw [hq, norm_mul]
  have h1 : ‖algebraMap k Ω ϖ‖ < 1 := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at hϖ
    exact_mod_cast hϖ
  have h2 : ‖g‖ ≤ 1 := by exact_mod_cast Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring Z.R₁ hg
  calc ‖algebraMap k Ω ϖ‖ * ‖g‖ ≤ ‖algebraMap k Ω ϖ‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h1

theorem norm_evalThroughQ_lt_one (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1)
    (Pg : MvPolynomial (Fin N) X.C₂.R) (h : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖ < 1) :
    ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ Z Pg‖ < 1 := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.evalThroughQ
  rw [eval₂_eq']
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod]
  have : ∏ i, ‖a i ^ d i‖ = 1 := Finset.prod_eq_one fun i _ => by rw [norm_pow, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_param_eq_one Y i, one_pow]
  rw [this, mul_one, MvPolynomial.coeff_map]
  have hc := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple X.C₂.R (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z) hIsGaussTuple Pg d
  have hc' : ‖((Pg.coeff d : X.C₂.R) : Ω)‖ < 1 :=
    lt_of_le_of_lt (by exact_mod_cast hc) h
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_extensionEmbedding_lt_one Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Pg.coeff d).2) hc'

end

end GenericPush

end BallDynamics

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

end
