import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ClosedBallSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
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
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem normValuation_apply (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem norm_param_eq_one (Y : PushedValuationData X) (i : Fin N) : ‖a i‖ = 1 := by
  have h := Y.gauss₁.1 (Fin.castAdd _ i)
  rw [normValuation_apply, Fin.append_left] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem norm_le_one_of_mem_productChartRing (hB : IsLargeExtension k Ω) (Y : PushedValuationData X) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (f : Ω) (hf : f ∈ productChartRing C a) : ‖f‖ ≤ 1 := by
  have h := valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_sup_adjoin (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [normValuation_apply]; exact_mod_cast (norm_param_eq_one Y i).le)) f hf
  rw [normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_of_isometry (hB : IsLargeExtension k Ω) (Y : PushedValuationData X) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    IsCentredPoint (productChartRing C a) C.x ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (productChartRing C a).val) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hj]
    exact ⟨norm_le_one_of_mem_productChartRing hB Y C f f.2, id⟩
  · simp [hj, hf]

theorem productChartRing_firstChart_le_secondChart : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  have h2 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h3 : X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) :=
    sup_le_sup_right h2 _
  exact centerSubalgebra_mono h3

theorem eq_comp_inclusion_of_apply_eq {A B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : A ≤ B) (π : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (j : Ω →ₐ[k] Ω)
    (h1 : ∀ f : A, π f = j f) : π = ((j.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp B.val).comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun f => h1 f

theorem mem_centredIsometryLevel_of_isConjugateOfIdentity (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) (P : ChartPoint Z) (hP : IsConjugateOfIdentity Z P) : P ∈ level Z 6 := by
  obtain ⟨j, hj, -, h1, h2⟩ := hP
  refine ⟨?_, fun i => by rw [h2, hj]⟩
  rw [eq_comp_inclusion_of_apply_eq productChartRing_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) h1]
  exact X.lev_top productChartRing_firstChart_le_secondChart _ (isCentredPoint_of_isometry hB Y X.C₂ j hj)
