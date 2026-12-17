import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EvalPointInSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtendAndPreserveNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DistinguishedVarRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_secondScale_mul_div_distinguishedVar_lt_one (Y : PushedValuationData X) (x : Ω) (hx : ‖x‖ ≤ 1) : ‖((X.ν₂ : K) : Ω) * (x / Y.u)‖ < 1 := by
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (distinguishedVar_ne_zero Y)
  have hρ : (1 : ℝ) < X.ρ * ‖Y.u‖ := by
    have := Y.ru_gt; rw [← nnnorm_distinguishedVar Y] at this; exact_mod_cast this
  have hν : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by
    have := X.ν_le.1; exact_mod_cast this
  have hρ0 : (0 : ℝ) < X.ρ := by
    have := X.ρ_gt; exact_mod_cast (zero_lt_one.trans this)
  rw [norm_mul, norm_div]
  have h1 : ‖x‖ / ‖Y.u‖ ≤ 1 / ‖Y.u‖ := div_le_div_of_nonneg_right hx hu.le
  have h2 : ‖((X.ν₂ : K) : Ω)‖ * (1 / ‖Y.u‖) < 1 := by
    rw [mul_one_div, div_lt_one hu]
    by_contra h
    have h := not_lt.mp h
    nlinarith [norm_nonneg ((X.ν₂ : K) : Ω)]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_lt h2

noncomputable def specializationOnChartRing (Z : LaterGaussExtension Y) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hK : ∀ f ∈ X.C₂.R, f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b) (hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hK f h⟩ ∈ S) :
    X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] S where
  toFun f := ⟨ϑ ⟨f, hK f f.2⟩, hm f f.2⟩
  map_one' := Subtype.ext ϑ.map_one
  map_mul' f g := Subtype.ext (ϑ.map_mul ⟨f, hK f f.2⟩ ⟨g, hK g g.2⟩)
  map_zero' := Subtype.ext ϑ.map_zero
  map_add' f g := Subtype.ext (ϑ.map_add ⟨f, hK f f.2⟩ ⟨g, hK g g.2⟩)
  commutes' c := Subtype.ext (ϑ.commutes c)

theorem coe_specializationOnChartRing (Z : LaterGaussExtension Y) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hK : ∀ f ∈ X.C₂.R, f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b) (hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hK f h⟩ ∈ S)
    (f : X.C₂.R) : ((specializationOnChartRing Z ϑ S hK hm f : S) : Ω) = ϑ ⟨f, hK f f.2⟩ := rfl

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
