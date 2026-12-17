import Desingularization.SemistableReduction.StableCharts.SecondChartPolynomialEvaluation
import Desingularization.SemistableReduction.StableCharts.BallPointExtension
import Desingularization.SemistableReduction.StableCharts.PushVariableNorms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
namespace BallPointLevels
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_secondNormalizer_mul_div_parameter_lt_one (Y : PushedValuation X) (x : Ω) (hx : ‖x‖ ≤ 1) : ‖((X.ν₂ : K) : Ω) * (x / Y.u)‖ < 1 := by
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (parameter_ne_zero Y)
  have hρ : (1 : ℝ) < X.ρ * ‖Y.u‖ := by
    have := Y.ru_gt; rw [← nnnorm_parameter Y] at this; exact_mod_cast this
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

noncomputable def specializationOnSecondChart (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hK : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hK f h⟩ ∈ S) :
    X.C₂.R →ₐ[k] S where
  toFun f := ⟨ϑ ⟨f, hK f f.2⟩, hm f f.2⟩
  map_one' := Subtype.ext ϑ.map_one
  map_mul' f g := Subtype.ext (ϑ.map_mul ⟨f, hK f f.2⟩ ⟨g, hK g g.2⟩)
  map_zero' := Subtype.ext ϑ.map_zero
  map_add' f g := Subtype.ext (ϑ.map_add ⟨f, hK f f.2⟩ ⟨g, hK g g.2⟩)
  commutes' c := Subtype.ext (ϑ.commutes c)

theorem coe_specializationOnSecondChart (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hK : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hK f h⟩ ∈ S)
    (f : X.C₂.R) : ((specializationOnSecondChart Z ϑ S hK hm f : S) : Ω) = ϑ ⟨f, hK f f.2⟩ := rfl

end BallPointLevels
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
