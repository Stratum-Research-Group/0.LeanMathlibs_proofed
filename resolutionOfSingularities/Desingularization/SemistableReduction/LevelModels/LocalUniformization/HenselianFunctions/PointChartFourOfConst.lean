import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FinsetMapMemRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

noncomputable def identityPointChartFour (X : ChartTower p K a FF ℓA) : chartSubring X.C₄ →+* Ω := K.val.toRingHom.comp (chartSubring X.C₄).subtype

noncomputable def paramDivUOfConst (Y : PushedValuationData X) (c : Fin X.e → k) : Fin X.e → Ω := fun i => algebraMap k Ω (c i) / Y.u

noncomputable def pointChartFourOfConst (Y : PushedValuationData X) (c : Fin X.e → k) : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω :=
  evalPoint (identityPointChartFour X) fun i => identityPointChartFour X X.ν₄ * paramDivUOfConst Y c i

def toAdjoinField (Z : LaterGaussExtension Y) (z : K) : adjoinParams (adjoinParams K ![Y.u]) Z.b :=
  ⟨(z : Ω), (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinParams K ![Y.u]) z.2)⟩

theorem distinguishedVar_ne_zero (Y : PushedValuationData X) : Y.u ≠ 0 := by
  intro h
  have := normValuation_distinguishedVar Y
  rw [h, map_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem norm_distinguishedVar (Y : PushedValuationData X) : ‖Y.u‖ = Y.ru := by
  have h := normValuation_distinguishedVar Y
  rw [normValuation_apply] at h
  rw [← coe_nnnorm, h]

theorem inv_distinguishedRadius_le_radius (Y : PushedValuationData X) : (Y.ru : ℝ)⁻¹ ≤ X.ρ := by
  have h := Y.ru_gt
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [inv_le_iff_one_le_mul₀ hr]
  exact_mod_cast h.le

theorem norm_identityPointChartFour_le_one (r : chartSubring X.C₄) : ‖identityPointChartFour X r‖ ≤ 1 := by
  have h1 : ‖((r : K) : Ω)‖₊ ≤ 1 := X.C₄.valuation_le_one r.2
  show ‖((r : K) : Ω)‖ ≤ 1
  exact_mod_cast h1

theorem isAdmissiblePoint_identityPointChartFour : IsAdmissiblePoint (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (identityPointChartFour X) := by
  refine ⟨norm_identityPointChartFour_le_one, fun z hz => ?_⟩
  refine Submodule.span_induction (fun q hq => hq) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
  · simp
  · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_identityPointChartFour_le_one q)) hx

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
