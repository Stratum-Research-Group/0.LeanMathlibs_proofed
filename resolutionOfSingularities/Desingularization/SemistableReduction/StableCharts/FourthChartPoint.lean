import Desingularization.SemistableReduction.StableCharts.NormPreservingLocalRing
import Desingularization.SemistableReduction.StableCharts.TowerExtensionCompatibility
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def fourthChartIdPoint (X : ChartTowerData p K a FF ℓA) : chartSubring X.C₄ →+* Ω := K.val.toRingHom.comp (chartSubring X.C₄).subtype

noncomputable def scalarParam (Y : PushedValuation X) (c : Fin X.e → k) : Fin X.e → Ω := fun i => algebraMap k Ω (c i) / Y.u

noncomputable def fourthChartPoint (Y : PushedValuation X) (c : Fin X.e → k) : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (fourthChartIdPoint X) fun i => fourthChartIdPoint X X.ν₄ * scalarParam Y c i

def ofBase (Z : LaterGaussExtension Y) (z : K) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨(z : Ω), (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) z.2)⟩

theorem norm_algebraMap_le_one (hB : LargeField k Ω) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hB.triv c hc).le

theorem parameter_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := by
  intro h
  have hn := normValuation_parameter Y
  rw [h, map_zero] at hn
  exact (ne_of_lt Y.ru_pos) hn

theorem norm_parameter (Y : PushedValuation X) : ‖Y.u‖ = Y.ru := by
  have h := normValuation_parameter Y
  rw [normValuation_apply] at h
  rw [← coe_nnnorm, h]

theorem parameterNorm_inv_le_radius (Y : PushedValuation X) : (Y.ru : ℝ)⁻¹ ≤ X.ρ := by
  have h := Y.ru_gt
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [inv_le_iff_one_le_mul₀ hr]
  exact_mod_cast h.le

theorem norm_fourthChartIdPoint_le_one (r : chartSubring X.C₄) : ‖fourthChartIdPoint X r‖ ≤ 1 := by
  have h1 : ‖((r : K) : Ω)‖₊ ≤ 1 := X.C₄.valuation_le_one r.2
  show ‖((r : K) : Ω)‖ ≤ 1
  exact_mod_cast h1

theorem isAdmissible_span_norm_lt_one_fourthChartIdPoint : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (fourthChartIdPoint X) := by
  refine ⟨norm_fourthChartIdPoint_le_one, fun z hz => ?_⟩
  refine Submodule.span_induction (fun q hq => hq) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
  · simp
  · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_fourthChartIdPoint_le_one q)) hx

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
