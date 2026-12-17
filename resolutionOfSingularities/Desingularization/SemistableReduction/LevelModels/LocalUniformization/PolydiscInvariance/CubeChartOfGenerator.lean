import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UnitBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem mem_of_mul_prod_mem_cubeChartOfGenerator (L : AlgebraicLemmas vk) (hG : GaussExtensionProperties vk) (hc : IsCube A B i v N) {baseChart : Subalgebra vk.integer A.K} {g : A.K}
    (hg : g ∈ baseChart) {R1 : Subalgebra vk.integer A.K} (hR1 : CommutativeAlgebra.IsPoint R1) (hA0 : baseChart ≤ R1) {f : A.K} {e : ι → ℤ}
    (hmem : i f * ∏ t, v t ^ e t ∈ BallFamilies.cubeChartOfGenerator i baseChart g v N) : f ∈ R1 := by
  rw [L.valTest.mem hR1]
  intro w hwR hwC
  have hvars : IsPurelyTranscendentalBy i v := ⟨hc.indep, hc.gen⟩
  obtain ⟨η, hη, -⟩ := hG.ex i v (fun _ => (1 : ℝ)) w hvars
    (by rw [hwR]; exact fun x => ⟨x, Algebra.mem_top, 1, Algebra.mem_top, one_ne_zero, (div_one x).symm⟩)
    (fun _ => one_pos)
  have htop : η.R = ⊤ := ((hG.top hvars hη (fun _ => one_pos)).1).2 hwR
  have hres : ∀ x, w.v x = η.v (i x) := hη.1.2
  have hv1 : ∀ t, η.v (v t) = 1 := hη.2.2.1
  have hA0le : ∀ a ∈ baseChart, w.v a ≤ 1 := fun a ha => (hwC.2 a (hA0 ha)).1
  have hadj : Algebra.adjoin vk.integer ((baseChart.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) ≤
      unitBall η htop := by
    rw [Algebra.adjoin_le_iff]
    rintro x ((hx | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      show η.v (i a) ≤ 1
      rw [← hres]
      exact hA0le a ha
    · show η.v (v t) ≤ 1
      rw [hv1]
    · show η.v (i g ^ N t / v t) ≤ 1
      rw [div_eq_mul_inv, toFun_mul η htop, ← toMonoidWithZeroHom_apply η htop (v t)⁻¹, map_inv₀, toMonoidWithZeroHom_apply, hv1, inv_one, mul_one,
        ← toMonoidWithZeroHom_apply η htop, map_pow, toMonoidWithZeroHom_apply, ← hres]
      exact pow_le_one₀ (w.nonneg g) (hA0le g hg)
  have hC : BallFamilies.cubeChartOfGenerator i baseChart g v N ≤ unitBall η htop := by
    unfold BallFamilies.cubeChartOfGenerator GlobalPrincipalization.normalization
    rw [Algebra.adjoin_le_iff]
    intro y hy
    exact toFun_le_one_of_isIntegral η htop (fun a ha => hadj ha) hy
  have key := hC hmem
  rw [mem_unitBall_iff, toFun_mul η htop, ← toMonoidWithZeroHom_apply η htop (∏ t, _), map_prod] at key
  simp only [map_zpow₀, toMonoidWithZeroHom_apply, hv1, one_zpow, Finset.prod_const_one, mul_one] at key
  rw [hres]
  exact key
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
