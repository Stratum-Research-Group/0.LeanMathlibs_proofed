import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitBall
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem mem_of_mul_monomial_mem_cubeChartOfGenerator (L : CommutativeAlgebraHypotheses k) (hG : GaussExtensionProperties k) (hc : IsCube A B i v N) {affineChart : Subalgebra k A.K} {g : A.K}
    (hg : g ∈ affineChart) {R1 : Subalgebra k A.K} (hR1 : BirationalSubalgebras.IsPoint R1) (hA0 : affineChart ≤ R1) {f : A.K} {e : ι → ℤ}
    (hmem : i f * ∏ t, v t ^ e t ∈ BallFamilies.cubeChartOfGenerator i affineChart g v N) : f ∈ R1 := by
  rw [L.valTest.mem hR1]
  intro w hwR hwC
  have hvars : IsPureTranscendentalBy i v := ⟨hc.indep, hc.gen⟩
  obtain ⟨η, hη, -⟩ := hG.ex i v (fun _ => (1 : ℝ)) w hvars
    (by rw [hwR]; exact fun x => ⟨x, Algebra.mem_top, 1, Algebra.mem_top, one_ne_zero, (div_one x).symm⟩)
    (fun _ => one_pos)
  have htop : η.R = ⊤ := ((hG.top hvars hη (fun _ => one_pos)).1).2 hwR
  have hres : ∀ x, w.v x = η.v (i x) := hη.1.2
  have hv1 : ∀ t, η.v (v t) = 1 := hη.2.2.1
  have hA0le : ∀ a ∈ affineChart, w.v a ≤ 1 := fun a ha => (hwC.2 a (hA0 ha)).1
  have hadj : Algebra.adjoin k ((affineChart.map i : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) ≤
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
      rw [div_eq_mul_inv, toFun_mul η htop, ← monoidWithZeroHom_apply η htop (v t)⁻¹, map_inv₀, monoidWithZeroHom_apply, hv1, inv_one, mul_one,
        ← monoidWithZeroHom_apply η htop, map_pow, monoidWithZeroHom_apply, ← hres]
      exact pow_le_one₀ (w.nonneg g) (hA0le g hg)
  have hC : BallFamilies.cubeChartOfGenerator i affineChart g v N ≤ unitBall η htop := by
    unfold BallFamilies.cubeChartOfGenerator GlobalPresentations.normalization
    rw [Algebra.adjoin_le_iff]
    intro y hy
    exact toFun_le_one_of_isIntegral η htop (fun a ha => hadj ha) hy
  have := hC hmem
  rw [mem_unitBall_iff, toFun_mul η htop, ← monoidWithZeroHom_apply η htop (∏ t, _), map_prod] at this
  simp only [map_zpow₀, monoidWithZeroHom_apply, hv1, one_zpow, Finset.prod_const_one, mul_one] at this
  rw [hres]
  exact this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
