import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.WordExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.HomogeneousMonomialFactor
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.HomogeneousMaximalIdeal
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsHomogeneousSncChart (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (hT : TorusPresentationProperties k)
    (hQ : CubeGradingCharacterization k) (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hRS : RegularChartLogCoord k) : ExistsCellDecomposition.ExistsHomogeneousSncChart k := by
  intro A₀ Ac ι _ ic μ Ξ₁ ζ x hcube hst hG hCn hsnc
  have hmodX : Ac.F.IsNormalizedBlowup Ac.space := (hM.self Ac.F).1
  have hmodW : Ac.F.IsNormalizedBlowup (normalizedBlowup Ac.space Ξ₁) := hM.isModel_normalizedBlowup hmodX hst.1
  obtain ⟨-, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  obtain ⟨hxW, hcen⟩ := hCn
  obtain ⟨A, hAc, hAinv, hxA, hAW⟩ := hWinv x hxW
  have htor := Ac.c.isTor
  have hfix := torus_fixes_of_isGaussPoint hB hV hGaussBoundRules hCh Ac ζ hG.2
  have hloc := hB.spec_iff.1 hxA
  have hkx : Preserves Ac.c.tor.τ x := hT.keeps htor hAinv hloc.2
  have hone : IsUnitIn A 1 := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hkA : Preserves Ac.c.tor.τ A :=
    hT.keeps htor hAinv ⟨le_rfl, fun f hf => ⟨f, hf, 1, A.one_mem, hone, (div_one f).symm⟩⟩
  have hkN := preserves_maximalIdeal_of_hasCenter hcen hfix hkx
  have hnonU := maximalIdeal_eq_spanIn_homogeneous hB hT htor hAinv hxA hkA hkN
  obtain ⟨S, hSA, hShom, hSπ⟩ := hWπ.2.1 A hAc hAinv hAW
  obtain ⟨S', -, -, ⟨f0, hf0S', hf0⟩, hS'π⟩ := hWπ.1 A hAc hAW
  have hSne : ∃ f ∈ S, f ≠ 0 := by
    by_contra hcon'
    have hcon : ∀ f ∈ S, f = 0 := fun f hf => by_contra fun h => hcon' ⟨f, hf, h⟩
    have hmem : f0 ∈ spanIn x S := by
      rw [← hSπ x hxA, hS'π x hxA]; exact Submodule.subset_span hf0S'
    have hS0 : Submodule.span x S = ⊥ := Submodule.span_eq_bot.2 hcon
    change f0 ∈ Submodule.span x S at hmem
    rw [hS0] at hmem
    exact hf0 ((Submodule.mem_bot _).1 hmem)
  obtain ⟨c, hcQ⟩ := hsnc
  obtain ⟨c', he, hy, hW, hr, hQ'⟩ := hExistsHomogeneousLogCoord Ac.F.G Ac.boundaryIdeal A x S hAc hAinv hxA hnonU hSA hShom hSne (hSπ x hxA) c
  have hQc' : ∀ a, a ∈ c'.Q ↔ ∀ i, 0 ≤ a i := by
    intro a
    rw [hQ' a, hcQ]
    constructor
    · intro h i
      have := h (Fin.cast hr i)
      have hi : Fin.cast hr.symm (Fin.cast hr i) = i := Fin.ext rfl
      rwa [hi] at this
    · intro h i
      exact h _
  obtain ⟨C, hr2, hc2, hd2, hCR, hrad, hex, hey, heW⟩ := hRS.ofLog c' ⟨A, hAc, hxA⟩ hcen hQc'
  refine ⟨C, hCR, by rw [hCR]; exact hrad, ?_⟩
  intro a
  apply exists_eq_mul_prod_zpow_of_isHomogeneous hQ hcube
  rcases a with i | i | i
  · have h1 := hex (Fin.cast hr2.symm i)
    have hi : Fin.cast hr2 (Fin.cast hr2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G (C.x i)
    rw [← h1]; exact he _
  · have h1 := hey (Fin.cast hc2.symm i)
    have hi : Fin.cast hc2 (Fin.cast hc2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G (C.y i)
    rw [← h1]; exact hy _
  · have h1 := heW (Fin.cast hd2.symm i)
    have hi : Fin.cast hd2 (Fin.cast hd2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G (C.W i)
    rw [← h1]; exact hW _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
