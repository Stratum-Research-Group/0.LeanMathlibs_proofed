import Desingularization.SemistableReduction.CubeCharts.HomogeneousSncChart
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ExpandedCompositions
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.HomogeneousZpowFactorization
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.existsHomogeneousSncChart (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hM : NormalizedBlowupModelProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hT : HasTorusPresentations k)
    (hQ : CubeGradingDetermined k) (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hRS : RegularChartLogCoordCorrespondence k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.ExistsHomogeneousSncChart k := by
  intro A₀ Ac ι _ ic μ Ξ₁ ζ x hcube hst hG hCn hsnc
  have hmodX : Ac.F.IsNormalizedBlowupModel Ac.space := (hM.self Ac.F).1
  have hmodW : Ac.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup Ac.space Ξ₁) := hM.isModel_blowup hmodX hst.1
  obtain ⟨-, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  obtain ⟨hxW, hcen⟩ := hCn
  obtain ⟨A, hAc, hAinv, hxA, hAW⟩ := hWinv x hxW
  have htor := Ac.c.isTor
  have hfix := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.HomogeneousCells.fixes_torus_of_isGaussPoint hB hV hWeightedBoundProperties hCh Ac ζ hG.2
  have hloc := hB.spec_iff.1 hxA
  have hkx : PreservesCoeffs Ac.c.tor.τ x := hT.keeps htor hAinv hloc.2
  have hone : Desingularization.LogRegularModels.IsUnitIn A 1 := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hkA : PreservesCoeffs Ac.c.tor.τ A :=
    hT.keeps htor hAinv ⟨le_rfl, fun f hf => ⟨f, hf, 1, A.one_mem, hone, (div_one f).symm⟩⟩
  have hkN := preservesCoeffs_maximalIdeal_of_fixes hcen hfix hkx
  have hnonU := maximalIdeal_eq_spanIn_homogeneous hB hT htor hAinv hxA hkA hkN
  obtain ⟨S, hSA, hShom, hSπ⟩ := hWπ.2.1 A hAc hAinv hAW
  obtain ⟨S', -, -, ⟨f0, hf0S', hf0⟩, hS'π⟩ := hWπ.1 A hAc hAW
  have hSne : ∃ f ∈ S, f ≠ 0 := by
    by_contra hcon'
    have hcon : ∀ f ∈ S, f = 0 := fun f hf => by_contra fun h => hcon' ⟨f, hf, h⟩
    have hmem : f0 ∈ Desingularization.LogRegularModels.spanIn x S := by
      rw [← hSπ x hxA, hS'π x hxA]; exact Submodule.subset_span hf0S'
    have hS0 : Submodule.span x S = ⊥ := Submodule.span_eq_bot.2 hcon
    change f0 ∈ Submodule.span x S at hmem
    rw [hS0] at hmem
    exact hf0 ((Submodule.mem_bot _).1 hmem)
  obtain ⟨c, hcQ⟩ := hsnc
  obtain ⟨c', he, hy, hW, hr, hQ'⟩ :=
    hExistsHomogeneousLogCoord Ac.F.G Ac.uniformizerIdeal A x S hAc hAinv hxA hnonU hSA hShom hSne (hSπ x hxA) c
  have hQc' : ∀ a, a ∈ c'.Q ↔ ∀ i, 0 ≤ a i := by
    intro a
    rw [hQ' a, hcQ]
    constructor
    · intro h i
      have h' := h (Fin.cast hr i)
      have hi : Fin.cast hr.symm (Fin.cast hr i) = i := Fin.ext rfl
      rwa [hi] at h'
    · intro h i
      exact h _
  obtain ⟨C, hr2, hc2, hd2, hCR, hrad, hex, hey, heW⟩ := hRS.ofLog c' ⟨A, hAc, hxA⟩ hcen hQc'
  refine ⟨C, hCR, by rw [hCR]; exact hrad, ?_⟩
  intro a
  apply _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.HomogeneousCells.exists_eq_mul_prod_zpow_of_homogeneous hQ hcube
  rcases a with i | i | i
  · have h1 := hex (Fin.cast hr2.symm i)
    have hi : Fin.cast hr2 (Fin.cast hr2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous Ac.F.G (C.x i)
    rw [← h1]; exact he _
  · have h1 := hey (Fin.cast hc2.symm i)
    have hi : Fin.cast hc2 (Fin.cast hc2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous Ac.F.G (C.y i)
    rw [← h1]; exact hy _
  · have h1 := heW (Fin.cast hd2.symm i)
    have hi : Fin.cast hd2 (Fin.cast hd2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous Ac.F.G (C.W i)
    rw [← h1]; exact hW _

end Desingularization.SemistableReduction.CubeTranslations
