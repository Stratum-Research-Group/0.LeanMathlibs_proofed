import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ListExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.HomogeneousLaurentFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.HomogeneousNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousNonunits
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsHomogeneousSemistableChart (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hM : ModelProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hCh : ChainProperties vk) (hT : TorusPresentationProperties vk)
    (hQ : CubeGradingDetermined vk) (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord vk) (hRS : SemistableChartLogCoordinates vk) : ExistsCellDecomposition.ExistsHomogeneousSemistableChart vk := by
  intro A₀ Ac ι _ ic μ Ξ₁ ζ x hcube hst hG hvert hCn hsnc
  have hmodX : Ac.F.IsAdmissibleBlowup Ac.variety := (hM.self Ac.F).1
  have hmodW : Ac.F.IsAdmissibleBlowup (normalizedBlowup Ac.variety Ξ₁) := hM.isModel_normalizedBlowup hmodX hst.1
  obtain ⟨-, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  obtain ⟨hxW, hcen⟩ := hCn
  obtain ⟨A, hAc, hAinv, hxA, hAW⟩ := hWinv x hxW
  have htor := Ac.c.isTor
  have hfix := isInvariantUnderUnitPolydisc_torusPresentation_of_isGaussPoint hB hV hWeightedBoundProperties hCh Ac ζ hG.2
  have hloc := hB.spec_iff.1 hxA
  have hkx : MapsCoeffsInto Ac.c.tor.τ x := hT.keeps htor hAinv hloc.2
  have hone : IsUnitIn A 1 := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hkA : MapsCoeffsInto Ac.c.tor.τ A :=
    hT.keeps htor hAinv ⟨le_rfl, fun f hf => ⟨f, hf, 1, A.one_mem, hone, (div_one f).symm⟩⟩
  have hkN := mapsCoeffsInto_nonunitsIn_of_hasCenter hcen hfix hkx
  have hnonU := nonunitsIn_eq_span_isHomogeneous hB hT htor hAinv hxA hkA hkN
  obtain ⟨S, hSA, hShom, hSπ⟩ := hWπ.2.1 A hAc hAinv hAW
  obtain ⟨S', -, -, ⟨f0, hf0S', hf0⟩, hS'π⟩ := hWπ.1 A hAc hAW
  have hSne : ∃ f ∈ S, f ≠ 0 := by
    by_contra hcon'
    have hcon : ∀ f ∈ S, f = 0 := fun f hf => by_contra fun h => hcon' ⟨f, hf, h⟩
    have hmem : f0 ∈ span x S := by
      rw [← hSπ x hxA, hS'π x hxA]; exact Submodule.subset_span hf0S'
    have hS0 : Submodule.span x S = ⊥ := Submodule.span_eq_bot.2 hcon
    change f0 ∈ Submodule.span x S at hmem
    rw [hS0] at hmem
    exact hf0 ((Submodule.mem_bot _).1 hmem)
  obtain ⟨c, hcQ⟩ := hsnc
  obtain ⟨c', he, hy, hW, hr, hQ'⟩ := hExistsHomogeneousLogCoord Ac.F.G Ac.boundaryIdeal A x S hAc hAinv hxA hnonU hSA hShom hSne (hSπ x hxA) c
  have hϖ0 : Ac.F.ϖ ≠ 0 := fun h => (Real.exp_pos (-1)).ne' (by rw [← Ac.F.nrm, h, map_zero]; rfl)
  have hver : ∀ c₁ : LogCoordinates x (Ac.boundaryIdeal x), c₁.m ≠ 0 := by
    intro c₁ h0
    have hk := (c₁.hor h0).2
    have hU : IsUnitIn x (algebraMap k Ac.K Ac.F.ϖ) :=
      ⟨hk _, (map_ne_zero _).2 hϖ0, by rw [← map_inv₀]; exact hk _⟩
    exact ((hcen.2 _ (hk _)).2.1 hvert) hU
  have hSS : c'.IsSemistable := by
    rcases hcQ with h0 | ⟨ϖ, hϖ, hϖ1, hcQ⟩
    · exact absurd h0 (hver c)
    · refine Or.inr ⟨ϖ, hϖ, hϖ1, fun a => ?_⟩
      rw [hQ' a, hcQ]
      exact and_congr_right fun _ => ⟨fun h i => h (Fin.cast hr i), fun h i => h _⟩
  obtain ⟨C, hr2, hc2, hd2, hCR, hrad, hex, hey, heW, hs⟩ := hRS.ofLog c' ⟨A, hAc, hxA⟩ hcen hSS (hver c')
  refine ⟨C, hCR, ⟨hs, by rw [hCR]; exact hrad⟩, ?_⟩
  intro a
  apply exists_eq_map_mul_prod_zpow_of_isHomogeneous hQ hcube
  rcases a with i | i | i | i
  · have h1 := hex (Fin.cast hr2.symm i)
    have hi : Fin.cast hr2 (Fin.cast hr2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous Ac.F.G (C.x i)
    rw [← h1]; exact he _
  · have h1 := hey (Fin.cast hc2.symm i)
    have hi : Fin.cast hc2 (Fin.cast hc2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous Ac.F.G (C.y i)
    rw [← h1]; exact hy _
  · have h1 := heW (Fin.cast hd2.symm i)
    have hi : Fin.cast hd2 (Fin.cast hd2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous Ac.F.G (C.W i)
    rw [← h1]; exact hW _
  · exact absurd i.2 (by omega)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
