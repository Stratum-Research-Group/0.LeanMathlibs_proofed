import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RestrictedPresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTrdeg
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ResidueImage
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsRestrictedFrameWithBoundaryImage (hM : ModelProperties vk) (hT : TorusPresentationProperties vk) (hI : InducedPresentationProperties vk) (hRF : ExistsResidueFrame vk) : SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage vk := by
  intro A ξ K' _ _ ρ r c hξ hρ hSS h1 hcut _hU hM0
  have hPπ : IsStablePrincipalIdeal A A.F.π :=
    ⟨⟨(hM.self A.F).2, fun m hm => by rw [hM0] at hm; simp at hm⟩, fun R hR => ⟨_, A.F.const R hR⟩⟩
  obtain ⟨F', hpp, hX', hπ', hpc⟩ := hRF A ξ K' ρ A.F.π r c hξ hρ hSS hPπ h1 rfl hcut
  have hTξ : A.c.tor.T ∈ ξ := by rw [A.c.isTor.1]; exact one_mem ξ
  have hNξ : MapsCoeffsInto A.c.tor.τ (nonunitsIn ξ) := by
    have := hSS ξ hξ A.c.tor (Or.inl rfl)
    rwa [closureIdeal_self] at this
  have hEF : Algebra.EssFiniteType k A.K := by
    obtain ⟨⟨s, -, ⟨A₀, hA₀⟩, hch, -⟩, -⟩ := A.F.var
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.essFiniteType_of_fg_of_eq_div A₀ (hch A₀ hA₀).1 (hch A₀ hA₀).2.1
  have hEF' : Algebra.EssFiniteType k K' := by
    obtain ⟨⟨s, -, ⟨A₀, hA₀⟩, hch, -⟩, -⟩ := F'.var
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.essFiniteType_of_fg_of_eq_div A₀ (hch A₀ hA₀).1 (hch A₀ hA₀).2.1
  have hξpt : IsPoint ξ := by
    obtain ⟨⟨s, -, -, hch, hWeq⟩, -⟩ := A.F.var
    have hξ' : ξ ∈ A.F.X := hξ
    rw [hWeq] at hξ'
    obtain ⟨A₀, hA₀s, hξA₀⟩ := Set.mem_iUnion₂.1 hξ'
    exact ⟨A₀, hch A₀ hA₀s, hξA₀⟩
  obtain ⟨tor', htor'⟩ := hI.ex ξ ρ A.c.tor hρ hEF hEF' hξpt (hT.keeps_sp A.c.isTor A.F.inv ξ hξ) hNξ hTξ
  let c' : PresentationChain F' F'.X :=
    { tor := tor'
      isTor := hI.tor ξ ρ A.F.G F'.G A.c.tor tor' hpc htor' A.c.isTor
      M := []
      πst := fun m hm => by simp at hm
      rad := fun m hm => by simp at hm
      commT := fun m hm => by simp at hm
      comm := List.Pairwise.nil
      unit := fun m hm => by simp at hm
      lev := by
        obtain ⟨K₀, hK₀, hk⟩ := tor'.lev
        exact ⟨K₀, hK₀, hk, fun m hm => by simp at hm, fun m hm => by simp at hm, fun m hm => by simp at hm,
          List.Pairwise.nil⟩ }
  refine ⟨F', c', hpp, ?_⟩
  exact { mem := hξ
          hor := fun a ha1 ha0 => by
            by_contra hn
            have h0 := (hρ.2 (algebraMap vk.integer ξ ⟨a, ha1⟩)).2 hn
            rw [AlgHom.commutes, IsScalarTower.algebraMap_apply vk.integer k K'] at h0
            exact ha0 ((map_eq_zero (algebraMap k K')).1 h0)
          res := hρ
          X_eq := hX'
          π_eq := hπ'
          pc := hpc
          tor := htor'
          lifts := by rw [hM0]; exact List.Forall₂.nil }

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
