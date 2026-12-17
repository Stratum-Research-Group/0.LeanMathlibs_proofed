import Desingularization.SemistableReduction.SeriesFamilies.RestrictionToClosure
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.Forall₂Existence
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ResidueImage
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedPresentation
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFamilyPresentations
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFamilyStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictionAtCut
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies hiding adjoin_range_residueMap_eq_top exists_eq_presentation_mem_spec closureIdeal_self dominates_refl dominates_trans residueImage_eq_map residueImage_fg spansFractionField_residueImage residueImage_le_normalize isDeformation_expand preservesCoeffs_and_radius_mem_of_chartAlgebra_le le_of_mem_spec isLocalSubalgebra_of_mem_variety presentation_mem_presentationsAt_of_mem_spec mem_residueImage mono_eq_of_eq isNormal_of_mem_variety isPoint_of_mem_variety normalize_residueImage_isChart_and_subset inducedPresentation_compatible_on_overlap exists_mem_spec_normalize_residueImage inducedPresentation_preservesCoeffs restrictFamily exists_eq_inducedPresentation_of_mem_presentationsAt exists_induced_mem_restrictFamily_presentationsAt restrictFamily_lifts_presentations restrictFamily_isStable restrictFamily_radius_eq_zero_or_mem_mono inducedPresentation induces_inducedPresentation
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsVerticalRestriction_of_existsRestrictedFrame (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hK : CoeffPreservationProperties k)
    (hAlg : CarrierBaseChange k) (hT : HasTorusPresentations k) (hI : ResidueMapInducedPresentationProperties k) (hRF : ExistsRestrictedFrame k) (hRU : RestrictionPreservesMonomialsAndUnits k) (hRB : NormalizedClosureProperties k) :
    Desingularization.SemistableReduction.LevelSubrings.ExistsVerticalRestriction k := by
  intro A ξ K' _ _ ρ φ r hξ hvert hr hρ hSS hPφ h1 hcut1 hV2
  have hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r 0 :=
    fun R hR hle hu => RestrictionPreservesMonomialsAndUnits.isCutOutByBoundary_of_isSncCut (hcut1 R hR hle hu)
  have hver : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∉ Desingularization.LogRegularModels.pullback A.F.X A.F.π R :=
    fun R hR hle => RestrictionPreservesMonomialsAndUnits.one_notMem_pullback_boundaryIdeal_of_le hV hId A hvert hR hle
  obtain ⟨F', hpp, hX', hπ', hpc⟩ := hRF A ξ K' ρ φ r 0 hξ hρ hSS hPφ h1 hcut
  have hX := A.F.var
  have hTξ : A.c.tor.T ∈ ξ := by rw [A.c.isTor.1]; exact one_mem ξ
  have hNξ : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presAt ξ) → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ) := fun p hp => by
    have := hSS ξ hξ p hp
    rwa [Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily.closureIdeal_self] at this
  obtain ⟨tor', htor'⟩ := hI.ex ξ ρ A.c.tor hρ (hT.keeps_sp A.c.isTor A.F.inv ξ hξ) (hNξ _ (Or.inl rfl)) hTξ
  have hUnit := hRU A ξ K' ρ φ r hξ hvert hr hρ hSS hPφ h1 hcut1 hV2
  have hfam : ∀ m ∈ A.c.M, ∃ m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X,
      (∀ R' ∈ F'.X, ∀ R, LiesOverPoint A.F.X ρ R' R → (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presAt R, Induces ξ ρ p p') ∧
        ∀ p ∈ m.presAt R, ∃ p' ∈ m'.presentationsAt R', Induces ξ ρ p p') ∧
      m'.IsStable F'.X (Desingularization.LogRegularModels.pullback F'.X F'.π) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R' ∈ Desingularization.LogRegularModels.spec (m'.A i), (m'.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R' := by
    intro m hm
    have hvt : ∀ R ∈ A.F.X, R ≤ ξ → R ∈ m.vt := fun R hR hle => A.c.vt m hm R hR (hver R hR hle)
    have hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p' := by
      intro i
      obtain ⟨hk, hTm, hsp⟩ := Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily.preservesCoeffs_and_radius_mem_of_chartAlgebra_le hB hV hK hX hξ m i.1 i.2
      exact hI.ex ξ ρ _ hρ hk (hNξ _ (Or.inr ⟨m, hm, pres_mem_presAt_of_mem_spec m i.1 hsp⟩)) hTm
    exact ⟨restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt F'.X hX',
      restrictFamily_presAt_correspond hB hK hAlg hI hRB hV hX hξ hρ m hex hvt F'.X hX',
      restrictFamily_stable_pullback_boundaryIdeal hB hK hAlg hI hRB hV hIc hId hX hξ hρ m hex hvt F' hX' φ hπ' (hPφ.1.2 m hm) hPφ.2,
      restrictFamily_pres_mem_mono_or_eq_zero hB hK hAlg hI hRB hV hId hX hξ hρ m hex hvt F' hX' φ A.F.π hπ'
        (fun R hR => hId.pull_self hX A.F.idl hR) (fun R' hR' R hBel => (hUnit R' hR' R hBel).1) (A.c.rad m hm)⟩
  obtain ⟨M', hM'⟩ := exists_forall₂_of_forall_exists A.c.M hfam
  let c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X :=
    { tor := tor'
      isTor := hI.tor ξ ρ A.F.G F'.G A.c.tor tor' hpc htor' A.c.isTor
      M := M'
      πst := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        exact h.2.1
      rad := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        exact h.2.2
      commT := fun m' hm' R' hR' q' hq' => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ A.c.tor tor' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 htor' hind).2
          (A.c.commT m hm R hBel.1 (hver R hBel.1 hBel.2.1) q hq)
      comm := pairwise_of_forall₂ hM' A.c.comm (fun m₁ m₂ m₁' m₂' h₁ h₂ hc R' hR' p' hp' q' hq' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2
          (hc R hBel.1 (hver R hBel.1 hBel.2.1) p hp q hq))
      unit := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        have hR'' : R' ∈ restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have := (hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu
        refine isLogSubmersive_congr ?_ this
        rw [hId.pull_self F'.var F'.idl hR', hπ'] }
  refine ⟨F', c', hpp, ?_⟩
  show Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsRestriction A.F F' A.c c'.toChartFamily ρ φ
  exact { mem := hξ, res := hρ, X_eq := hX', π_eq := fun R' _ => by rw [hπ'], pc := hpc, tor := htor',
          lifts := by
            show List.Forall₂ _ A.c.M (M'.map Desingularization.SemistableReduction.BallPresentations.PresentationFamily.toChartFamily)
            rw [List.forall₂_map_right_iff]
            exact hM'.imp (fun _ _ h => h.1) }

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
