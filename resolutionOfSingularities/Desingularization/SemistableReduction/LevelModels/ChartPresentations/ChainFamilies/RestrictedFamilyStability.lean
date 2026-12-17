import Desingularization.SemistableReduction.SeriesFamilies.RestrictFamilyStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ResidueImage
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedPresentation
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFamilyPresentations
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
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
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties ChainLiftsToBlowupOpen IsEquivariant ExtendStrictlyStableIdeal GaussPointGenerizationProperties GoodLocusInvariant IsStable IsInvariantPoint CodimLEOfDominatingModel ChainLiftsToEquivariant IsMember
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : Desingularization.LogRegularModels.Model k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma mono_congr {π₁ π₂ : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π₁ R = π₂ R) : Desingularization.LogRegularModels.monomials π₁ R = Desingularization.LogRegularModels.monomials π₂ R := by
  simp [Desingularization.LogRegularModels.monomials, h]

lemma restrictFamily_stable_pullback_boundaryIdeal (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hIc : IntegralClosureProperties k) (hId : CoherentIdealProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : ChartFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (hvt : ∀ R ∈ X, R ≤ ξ → R ∈ m.vt) {j : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j)
    (hX' : F'.X = restrictSpace X ρ) (φ : Desingularization.LogRegularModels.IdealSheaf k K) (hπ' : F'.π = restrictIdeal X ρ φ) (hst : m.IsStable X φ)
    (hpr : ∀ R ∈ X, IsPrincipalAt φ R) :
    (restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt F'.X hX').IsStable F'.X (Desingularization.LogRegularModels.pullback F'.X F'.π) := by
  obtain ⟨hvar, -, -, -, h5, -⟩ := hRB X ξ ρ hX hξ hρ
  intro R' hR' p' hp' f hf
  rw [hId.pull_self F'.var F'.idl hR'] at hf ⊢
  have hR'' : R' ∈ restrictSpace X ρ := hX' ▸ hR'
  obtain ⟨R, hBel, -⟩ := id hR''
  obtain ⟨i, rfl, hRi, hR'i⟩ := exists_eq_restrictPres_of_mem_presAt_restrictFamily hB hK hAlg hI hRB hV hX hξ hρ m hex hvt F'.X hX' hR'' hBel hp'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hvar hR''
  have h5' : F'.π R' = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (φ R)) := by rw [hπ']; exact h5 φ R' R hloc hBel
  rw [h5'] at hf ⊢
  have hkR' : PreservesCoeffs (restrictedPresentation m hex i).τ R' :=
    hK.kloc _ (isMove_localPresentation _) (restrictedPresentation_preservesCoeffs_normalization hB hK hI hRB hX hξ hρ m hex i) (hB.spec_iff.1 hR'i).2
  have hgen : ∀ g ∈ residueImageSet ρ (φ R), HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (φ R))) ((restrictedPresentation m hex i).τ g) := by
    rintro g ⟨f, hfφ, rfl⟩
    have h1 : HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (φ R)) ((m.p i.1).τ f) := hst R hBel.1 (m.p i.1) (pres_mem_presAt_of_mem_spec m i.1 hRi) f hfφ
    obtain ⟨g0, hg0⟩ := hpr R hBel.1
    have hicl : Desingularization.LogRegularModels.integralClosureIdeal R (φ R) = φ R := by
      rw [hg0, (hIc.span (R := R) (I := {g0})).2.1, hIc.princ (normal_of_mem hB hV hX hBel.1)]
    rw [hicl] at h1
    intro d
    exact Submodule.subset_span (hI.coef ξ ρ (m.p i.1) (restrictedPresentation m hex i) (φ R) f (induces_restrictPres m hex i) h1 d)
  have h2 := hK.kspan _ hkR' hgen f hf
  intro d
  exact (hIc.span (R := R') (I := Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (φ R)))).2.2.1 (Submodule.subset_span (h2 d))

lemma restrictFamily_pres_mem_mono_or_eq_zero (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hId : CoherentIdealProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : ChartFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (hvt : ∀ R ∈ X, R ≤ ξ → R ∈ m.vt) {j : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j)
    (hX' : F'.X = restrictSpace X ρ) (φ π : Desingularization.LogRegularModels.IdealSheaf k K) (hπ' : F'.π = restrictIdeal X ρ φ)
    (hpull : ∀ R ∈ X, Desingularization.LogRegularModels.pullback X π R = π R)
    (hmono : ∀ R' ∈ restrictSpace X ρ, ∀ R, LiesOverPoint X ρ R' R → ∀ a : ξ, (a : K) ∈ Desingularization.LogRegularModels.monomials π R → ρ a ≠ 0 →
      ρ a ∈ Desingularization.LogRegularModels.monomials (restrictIdeal X ρ φ) R')
    (hrad : ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) R) :
    ∀ i, ((restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt F'.X hX').p i).T = 0 ∨
      ∀ R' ∈ Desingularization.LogRegularModels.spec ((restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt F'.X hX').A i),
        ((restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt F'.X hX').p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R' := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  intro i
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, -, ⟨hT, e⟩, -⟩ := induces_restrictPres m hex i
  show (restrictedPresentation m hex i).T = 0 ∨ ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))),
    (restrictedPresentation m hex i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R'
  rw [e]
  by_cases h0 : ρ ⟨_, hT⟩ = 0
  · exact Or.inl h0
  rcases hrad i.1 with h | h
  · left
    have : (⟨(m.p i.1).T, hT⟩ : ξ) = 0 := Subtype.ext h
    rw [this, map_zero]
  right
  intro R' hR'
  obtain ⟨hR'', R, hRi, hBel⟩ := (hc.2.2.1 R').1 hR'
  have hMemFamily : R' ∈ F'.X := hX' ▸ hR''
  rw [mono_congr (hId.pull_self F'.var F'.idl hMemFamily), hπ']
  refine hmono R' hR'' R hBel ⟨_, hT⟩ ?_ h0
  rw [← mono_congr (hpull R hBel.1)]
  exact h R hRi

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily
