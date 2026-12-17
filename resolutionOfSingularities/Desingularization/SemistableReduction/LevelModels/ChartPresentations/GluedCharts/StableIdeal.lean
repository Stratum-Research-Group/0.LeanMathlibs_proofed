import Desingularization.SemistableReduction.SncBlowups.StableIdealPresentations
import Desingularization.SemistableReduction.SncBlowups.PreservesCoefficients
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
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
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
open Desingularization.SemistableReduction.BallPresentations hiding PresentationFamily
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma isPoint_of_mem (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

lemma isOpenSubspace_self (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma exists_eq_pres_and_mem_spec_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (m : ChartFamily X) {R : Subalgebra k K}
    (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presAt R) : ∃ i, p = m.p i ∧ R ∈ Desingularization.LogRegularModels.spec (m.A i) := by
  obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp
  have h0 : R₀ ∈ X := (m.chart i).2.1 hR₀
  have e : R = R₀ := hV.dom_eq hX hR h0 (isLocalSubalgebra_of_mem hB hV hX hR) ⟨le_rfl, subset_rfl⟩ hdom
  exact ⟨i, rfl, e ▸ hR₀⟩

lemma preservesCoeffs_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (m : ChartFamily X)
    {R : Subalgebra k K} (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presAt R) : PreservesCoeffs p.τ (R : Set K) := by
  obtain ⟨i, rfl, hRs⟩ := exists_eq_pres_and_mem_spec_of_mem_presAt hB hV hX m hR hp
  exact hK.kloc (m.p i).τ (m.p i).id0 (hK.kalg (m.chart i).2.2.1).1 (hB.spec_iff.1 hRs).2

lemma mem_presAt_of_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (m : ChartFamily X)
    {R ξ : Subalgebra k K} (hR : R ∈ X) (hξ : ξ ∈ X) (hle : R ≤ ξ) {p : LocalPresentation k K} (hp : p ∈ m.presAt R) :
    p ∈ m.presAt ξ := by
  obtain ⟨i, rfl, hRs⟩ := exists_eq_pres_and_mem_spec_of_mem_presAt hB hV hX m hR hp
  have h1 : ξ ∈ Desingularization.LogRegularModels.spec R := (hV.gen hX hR).2 ⟨hξ, hle⟩
  exact ⟨i, rfl, ξ, hB.trans hRs h1, le_rfl, subset_rfl⟩

lemma mem_integralClosureIdeal_of_mem (hIc : IntegralClosureProperties k) {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R S :=
  hIc.span.2.2.1 (Submodule.subset_span h)

lemma mem_radical_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hR : x ∈ R) (h : x ∈ S) : x ∈ Desingularization.LogRegularModels.radical R S :=
  ⟨hR, 1, by rw [pow_one]; exact Submodule.subset_span h⟩
end

variable {k : Type u} [Field k]

lemma preservesCoeffs_of_torus_or_mem_presAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (A : UniformizerFrame k) :
    ∀ R ∈ A.space, ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presAt R) → PreservesCoeffs p.τ (R : Set A.K) := by
  rintro R hR p (rfl | ⟨m, -, hp⟩)
  · exact hT.keeps_sp A.c.isTor A.F.inv R hR
  · exact preservesCoeffs_of_mem_presAt hB hV hK A.F.var m hR hp

lemma isInvariantIdeal_of_isStrictlyStable (hT : HasTorusPresentations k) (A : UniformizerFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) (h : IsStrictlyStable A.c J) :
    A.F.G.IsInvariantIdeal A.space J :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ).2 fun R hR => h R hR _ (Or.inl rfl)

lemma preservesCoeffs_torus_of_isStableIdeal (hT : HasTorusPresentations k) (A : UniformizerFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.IsStableIdeal J) :
    ∀ R ∈ A.space, PreservesCoeffs A.c.tor.τ (J R) :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ.1.1).1 hJ.1.2.1

lemma isStableIdeal_of_isStrictlyStable (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (A : UniformizerFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    (hc : Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π) (hs : IsStrictlyStable A.c J) : A.IsStableIdeal J := by
  refine ⟨⟨hJ, isInvariantIdeal_of_isStrictlyStable hT A hJ hs, fun R hR => ?_⟩, fun m hm R hR p hp f hf d => ?_⟩
  · rw [hI.pull_self A.F.var A.F.idl hR]; exact hc R hR
  · exact mem_integralClosureIdeal_of_mem hIc (hs R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)

lemma isStrictlyStable_of_isStableIdeal (hT : HasTorusPresentations k) (A : UniformizerFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (h : A.IsStableIdeal J)
    (hcl : ∀ R ∈ A.space, Desingularization.LogRegularModels.integralClosureIdeal R (J R) ⊆ J R) : IsStrictlyStable A.c J := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact preservesCoeffs_torus_of_isStableIdeal hT A h R hR
  · exact fun f hf d => hcl R hR (h.2 m hm R hR p hp f hf d)

end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties
