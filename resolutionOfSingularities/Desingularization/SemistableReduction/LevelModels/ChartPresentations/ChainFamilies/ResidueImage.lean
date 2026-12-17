import Desingularization.SemistableReduction.SeriesFamilies.ResidueImage
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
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

lemma dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

lemma isPt_of_mem (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, _⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubalgebra R := (hB.pt (isPt_of_mem hV hW hR)).1

lemma normal_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsNormal R := (hB.pt (isPt_of_mem hV hW hR)).2.1

lemma le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

lemma isMove_localPresentation (p : LocalPresentation k K) : IsDeformation p.τ := p.id0

lemma mem_residueImage {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R : Subalgebra k K} {x : K'} :
    x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  simp [residueImage, Subalgebra.mem_map, Subalgebra.mem_comap]

lemma residueImage_le_normalize {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R : Subalgebra k K) :
    residueImage ρ R ≤ Desingularization.LogRegularModels.normalization (residueImage ρ R) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral (residueImage ρ R) x
  exact isIntegral_algebraMap (R := residueImage ρ R) (A := K') (x := ⟨x, hx⟩)

lemma residueImage_eq_map {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {O : Subalgebra k K} (h : O ≤ ξ) :
    residueImage ρ O = (⊤ : Subalgebra k O).map (ρ.comp (Subalgebra.inclusion h)) := by
  ext x
  rw [mem_residueImage, Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, trivial, by simp⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨Subalgebra.inclusion h a, a.2, rfl⟩

lemma residueImage_fg {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {O : Subalgebra k K} (h : O ≤ ξ) (hO : O.FG) :
    (residueImage ρ O).FG := by
  rw [residueImage_eq_map ρ h]
  exact Subalgebra.FG.map _ ((Subalgebra.fg_top O).2 hO)

lemma spansFractionField_residueImage (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K}
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) : SpansFractionField (residueImage ρ O) := by
  intro x
  obtain ⟨f, rfl⟩ := hρ.1 x
  obtain ⟨hOξ, hloc⟩ := (hB.spec_iff.1 hξ).2
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hloc f f.2
  have hbne : ρ ⟨b, hOξ hb⟩ ≠ 0 := fun h => (hρ.2 _).1 h hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, mem_residueImage.2 ⟨_, ha, rfl⟩, ρ ⟨b, hOξ hb⟩, mem_residueImage.2 ⟨_, hb, rfl⟩, hbne, ?_⟩
  rw [eq_div_iff hbne, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [hfab, div_mul_cancel₀ _ hbu.2.1]

lemma adjoin_range_residueMap_eq_top (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K}
    (h : O ≤ ξ) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) :
    IntermediateField.adjoin k (Set.range (ρ.comp (Subalgebra.inclusion h)) ∪
      Set.range (Empty.elim : Empty → K')) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, _, rfl⟩ := spansFractionField_residueImage hB hρ hξ x
  have h1 : ∀ y ∈ residueImage ρ O, y ∈ IntermediateField.adjoin k (Set.range (ρ.comp (Subalgebra.inclusion h)) ∪
      Set.range (Empty.elim : Empty → K')) := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hy
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨f, hf⟩, rfl⟩)
  exact div_mem (h1 a ha) (h1 b hb)

lemma preservesCoeffs_and_radius_mem_of_chartAlgebra_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {ξ : Subalgebra k K}
    (hξ : ξ ∈ X) (m : ChartFamily X) (i : m.ι) (hi : m.A i ≤ ξ) :
    PreservesCoeffs (m.p i).τ ξ ∧ (m.p i).T ∈ ξ ∧ ξ ∈ Desingularization.LogRegularModels.spec (m.A i) := by
  have hsp : ξ ∈ Desingularization.LogRegularModels.spec (m.A i) := hV.chart_mem hX (m.chart i).2.1 hξ hi
  have hk := hK.kalg (m.chart i).2.2.1
  exact ⟨hK.kloc (m.p i).τ (isMove_localPresentation _) hk.1 (hB.spec_iff.1 hsp).2, hi hk.2, hsp⟩

lemma closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
  ext f
  simp only [closureIdeal, Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq]
  exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

lemma pres_mem_presAt_of_mem_spec {X : Desingularization.LogRegularModels.Model k K} (m : ChartFamily X) (i : m.ι) {R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec (m.A i)) :
    m.p i ∈ m.presAt R := ⟨i, rfl, R, h, dominates_refl R⟩

lemma exists_eq_pres_mem_spec_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (m : ChartFamily X) {R : Subalgebra k K}
    (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presAt R) : ∃ i, p = m.p i ∧ R ∈ Desingularization.LogRegularModels.spec (m.A i) := by
  obtain ⟨i, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨i, rfl, hV.chart_mem hX (m.chart i).2.1 hR ((le_of_mem_spec hB hR₀).trans hd.1)⟩

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily
