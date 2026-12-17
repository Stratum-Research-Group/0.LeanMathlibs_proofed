import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryPullbackPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorFrameConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorFrameConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator 
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.mem_radiusTorsor_of_mem_model_pullUp {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] [FaithfulSMul Λ K]
    (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ) (hI : IdealSheafProperties Λ)
    (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) {J : IdealSheaf Λ K} {r₀ : ℕ} {T : K₂}
    (hJ : F.IsAdmissibleIdeal F.X J) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀) (hRad : IsRadiusTorsorVariable F F₂ T r₀)
    (hne : (normalizedBlowup F.X J).Nonempty) {R' : Subalgebra Λ K₂} (hR'n : R' ∈ normalizedBlowup F₂.X (pullToExtension F.X J)) :
    R' ∈ radiusTorsor F (normalizedBlowup F.X J) r₀ T := by
  have : FaithfulSMul Λ K₂ := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := Λ) (K := K)
  obtain ⟨hTt, hTK, hX₂, -⟩ := hRad
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  obtain ⟨hJi, hJinv, -⟩ := id hJ
  obtain ⟨hW₁var, hW₁mod, -, hW₁inv⟩ := hN.var F.var hJi
  have hW₁W₁ : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun _ hR => hv.pt hW₁var hR⟩
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt hXX F.idl hR).1
  have hgen : ∀ R₀ ∈ F.X, ∀ g, F.π R₀ = spanIn R₀ {g} → g ≠ 0 := by
    intro R₀ hR₀ g hg hg0
    obtain ⟨-, -, T', -, ⟨f, hfT, hf0⟩, hT'⟩ := hI.at_pt hXX F.idl hR₀
    have hf : f ∈ F.π R₀ := by rw [hT']; exact Submodule.subset_span hfT
    rw [hg, hg0] at hf
    have hf' : f ∈ Submodule.span R₀ ({0} : Set K) := hf
    rw [Submodule.span_zero_singleton] at hf'
    exact hf0 ((Submodule.mem_bot _).1 hf')
  have hWmod : F.IsBlowupModel (normalizedBlowup F.X J) := hm.isModel_blowup (hm.self F).1 hJ
  have hpI := hI.pull_idl F.var hW₁W₁ hW₁mod.1 F.idl
  have hpIdl : IsCoherentIdeal (normalizedBlowup F.X J) (frameBoundaryIdeal F) := hpI.1
  have hpInv : F.G.IsHomogeneousIdeal (normalizedBlowup F.X J) (frameBoundaryIdeal F) := hpI.2.2 F.G F.inv (hW₁inv F.G F.inv hJinv) F.πinv
  have hPW : ∀ R ∈ normalizedBlowup F.X J, frameBoundaryIdeal F R ⊆ R ∧ pullback F.X F.π R ⊆ R ∧ ∃ g, g ≠ 0 ∧ g ∈ R ∧
      frameBoundaryIdeal F R = spanIn R {g} ∧ pullback F.X F.π R ⊆ spanIn R {g} := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hW₁mod.1 R hR
    obtain ⟨g, hg⟩ := hPr R₀ hR₀
    obtain ⟨A, -, hRA, -⟩ := hv.pt hW₁var hR
    have hloc : IsLocalSubalgebra R := (hb.spec_iff.1 hRA).1
    have heq : pullback F.X F.π R = spanIn R {g} := by
      rw [hI.pull_at F.var hR₀ hloc hd, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]
    have hle : pullback F.X F.π R ⊆ R := RadiusTorsor.pullback_subset_of_forall hπR R
    have hgm : g ∈ pullback F.X F.π R := by rw [heq]; exact Submodule.subset_span rfl
    exact ⟨hle, hle, g, hgen R₀ hR₀ g hg, hle hgm, heq, heq.le⟩
  have hHX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r₀ := by
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F (hm.self F).1 hXX ⟨⊤, hv.top F.var⟩ F.inv hr F.idl F.πinv (fun R hR => ?_)
    obtain ⟨g, hg⟩ := hPr R hR
    have hp := hI.pull_self F.var F.idl hR
    have hgm : g ∈ F.π R := by rw [hg]; exact Submodule.subset_span rfl
    exact ⟨hπR R hR, hp ▸ hπR R hR, g, hgen R hR g hg, hπR R hR hgm, hg, by rw [hp, hg]⟩
  have hH1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X J) (normalizedBlowup F.X J) (frameBoundaryIdeal F) unitIdeal r₀ :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F hWmod hW₁W₁ hne (hW₁inv F.G F.inv hJinv) hr hpIdl hpInv hPW
  have setup : ∀ R₀ ∈ F.X, ∃ (A : Subalgebra Λ K) (n₁ n₂ : K) (S : Set K),
      IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ ∧ R₀ ∈ spec A ∧ S.Finite ∧ IsGeneratedOn A J S ∧ (∀ s ∈ S, IsHomogeneous F.G s) ∧
      (∀ s ∈ S, s ≠ 0) := by
    intro R₀ hR₀
    obtain ⟨A, n₁, n₂, hD, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F F.X F.X F.π unitIdeal r₀ hHX R₀ hR₀
    obtain ⟨S, hSf, hSg, hSh, hS0, -⟩ := hI.inv_fin hJi hJinv hD.1 hD.2.1 hD.2.2.1
    exact ⟨A, n₁, n₂, S, hD, hRA, hSf, hSg, hSh, hS0⟩
  have hX₂var : IsNormalVariety F₂.X := by
    rw [hX₂]; exact radiusTorsorIsVariety_of_krullDomainProperty (k := Λ) hb hgr hm hk hnf K j F F.X F.X F.π unitIdeal r₀ hHX K₂ T hTt hTK
  have htr := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk
  have trX : ∀ A n₁ n₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ → ∀ R' ∈ spec (radiusTorsorChart A n₁ n₂ r₀ T),
      comapBase (K := K) R' ∈ spec A := fun A n₁ n₂ hD R' hR' =>
    htr K j F F.X F.X F.π unitIdeal r₀ hHX K₂ T hTt hTK R' ⟨A, n₁, n₂, hD, hR'⟩ A n₁ n₂ hD hR'
  have blcD : ∀ (A : Subalgebra Λ K) n₁ n₂ (S : Set K), IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ → S.Finite →
      IsGeneratedOn A J S → (∀ s ∈ S, IsHomogeneous F.G s) → ∀ t ∈ S, t ≠ 0 →
      IsRadiusTorsorChartData F.G (normalizedBlowup F.X J) (frameBoundaryIdeal F) unitIdeal (normalizedBlowupChart A S t) n₁ n₂ := by
    intro A n₁ n₂ S hD hSf hSg hSh t ht ht0
    obtain ⟨hA, hAi, hAX, hn₁, hn₂, hd₁, hd₂, hgn⟩ := hD
    have hBc := hN.blc_chart (s := t) hA hSf
    have hspec : spec (normalizedBlowupChart A S t) ⊆ normalizedBlowup F.X J := fun R hR => ((hN.charts F.var hAX hSg).2 ⟨t, ht, ht0, hR⟩).1
    refine ⟨hBc.1, hBc.2 F.G hAi hSh (hSh t ht), hspec, ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t hn₁, ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t hn₂, hd₁,
      hd₂, fun R hR => ⟨ToricExtensionNormalizedBlowup.pullback_eq_spanIn_of_mem_normalizedBlowupChart hb hI F.var hAX (fun R hR => (hgn R hR).1) hR, ?_⟩⟩
    have hloc := (hb.spec_iff.1 hR).1
    obtain ⟨R₁, ⟨hR₁A, hd⟩, -⟩ := hb.centre hloc ((ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t).trans (RadiusTorsor.le_of_mem_spec hR))
    have hu : IsUnitIn R₁ n₂ := RadiusTorsor.isUnitIn_of_one_mem_spanIn (RadiusTorsor.le_of_mem_spec hR₁A hn₂)
      (by rw [← (hgn R₁ hR₁A).2]; exact R₁.one_mem)
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.spanIn_singleton_eq_of_isUnitIn (LaurentAdjoin.isUnitIn_of_le hd.1 hu)]; rfl
  have genC : ∀ (A : Subalgebra Λ K) n₁ n₂ (S : Set K), IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ → IsGeneratedOn A J S →
      IsGeneratedOn (radiusTorsorChart A n₁ n₂ r₀ T) (pullToExtension F.X J) (algebraMap K K₂ '' S) := by
    intro A n₁ n₂ S hD hSg
    refine ⟨?_, fun R'' hR'' => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩; exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A n₁ n₂ r₀ T ⟨f, hSg.1 hf, rfl⟩
    · have hRA := trX A n₁ n₂ hD R'' hR''
      have hRX := hD.2.2.1 hRA
      have hloc : IsLocalSubalgebra (comapBase (K := K) R'') := (hb.spec_iff.1 hRA).1
      exact ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRX (RadiusTorsor.dominates_refl _)
        (fun R₃ hR₃ hd₃ => hv.dom_eq F.var hR₃ hRX hloc hd₃ (RadiusTorsor.dominates_refl _)) (hSg.2 _ hRA)
  have specC : ∀ (A : Subalgebra Λ K) n₁ n₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ →
      spec (radiusTorsorChart A n₁ n₂ r₀ T) ⊆ F₂.X := by
    intro A n₁ n₂ hD R' hR'; rw [hX₂]; exact ⟨A, n₁, n₂, hD, hR'⟩
  obtain ⟨R₁', hR₁', -, -, -, -, -, -, hdom⟩ := id hR'n
  rw [hX₂] at hR₁'
  obtain ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ := hR₁'
  have hR₀ := trX A₁ p₁ p₂ hD₁ R₁' hR₁s
  obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hSf, hSg, hSh, hS0⟩ := setup _ (hD₁.2.2.1 hR₀)
  have hR₁C := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHX hTt hTK hD₁ hD₀ hR₁s hR₀A
  obtain ⟨s, ⟨t, ht, rfl⟩, -, hR'B⟩ := (hN.charts hX₂var (specC A₀ n₁ n₂ hD₀) (genC A₀ n₁ n₂ S hD₀ hSg)).1
    ⟨hR'n, (RadiusTorsor.le_of_mem_spec hR₁C).trans hdom.1⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.normalizedBlowupChart_radiusTorsorChart hb] at hR'B
  exact ⟨_, n₁, n₂, blcD A₀ n₁ n₂ S hD₀ hSf hSg hSh t ht (hS0 t ht), hR'B⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.trace_mem_model_of_mem_model_pullUp {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] [FaithfulSMul Λ K]
    (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ) (hI : IdealSheafProperties Λ)
    (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) {J : IdealSheaf Λ K} {r₀ : ℕ} {T : K₂}
    (hJ : F.IsAdmissibleIdeal F.X J) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀) (hRad : IsRadiusTorsorVariable F F₂ T r₀)
    (hne : (normalizedBlowup F.X J).Nonempty) {R' : Subalgebra Λ K₂} (hR'n : R' ∈ normalizedBlowup F₂.X (pullToExtension F.X J)) :
    comapBase (K := K) R' ∈ normalizedBlowup F.X J := by
  have h := mem_radiusTorsor_of_mem_model_pullUp hb hgr hv hm hk hnf hI hN F F₂ hJ hPr hr hRad hne hR'n
  obtain ⟨hJi, -, -⟩ := id hJ
  have hW₁var := (hN.var F.var hJi).1
  have hW₁W₁ : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun _ hR => hv.pt hW₁var hR⟩
  have hinv := (hN.var F.var hJi).2.2.2 F.G F.inv hJ.2.1
  have heq := (torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN F F₂ (normalizedBlowup F.X J) J r₀ T hJ hW₁W₁ hinv hPr hr hRad).1
  rw [heq] at h
  exact h.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace
