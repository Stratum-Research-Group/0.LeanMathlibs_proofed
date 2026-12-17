import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterStep
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isIdealSheaf_congr {W : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : IsCoherentIdeal W J) (he : ∀ R ∈ W, J R = J' R) : IsCoherentIdeal W J' := by
  intro A hA hAW
  obtain ⟨S, hS, hSA, hne, heq⟩ := h A hA hAW
  exact ⟨S, hS, hSA, hne, fun R hR => (he R (hAW hR)).symm.trans (heq R hR)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isInvariantIdealSheaf_congr {j : ℕ} {G : TorusGrading Λ K j} {W : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : G.IsHomogeneousIdeal W J)
    (he : ∀ R ∈ W, J R = J' R) : G.IsHomogeneousIdeal W J' := by
  intro A hA hAi hAW
  obtain ⟨S, hSA, hS, heq⟩ := h A hA hAi hAW
  exact ⟨S, hSA, hS, fun R hR => (he R (hAW hR)).symm.trans (heq R hR)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isCosupportedIn_congr {W : PointSpace Λ K} {J J' π : IdealSheaf Λ K} (h : IsCosupportedIn W J π) (he : ∀ R ∈ W, J R = J' R) :
    IsCosupportedIn W J' π := fun R hR => (he R hR) ▸ h R hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.spanIn_mono_subalgebra {R S : Subalgebra Λ K} (h : R ≤ S) (X : Set K) : spanIn R X ⊆ spanIn S X := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_spanIn_of_le h X]
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn S _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.pullback_eq_spanIn_singleton_of_forall_eq {Y : PointSpace Λ K} {J : IdealSheaf Λ K} {t : K} (hJ : ∀ R ∈ Y, J R = spanIn R {t})
    {S : Subalgebra Λ K} (hS : ∃ R ∈ Y, Dominates S R) : pullback Y J S = spanIn S {t} := by
  unfold pullback
  apply Set.Subset.antisymm
  · apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn
    rintro f ⟨R, hR, hd, hf⟩
    rw [hJ R hR] at hf
    exact spanIn_mono_subalgebra hd.1 _ hf
  · obtain ⟨R, hR, hd⟩ := hS
    apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn
    rw [Set.singleton_subset_iff]
    apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn
    exact ⟨R, hR, hd, by rw [hJ R hR]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn R {t} rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isUnit_of_dominates {R S : Subalgebra Λ K} (h : Dominates S R) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h.1 hf.1, hf.2.1, h.1 hf.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties Λ) [FaithfulSMul Λ K] {W : PointSpace Λ K} (hW : IsNormalVariety W)
    {J : IdealSheaf Λ K} {R₀ S S' : Subalgebra Λ K} (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hS' : IsLocalSubalgebra S')
    (hd' : Dominates S' R₀) (hSS : Dominates S S') (hP : IsPrincipalAt (pullback W J) S') : IsPrincipalAt (pullback W J) S := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [hI.pull_at hW hR₀ hS (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hSS hd')]
  rw [hI.pull_at hW hR₀ hS' hd'] at hg
  rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_spanIn_of_le hSS.1, hg, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_spanIn_of_le hSS.1]
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.windowHypotheses_congr {p : ℕ} [Fact p.Prime] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop} {V : PointSpace Λ K} {T T' : IdealSheaf Λ K} {r₀ : ℕ}
    (h : WindowHypotheses (p := p) F eqv V T r₀) (he : ∀ R ∈ V, T R = T' R) : WindowHypotheses (p := p) F eqv V T' r₀ := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨hI, hInv, hm⟩, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨isIdealSheaf_congr hI he, isInvariantIdealSheaf_congr hInv he, fun R hR => ?_⟩, fun R hR t ht => ?_, h8⟩
  · obtain ⟨m, hmM, hmeq⟩ := hm R hR
    exact ⟨m, hmM, (he R hR).symm.trans hmeq⟩
  · exact h7 R hR t ((he R hR).trans ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.exists_ne_zero_of_mem_spanIn_ne_zero {R : Subalgebra Λ K} {A : Set K} {f : K} (hf : f ∈ spanIn R A) (hne : f ≠ 0) :
    ∃ a ∈ A, a ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  have hA : A ⊆ {0} := fun a ha => h a ha
  have := Submodule.span_mono (R := R) hA hf
  rw [Submodule.span_singleton_eq_bot.2 rfl] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.exists_mem_ne_zero_of_isOpenSubspace {W Wm : PointSpace Λ K} {J : IdealSheaf Λ K} (hWo : IsOpenSubspace W Wm) (hJ : IsCoherentIdeal W J) {R : Subalgebra Λ K}
    (hR : R ∈ W) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨A, hA, hRA, hAW⟩ := hWo.2 R hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, heq⟩ := hJ A hA hAW
  exact ⟨f, by rw [heq R hRA]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn R S hfS, hf0⟩
end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.pullback_pullToExtension_eq (hV : VarietyProperties Λ) [FaithfulSMul Λ K] {X : PointSpace Λ K} (hX : IsNormalVariety X) {Y : PointSpace Λ K₂}
    {J : IdealSheaf Λ K} {S : Subalgebra Λ K₂} (hS : IsLocalSubalgebra (comapBase (K := K) S)) {R₀ : Subalgebra Λ K₂} (hR₀ : R₀ ∈ Y)
    (hd : Dominates S R₀) {R₁ : Subalgebra Λ K} (hR₁ : R₁ ∈ X) (hd1 : Dominates (comapBase (K := K) R₀) R₁) :
    pullback Y (pullToExtension X J) S = pullToExtension X J S := by
  unfold pullback
  apply Set.Subset.antisymm
  · apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn
    rintro f ⟨R, hR, hdR, hf⟩
    unfold pullToExtension at hf
    refine spanIn_mono_subalgebra hdR.1 _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn ?_ hf)
    rintro _ ⟨g, ⟨R₂, hR₂, hd2, hg⟩, rfl⟩
    apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn
    exact ⟨g, ⟨R₂, hR₂, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_comapBase hdR) hd2, hg⟩, rfl⟩
  · apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn
    rintro _ ⟨g, ⟨R₂, hR₂, hd2, hg⟩, rfl⟩
    have e : R₂ = R₁ := hV.dom_eq hX hR₂ hR₁ hS hd2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_comapBase hd) hd1)
    subst e
    apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn
    exact ⟨R₀, hR₀, hd, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn R₀ _ ⟨g, ⟨R₂, hR₂, hd1, hg⟩, rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.exists_dominated_of_ne_zero_mem_pullback_pullToExtension {X : PointSpace Λ K} {Y : PointSpace Λ K₂} {J : IdealSheaf Λ K} {S : Subalgebra Λ K₂} {f : K₂}
    (hf : f ∈ pullback Y (pullToExtension X J) S) (hne : f ≠ 0) :
    ∃ R₀ ∈ Y, Dominates S R₀ ∧ ∃ R₁ ∈ X, Dominates (comapBase (K := K) R₀) R₁ := by
  obtain ⟨a, ⟨R₀, hR₀, hd, ha⟩, ha0⟩ := exists_ne_zero_of_mem_spanIn_ne_zero hf hne
  obtain ⟨_, ⟨g, ⟨R₁, hR₁, hd1, -⟩, rfl⟩, -⟩ := exists_ne_zero_of_mem_spanIn_ne_zero ha ha0
  exact ⟨R₀, hR₀, hd, R₁, hR₁, hd1⟩
end

end LogStepPreservation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
