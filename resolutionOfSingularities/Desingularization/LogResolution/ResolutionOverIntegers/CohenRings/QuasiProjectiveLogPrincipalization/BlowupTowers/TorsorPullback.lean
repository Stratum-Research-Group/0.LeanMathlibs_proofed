import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorCongr
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

class _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.TorsorPullbackAxioms (k : Type u) [CommRing k] : Prop where
  uu : TorusFrameHypotheses.RadiusQuotientIsUnitOverTorsor k
  tov : TorusFrameHypotheses.RadiusTorsorDominatesBase k
  pq : TorusFrameHypotheses.PullToExtensionIsAdmissible k

namespace RegularLogResolutionOfTorsor
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution  

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.spec_nonempty (A : Subalgebra Λ K) : (spec A).Nonempty := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  exact ⟨localizationAt A M, M, hM.isPrime, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isCoherentIdeal_empty (J : IdealSheaf Λ K) : IsCoherentIdeal (∅ : PointSpace Λ K) J := fun A _ hA => by
  obtain ⟨R, hR⟩ := spec_nonempty A
  exact absurd (hA hR) (Set.notMem_empty R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isHomogeneousIdeal_empty {j : ℕ} (G : TorusGrading Λ K j) (J : IdealSheaf Λ K) : G.IsHomogeneousIdeal (∅ : PointSpace Λ K) J :=
  fun A _ _ hA => by
  obtain ⟨R, hR⟩ := spec_nonempty A
  exact absurd (hA hR) (Set.notMem_empty R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.normalizedBlowup_empty (J : IdealSheaf Λ K) : normalizedBlowup (∅ : PointSpace Λ K) J = ∅ := by
  ext R
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨R₀, hR₀, -⟩
  exact hR₀

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isOpenSubspace_empty (W : PointSpace Λ K) : IsOpenSubspace (∅ : PointSpace Λ K) W :=
  ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.pullback_principalIdeal_of_dominates {W : PointSpace Λ K} {t : K} {R : Subalgebra Λ K} (h : ∃ R₀ ∈ W, Dominates R R₀) :
    pullback W (principalIdeal t) R = spanIn R {t} := by
  obtain ⟨R₀, hR₀, hd⟩ := h
  apply Set.Subset.antisymm
  · apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn
    rintro f ⟨R₁, -, hd₁, hf⟩
    have e : spanIn R (spanIn R₁ {t}) = spanIn R {t} := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_spanIn_of_le hd₁.1 {t}
    rw [← e]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn R _ hf
  · apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_subset_spanIn
    rw [Set.singleton_subset_iff]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn R _ ⟨R₀, hR₀, hd, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.subset_spanIn R₀ {t} rfl⟩

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.radiusTorsorHypothesis_congr {V : PointSpace Λ K} {T T' : IdealSheaf Λ K} {r₀ : ℕ} (hW : WindowHypotheses (p := p) F eqv V T r₀)
    (h : ∀ R ∈ V, T R = T' R) : WindowHypotheses (p := p) F eqv V T' r₀ := by
  obtain ⟨hmod, hsnc, hinv, heqv, hQP, ⟨hTidl, hTinv, hTmono⟩, hpow, htr⟩ := hW
  refine ⟨hmod, hsnc, hinv, heqv, hQP, ⟨?_, ?_, ?_⟩, ?_, htr⟩
  · intro A hA hAV
    obtain ⟨S, h1, h2, h3, e⟩ := hTidl A hA hAV
    exact ⟨S, h1, h2, h3, fun R hR => (h R (hAV hR)) ▸ e R hR⟩
  · intro A hA hGA hAV
    obtain ⟨S, h1, h2, e⟩ := hTinv A hA hGA hAV
    exact ⟨S, h1, h2, fun R hR => (h R (hAV hR)) ▸ e R hR⟩
  · intro R hR
    obtain ⟨m, hm, e⟩ := hTmono R hR
    exact ⟨m, hm, (h R hR) ▸ e⟩
  · intro R hR t ht
    exact hpow R hR t ((h R hR).symm ▸ ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.radiusTorsorHypothesis_pullback_self {V : PointSpace Λ K} {t : K} {r₀ : ℕ} (hW : WindowHypotheses (p := p) F eqv V (principalIdeal t) r₀) :
    WindowHypotheses (p := p) F eqv V (pullback V (principalIdeal t)) r₀ :=
  radiusTorsorHypothesis_congr hW (fun R hR => (pullback_principalIdeal_of_dominates ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_refl R⟩).symm)

end
end RegularLogResolutionOfTorsor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u
namespace RegularLogResolutionOfTorsor
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution  

section
variable {Λ K : Type u} [CommRing Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations Λ] [Field K] [Algebra Λ K]
  [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {om : UntiltPointRel Vp Λ K tb} {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.radiusTorsorHypothesis_normalizedBlowup (hT1 : RadiusHypothesisPersists F om eqv) (hAC : MonicPolynomialsHaveRoots Vp) (hK : EquivarianceIsPreserved F om eqv) {V : PointSpace Λ K} {t : K} {r₀ : ℕ}
    {mm : IdealSheaf Λ K} (hW : WindowHypotheses (p := p) F eqv V (principalIdeal t) r₀) (h1 : IsCoherentIdeal V mm) (h2 : F.G.IsHomogeneousIdeal V mm)
    (h3 : ∀ R ∈ V, IsMonomialIdealAt (frameBoundaryIdeal F) mm R) (hs : ∀ R ∈ normalizedBlowup V mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) :
    WindowHypotheses (p := p) F eqv (normalizedBlowup V mm) (principalIdeal t) r₀ := by
  have hinv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup V mm) := by
    rcases V.eq_empty_or_nonempty with he | hne
    · subst he
      rw [normalizedBlowup_empty]
      intro R hR
      exact absurd hR (Set.notMem_empty R)
    · obtain ⟨W, hWm, hVW⟩ := hW.1
      have hv := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) hWm hVW hne).1
      exact ((ModelAxioms.normalizedBlowupProperties Λ).var hv h1).2.2.2 F.G hW.2.2.1 h2
  have hres := hT1 hAC hK V (normalizedBlowup V mm)
    (principalIdeal t) mm r₀ hW (Or.inr ⟨mm, h1, h2, h3, rfl⟩) hinv hs
  exact radiusTorsorHypothesis_congr hres (fun R hR => pullback_principalIdeal_of_dominates (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.exists_center_mem_normalizedBlowup {W Wm : PointSpace Λ K} {mm : IdealSheaf Λ K} {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hWm : F.IsBlowupModel Wm)
    (hWo : IsOpenSubspace W Wm) (hinv : F.G.IsCoveredByHomogeneousCharts W) (h1 : IsCoherentIdeal W mm) (h2 : F.G.IsHomogeneousIdeal W mm)
    (h3 : ∀ R ∈ W, IsMonomialIdealAt (frameBoundaryIdeal F) mm R) (hw : w ∈ F.normSphere) (hR : R ∈ W) (hc : w.IsCentredAt R) :
    ∃ R' ∈ normalizedBlowup W mm, w.IsCentredAt R' := by
  have hv := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWo ⟨R, hR⟩).1
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (ModelAxioms.normalizedBlowupProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWo hinv
    ⟨h1, h2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableBlowupLevel.isCosupportedIn_of_isMonomialIdealAt (ModelAxioms.varietyProperties Λ) hv h1 h3⟩ hw.1 hR hc
end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations Λ] [Field K]
  [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂]
  {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)} {T : K₂} {r₀ : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.radiusTorsor_empty : radiusTorsor F (∅ : PointSpace Λ K) r₀ T = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 (fun R hR => ?_)
  obtain ⟨A, m₁, m₂, hD, -⟩ := hR
  obtain ⟨R₀, h⟩ := spec_nonempty A
  exact hD.2.2.1 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isOpenSubspace_radiusTorsor {O V : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) (hV : IsOpenSubspace V (normalizedBlowup F.X J))
    (hOV : IsOpenSubspace O V) (hOi : F.G.IsCoveredByHomogeneousCharts O) (hVi : F.G.IsCoveredByHomogeneousCharts V) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (hr : 0 < r₀) (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) : IsOpenSubspace (radiusTorsor F O r₀ T) (radiusTorsor F V r₀ T) := by
  have hT := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.torsorOpenInPulledModel (ModelAxioms.chartAxioms Λ) (ModelAxioms.gradingProperties Λ) (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) (ModelAxioms.krullDomainProperty Λ)
    (ModelAxioms.normalizationFinite Λ) (ModelAxioms.idealSheafProperties Λ) (ModelAxioms.normalizedBlowupProperties Λ) F F₂
  have hO : IsOpenSubspace O (normalizedBlowup F.X J) := ⟨hOV.1.trans hV.1, hOV.2⟩
  obtain ⟨e1, h1⟩ := hT O J r₀ T hJ hO hOi hπ hr hRadiusTorsor
  obtain ⟨e2, -⟩ := hT V J r₀ T hJ hV hVi hπ hr hRadiusTorsor
  refine ⟨?_, h1.2⟩
  rw [e1, e2]
  rintro R ⟨hR, hd⟩
  exact ⟨hR, hOV.1 hd⟩
end

end RegularLogResolutionOfTorsor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
