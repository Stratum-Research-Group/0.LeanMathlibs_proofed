import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isLogRegular_of_isStrictNormalCrossingsPrincipal {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegular π R := by
  obtain ⟨⟨C, -⟩, -⟩ := h
  exact ⟨C⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isOpenSubspace_trans {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A B C : PointSpace k K} (h1 : IsOpenSubspace A B)
    (h2 : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨h1.1.trans h2.1, h1.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.normalizedBlowup_eq_empty_of_not_nonempty {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : PointSpace k K} (J : IdealSheaf k K)
    (h : ¬ W.Nonempty) : normalizedBlowup W J = ∅ := by
  ext R'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hR
  obtain ⟨R, hR, -⟩ := hR
  exact h ⟨R, hR⟩

section
variable {k : Type u} [CommRing k] [IsLocalRing k] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations k]
variable {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} [FaithfulSMul k (T.Kf i)]
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φ : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isEquivariant_empty : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) (∅ : PointSpace k (T.Kf i)) := by
  refine ⟨fun _ h => by simp at h, fun P hP => ?_⟩
  obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP
  simp at hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isStableAdmissibleIdeal_stableAtLevel {s : IdealSheaf k (T.Kf i)} (h : IsStableOnCube V tb B T i s) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal (T.X' i).F (stableAtLevel V tb B T i) s :=
  ⟨DescentDomains.idealCondition_of_stableOnTower h, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isStableOn_blowupLogRegularLocus {s : IdealSheaf k (T.Kf i)} (h : IsStableOnCube V tb B T i s) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V tb (some B.N) (T.X' i) (T.X' i).F.X (blowupLogRegularLocus (T.X' i).F s) s :=
  ⟨h.1, h.2.1, h.2.2.1, fun P hP Q hQ =>
    h.2.2.2 P (untiltTube_normalizedBlowup_subset _ _ _ (untiltTube_mono (T.X' i).F (by intro R hR; exact hR.1) hP)) Q hQ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isEquivariant_normalizedBlowup_blowupLogRegularLocus (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tb) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hZ : FrobeniusLiftBase k p κ red sb tb φ)
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hp : IsAdmissibleBase k p tb B) {s m : IdealSheaf k (T.Kf i)} (hs : IsStableOnCube V tb B T i s)
    (hm1 : IsCoherentIdeal (blowupLogRegularLocus (T.X' i).F s) m) (hm2 : (T.X' i).F.G.IsHomogeneousIdeal (blowupLogRegularLocus (T.X' i).F s) m)
    (hm3 : ∀ R ∈ blowupLogRegularLocus (T.X' i).F s, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) m R) :
    (T.X' i).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s) m) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s) m) := by
  by_cases hne : (blowupLogRegularLocus (T.X' i).F s).Nonempty
  · have hq := DescentDomains.idealCondition_of_stableOnTower hs
    obtain ⟨hgv, hgo, hgi⟩ := TorusFrameHypotheses.blowupLogRegularLocus_isNormalVariety (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) (ModelAxioms.normalizedBlowupProperties k) hGO
      (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hp.2.1 _) (TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) _) hq hne
    have inv := ((ModelAxioms.normalizedBlowupProperties k).var hgv hm1).2.2.2 (T.X' i).F.G hgi hm2
    have eG := (hA K (T.Kf i) p O V κ red _ _ sb tb φ hZ hAC hCy (BaseBoundaryVariety.baseInvertibleBoundaryVariety hp) (some B.N) i (T.X' i) ⟨B.N_pos, B.snc⟩ s
      (blowupLogRegularLocus (T.X' i).F s) hq hgo hne hgi (fun R hR => hR.2) (isStableOn_blowupLogRegularLocus hs)).1
    exact ⟨inv, (hBb K (T.Kf i) p O V κ red _ _ sb tb φ hZ hAC hCy (BaseBoundaryVariety.baseInvertibleBoundaryVariety hp) (some B.N) i (T.X' i) ⟨B.N_pos, B.snc⟩ (normalizedBlowup (T.X' i).F.X s)
      (blowupLogRegularLocus (T.X' i).F s) ⟨s, hq, rfl⟩ hgo hgi eG).2 m hm1 hm2 hm3⟩
  · rw [normalizedBlowup_eq_empty_of_not_nonempty m hne]
    exact ⟨isCoveredByHomogeneousCharts_empty _, isEquivariant_empty⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.principalLocus (F : EquivariantBoundaryVariety k (T.Kf i) i) (s m J : IdealSheaf k (T.Kf i)) : PointSpace k (T.Kf i) :=
  {R | R ∈ normalizedBlowup (blowupLogRegularLocus F s) m ∧ IsPrincipalAt (pullback F.X J) R}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.principalLocus_isOpenSubspace_and_isPrincipalAt (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tb) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hPL : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions.PrincipalLocusHomogeneous k)
    (hZ : FrobeniusLiftBase k p κ red sb tb φ) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hp : IsAdmissibleBase k p tb B)
    {s m s' ψn ψd : IdealSheaf k (T.Kf i)} (hs : IsStableOnCube V tb B T i s) (hs' : IsStableOnCube V tb B T i s')
    (hψn : IsStableOnCube V tb B T i ψn) (hψd : IsStableOnCube V tb B T i ψd)
    (hm1 : IsCoherentIdeal (blowupLogRegularLocus (T.X' i).F s) m) (hm2 : (T.X' i).F.G.IsHomogeneousIdeal (blowupLogRegularLocus (T.X' i).F s) m)
    (hm3 : ∀ R ∈ blowupLogRegularLocus (T.X' i).F s, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) m R)
    (hmo : IsOpenSubspace (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s) m) (normalizedBlowup (T.X' i).F.X s'))
    (hsnc : ∀ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R) :
    let C := principalLocus (T.X' i).F s m (idealMul ψn ψd)
    IsOpenSubspace C (normalizedBlowup (T.X' i).F.X s') ∧ (T.X' i).F.G.IsCoveredByHomogeneousCharts C ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) C ∧
      ∀ R ∈ C, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R ∧ IsPrincipalAt (pullback (T.X' i).F.X ψn) R ∧ IsPrincipalAt (pullback (T.X' i).F.X ψd) R := by
  intro C
  have hq' := DescentDomains.idealCondition_of_stableOnTower hs'
  have hW : (T.X' i).F.IsBlowupModel (normalizedBlowup (T.X' i).F.X s') := ⟨s', hq', rfl⟩
  obtain ⟨inv, eqv⟩ := isEquivariant_normalizedBlowup_blowupLogRegularLocus hGO hA hBb hZ hAC hCy hp hs hm1 hm2 hm3
  have hJ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X (idealMul ψn ψd) :=
    ((ModelAxioms.modelProperties k).qops ((ModelAxioms.modelProperties k).self (T.X' i).F).1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isOpenSubspace_self (ModelAxioms.varietyProperties k) (T.X' i).F.var)
      (DescentDomains.idealCondition_of_stableOnTower hψn) (DescentDomains.idealCondition_of_stableOnTower hψd)).1
  have hprin : ∀ R ∈ C, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R ∧ IsPrincipalAt (pullback (T.X' i).F.X ψn) R ∧
      IsPrincipalAt (pullback (T.X' i).F.X ψd) R := by
    intro R hR
    obtain ⟨RX, hRX, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel (ModelAxioms.modelProperties k) hW (hmo.1 hR.1)
    have hloc : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) ((ModelAxioms.modelProperties k).var hW).1 (hmo.1 hR.1)
    exact ⟨hsnc R hR.1, isPrincipalAt_pullback_of_idealMul (ModelAxioms.idealSheafProperties k) (T.X' i).F.var (DescentDomains.idealCondition_of_stableOnTower hψn).1 (DescentDomains.idealCondition_of_stableOnTower hψd).1
      hRX hloc hd hR.2⟩
  by_cases hne : (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s) m).Nonempty
  · obtain ⟨hWv, hWX⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hW hmo hne
    have hWo := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isOpenSubspace_self (ModelAxioms.varietyProperties k) hWv
    have hid := ((ModelAxioms.idealSheafProperties k).pull_idl (T.X' i).F.var hWo hWX hJ.1).1
    have hCo : IsOpenSubspace C (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s) m) := ((ModelAxioms.idealSheafProperties k).unit_open hWo hid).2.1
    have hCi := hPL (T.Kf i) i (T.X' i).F (normalizedBlowup (T.X' i).F.X s') _ (idealMul ψn ψd) hW hmo inv hJ
    refine ⟨isOpenSubspace_trans hCo hmo, hCi, ?_, hprin⟩
    exact (hBb K (T.Kf i) p O V κ red _ _ sb tb φ hZ hAC hCy (BaseBoundaryVariety.baseInvertibleBoundaryVariety hp) (some B.N) i (T.X' i) ⟨B.N_pos, B.snc⟩ (normalizedBlowup (T.X' i).F.X s')
      _ hW hmo inv eqv).1 C hCo hCi
  · have hC : C = ∅ := by
      ext R
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨R, h.1⟩
    rw [hC]
    exact ⟨isOpenSubspace_empty _, isCoveredByHomogeneousCharts_empty _, isEquivariant_empty, fun _ h => by simp at h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.exists_isStableOnCube_of_monomial_normalizedBlowup (hZ : FrobeniusLiftBase k p κ red sb tb φ) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hG1 : HasStableExtensionAtLevel V tb κ B T i) (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (hCy : UntiltFieldIsValued V)
    (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb (T.X' i).F) (hp : IsAdmissibleBase k p tb B) {e mm : IdealSheaf k (T.Kf i)} {D : PointSpace k (T.Kf i)}
    (he : IsStableOnCube V tb B T i e) (hDo : IsOpenSubspace D (normalizedBlowup (T.X' i).F.X e)) (hne : D.Nonempty)
    (hinv : (T.X' i).F.G.IsCoveredByHomogeneousCharts D) (heqv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) D)
    (hmm1 : IsCoherentIdeal D mm) (hmm2 : (T.X' i).F.G.IsHomogeneousIdeal D mm) (hmm3 : ∀ R ∈ D, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) mm R)
    (hsnc : ∀ R ∈ normalizedBlowup D mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R) :
    ∃ e', IsStableOnCube V tb B T i e' ∧ IsOpenSubspace (normalizedBlowup D mm) (normalizedBlowup (T.X' i).F.X e') ∧
      (T.X' i).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup D mm) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) (normalizedBlowup D mm) := by
  have hW : (T.X' i).F.IsBlowupModel (normalizedBlowup (T.X' i).F.X e) := ⟨e, DescentDomains.idealCondition_of_stableOnTower he, rfl⟩
  have hDv := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hW hDo hne).1
  have inv := ((ModelAxioms.normalizedBlowupProperties k).var hDv hmm1).2.2.2 (T.X' i).F.G hinv hmm2
  have eqv := (hBb K (T.Kf i) p O V κ red _ _ sb tb φ hZ hAC hCy (BaseBoundaryVariety.baseInvertibleBoundaryVariety hp) (some B.N) i (T.X' i) ⟨B.N_pos, B.snc⟩ _ D hW hDo hinv
    heqv).2 mm hmm1 hmm2 hmm3
  by_cases hne' : (normalizedBlowup D mm).Nonempty
  · have hq := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_of_isMonomialIdealAt (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) hDv hmm1 hmm2 hmm3
    obtain ⟨W', hW', hop⟩ := exists_isBlowupModel_isOpenSubspace_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hW hDo hne hinv hq
    obtain ⟨e', he', hop'⟩ := hG1 hAC hBoundedSeminormsArePullbacks hBE (normalizedBlowup D mm) W' hW' hop hne' inv
      (fun R hR => isLogRegular_of_isStrictNormalCrossingsPrincipal (hsnc R hR)) eqv
    exact ⟨e', he'.2, hop', inv, eqv⟩
  · have h0 : normalizedBlowup D mm = ∅ := Set.not_nonempty_iff_eq_empty.1 hne'
    refine ⟨e, he, ?_, inv, eqv⟩
    rw [h0]
    exact isOpenSubspace_empty _

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel
