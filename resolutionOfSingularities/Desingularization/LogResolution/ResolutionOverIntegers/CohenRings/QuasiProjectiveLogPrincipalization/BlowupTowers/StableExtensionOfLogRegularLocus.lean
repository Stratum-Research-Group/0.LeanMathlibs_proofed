import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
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

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {eb nb : ℕ} {sb : Fin eb → k} {tb : Fin nb → k} {φ : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.isLocalSubalgebra_of_mem_of_isNormalVariety [LogGeometryFoundations k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) hW hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.mem_tube_of_center_mem {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {w : LocalSeminorm k K} (hw : w ∈ F.normSphere)
    {A : PointSpace k K} {R : Subalgebra k K} (hR : R ∈ A) (hc : w.IsCentredAt R) : w ∈ F.tube A :=
  ⟨hw.1.1, hw.1.2.1, R, hR, hc⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.of_hasStableExtensionAtLevel_of_logRegularLocusOpen (hFN : FiniteNormalization k) (hG2 : HasStableStepAtEveryLevel k p κ red sb tb φ) (hG1 : HasStableExtensionAtEveryLevel k p κ red sb tb φ) (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k tb) (hLC : LogBlowupCompEqLogBlowup k tb)
    (hPL : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions.PrincipalLocusHomogeneous k) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tb) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) : DescentDomains.ExistsLeafDomains k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i n s₀ ψn ψd s Dn Dd a U₀ U hs₀ hψn hψd hs hU₀ hU h1 h2 h3
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.faithfulSMul_of_isScalarTower (K := K) (T.Kf i)
  have hZ := hBR
  have hsc := BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hOK.2.1 (T.X' i)
  have hG2i := hG2 hBR K O V B T hAx hGV hOK i
  have hG1i := hG1 hBR K O V B T hAx hGV hOK i
  obtain ⟨hAC, hBoundedSeminormsArePullbacks, hCy, -, hBEall⟩ := hGV
  have hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb (T.X' i).F := hBEall i (T.Kf i) (T.X' i)
  have hp := hOK
  have hJ : IsStableOnCube V tb B T i (idealMul ψn ψd) := hAx.stab_mul i _ _ hψn hψd
  obtain ⟨s'₀, m, hs'₀, hm1, hm2, hm3, hmo, hsnc, hcen, hpsq⟩ := hG2i hAC hBoundedSeminormsArePullbacks hBE s₀ _ (isStableAdmissibleIdeal_stableAtLevel hs₀) (isStableAdmissibleIdeal_stableAtLevel hJ)
  have hG2l := fun l => hG2i hAC hBoundedSeminormsArePullbacks hBE (s l) _ (isStableAdmissibleIdeal_stableAtLevel (hs l)) (isStableAdmissibleIdeal_stableAtLevel hJ)
  choose s' ml hs' hml1 hml2 hml3 hmlo hmlsnc hmlcen hmlpsq using hG2l
  obtain ⟨inv0, eqv0⟩ := isEquivariant_normalizedBlowup_blowupLogRegularLocus hGO hA hBb hZ hAC hCy hp hs₀ hm1 hm2 hm3
  have hC := fun l => principalLocus_isOpenSubspace_and_isPrincipalAt hGO hA hBb hPL hZ hAC hCy hp (hs l) (hs' l).2 hψn hψd (hml1 l) (hml2 l) (hml3 l)
    (hmlo l) (hmlsnc l)
  have cen0 : ∀ w ∈ U₀, ∃ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m, w.IsCentredAt R ∧
      IsPrincipalAt (pullback (T.X' i).F.X (idealMul ψn ψd)) R := by
    intro w hw
    have hwL := hU₀ hw
    have := (hAx.ps_mul i ⟨s₀, hs₀⟩ ψn ψd hψn hψd ⟨w, hwL⟩).2 (h1 w hw)
    exact hcen w hwL (isDominatedByMonomials_of_isSeenMonomiallyAt this)
  have cenl : ∀ l, ∀ w ∈ U l, ∃ R ∈ principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd), w.IsCentredAt R := by
    intro l w hw
    have hwL := hU l hw
    have := (hAx.ps_mul i ⟨s l, hs l⟩ ψn ψd hψn hψd ⟨w, hwL⟩).2 (h2 l w hw)
    obtain ⟨R, hR, hc, hpr⟩ := hmlcen l w hwL (isDominatedByMonomials_of_isSeenMonomiallyAt this)
    exact ⟨R, ⟨hR, hpr⟩, hc⟩
  by_cases hW0 : (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m).Nonempty
  swap
  · refine ⟨m, s'₀, s', fun l => principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd), fun _ => ∅, hm1, hm2, hm3, hs'₀.2,
      hmo, hsnc, inv0, eqv0, ?_, fun l => ?_⟩
    · intro w hw
      obtain ⟨R, hR, -⟩ := cen0 w hw
      exact absurd ⟨R, hR⟩ hW0
    · refine ⟨(hs' l).2, (hC l).1, (hC l).2.2.2, (hC l).2.1, (hC l).2.2.1, cenl l, isOpenSubspace_empty _, isOpenSubspace_empty _,
        isCoveredByHomogeneousCharts_empty _, fun w hw hlg => ?_⟩
      obtain ⟨R, hR, -⟩ := cen0 w (h3 l w hw hlg).1
      exact absurd ⟨R, hR⟩ hW0
  classical
  obtain ⟨Ib, hIb0, hIbs⟩ : ∃ Ib : Fin (n + 1) → IdealSheaf k (T.Kf i), Ib 0 = s'₀ ∧ ∀ l : Fin n,
      Ib l.succ = if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty then s' l else s'₀ :=
    ⟨Fin.cases s'₀ (fun l => if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty then s' l else s'₀),
      rfl, fun _ => rfl⟩
  obtain ⟨Vb, hVb0, hVbs⟩ : ∃ Vb : Fin (n + 1) → PointSpace k (T.Kf i), Vb 0 = normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m ∧
      ∀ l : Fin n, Vb l.succ = if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty then
        principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd) else normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m :=
    ⟨Fin.cases (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m) (fun l => if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty
      then principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd) else normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m), rfl, fun _ => rfl⟩
  have hDom : ∀ j, IsStableOnCube V tb B T i (Ib j) ∧ IsOpenSubspace (Vb j) (normalizedBlowup (T.X' i).F.X (Ib j)) ∧ (Vb j).Nonempty ∧
      (T.X' i).F.G.IsCoveredByHomogeneousCharts (Vb j) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) (Vb j) ∧
      ∀ R ∈ Vb j, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [hIb0, hVb0]; exact ⟨hs'₀.2, hmo, hW0, inv0, eqv0, hsnc⟩
    · rw [hIbs l, hVbs l]
      split_ifs with hl
      · exact ⟨(hs' l).2, (hC l).1, hl, (hC l).2.1, (hC l).2.2.1, fun R hR => ((hC l).2.2.2 R hR).1⟩
      · exact ⟨hs'₀.2, hmo, hW0, inv0, eqv0, hsnc⟩
  obtain ⟨Vst, hst1, hst2, hst3⟩ := hEQ (T.Kf i) i (T.X' i).F hsc n Ib Vb (fun j => ⟨DescentDomains.idealCondition_of_stableOnTower (hDom j).1,
    (hDom j).2.1, (hDom j).2.2.1, (hDom j).2.2.2.1, (hDom j).2.2.2.2.2⟩)
  choose mm hmm1 hmm2 hmm3 hVst hVsnc using hst1
  have hStep := fun j => exists_isStableOnCube_of_monomial_normalizedBlowup hZ hBb hG1i hAC hBoundedSeminormsArePullbacks hCy hBE hp (hDom j).1 (hDom j).2.1 (hDom j).2.2.1
    (hDom j).2.2.2.1 (hDom j).2.2.2.2.1 (hmm1 j) (hmm2 j) (hmm3 j) (by rw [← hVst j]; exact hVsnc j)
  choose eS heS using hStep
  have hWj : ∀ j, (T.X' i).F.IsBlowupModel (normalizedBlowup (T.X' i).F.X (Ib j)) := fun j => ⟨Ib j, DescentDomains.idealCondition_of_stableOnTower (hDom j).1, rfl⟩
  have hDv : ∀ j, IsNormalVariety (Vb j) := fun j =>
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) (hWj j) (hDom j).2.1 (hDom j).2.2.1).1
  have lift : ∀ j, ∀ w ∈ (T.X' i).F.normSphere, ∀ R ∈ Vb j, w.IsCentredAt R → IsPrincipalAt (pullback (T.X' i).F.X (idealMul ψn ψd)) R →
      ∃ R' ∈ Vst j, w.IsCentredAt R' ∧ IsPrincipalAt (pullback (T.X' i).F.X ψn) R' ∧ IsPrincipalAt (pullback (T.X' i).F.X ψd) R' := by
    intro j w hw R hR hc hpr
    have hq := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_of_isMonomialIdealAt (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) (hDv j) (hmm1 j) (hmm2 j) (hmm3 j)
    obtain ⟨R', hR', hc', hd⟩ := exists_isCentredAt_normalizedBlowup_dominates (ModelAxioms.varietyProperties k) (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) (ModelAxioms.pointProperties k) (hWj j) (hDom j).2.1
      (hDom j).2.2.2.1 hq hw.1 hR hc
    obtain ⟨RX, hRX, hdX⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel (ModelAxioms.modelProperties k) (hWj j) ((hDom j).2.1.1 hR)
    have hpr' := isPrincipalAt_pullback_of_dominates (ModelAxioms.idealSheafProperties k) (T.X' i).F.var hRX ((ModelAxioms.pointProperties k).cen_loc hc) hdX ((ModelAxioms.pointProperties k).cen_loc hc') hd hpr
    exact ⟨R', by rw [hVst j]; exact hR', hc', isPrincipalAt_pullback_of_idealMul (ModelAxioms.idealSheafProperties k) (T.X' i).F.var (DescentDomains.idealCondition_of_stableOnTower hψn).1
      (DescentDomains.idealCondition_of_stableOnTower hψd).1 hRX ((ModelAxioms.pointProperties k).cen_loc hc') (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd hdX) hpr'⟩
  have prinAll : ∀ j, (∀ R ∈ Vb j, IsPrincipalAt (pullback (T.X' i).F.X (idealMul ψn ψd)) R) → ∀ R' ∈ Vst j,
      IsPrincipalAt (pullback (T.X' i).F.X ψn) R' ∧ IsPrincipalAt (pullback (T.X' i).F.X ψd) R' := by
    intro j hall R' hR'
    rw [hVst j] at hR'
    obtain ⟨R₁, hR₁, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR'
    obtain ⟨RX, hRX, hdX⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel (ModelAxioms.modelProperties k) (hWj j) ((hDom j).2.1.1 hR₁)
    have hl' := isLocalSubalgebra_of_mem_of_isNormalVariety ((ModelAxioms.normalizedBlowupProperties k).var (hDv j) (hmm1 j)).1 hR'
    have hpr' := isPrincipalAt_pullback_of_dominates (ModelAxioms.idealSheafProperties k) (T.X' i).F.var hRX (isLocalSubalgebra_of_mem_of_isNormalVariety (hDv j) hR₁) hdX hl' hd (hall R₁ hR₁)
    exact isPrincipalAt_pullback_of_idealMul (ModelAxioms.idealSheafProperties k) (T.X' i).F.var (DescentDomains.idealCondition_of_stableOnTower hψn).1 (DescentDomains.idealCondition_of_stableOnTower hψd).1 hRX hl'
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd hdX) hpr'
  have hmm1' : IsCoherentIdeal (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m) (mm 0) := by rw [← hVb0]; exact hmm1 0
  have hmm2' : (T.X' i).F.G.IsHomogeneousIdeal (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m) (mm 0) := by rw [← hVb0]; exact hmm2 0
  have hmm3' : ∀ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) (mm 0) R := by
    rw [← hVb0]; exact hmm3 0
  obtain ⟨m₀, hm₀1, hm₀2, hm₀3, hm₀eq⟩ := hLC (T.Kf i) i (T.X' i).F hsc (TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) _) s₀ m (mm 0) (DescentDomains.idealCondition_of_stableOnTower hs₀) hm1 hm2
    hm3 hsnc hmm1' hmm2' hmm3'
  have hV0 : normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀ = Vst 0 := by rw [hm₀eq, hVst 0, hVb0]
  refine ⟨m₀, eS 0, fun l => if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty then eS l.succ else s₀,
    fun l => if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty then Vst l.succ else ∅,
    fun l => if (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty then Vst 0 ∩ Vst l.succ else ∅, ?_⟩
  unfold DescentDomains.IsLeafDomainData
  rw [hV0]
  have heS0 := heS 0
  rw [← hVst 0] at heS0
  refine ⟨hm₀1, hm₀2, hm₀3, heS0.1, heS0.2.1, hVsnc 0, heS0.2.2.1, heS0.2.2.2, ?_, fun l => ?_⟩
  · intro w hw
    obtain ⟨R, hR, hc, hpr⟩ := cen0 w hw
    exact lift 0 w (hU₀ hw) R (by rw [hVb0]; exact hR) hc hpr
  · by_cases hl : (principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd)).Nonempty
    · simp only [if_pos hl]
      have heSl := heS l.succ
      rw [← hVst l.succ] at heSl
      have hVbl : Vb l.succ = principalLocus (T.X' i).F (s l) (ml l) (idealMul ψn ψd) := by rw [hVbs l, if_pos hl]
      have hIbl : Ib l.succ = s' l := by rw [hIbs l, if_pos hl]
      refine ⟨heSl.1, heSl.2.1, fun R hR => ⟨hVsnc _ R hR, prinAll l.succ (by rw [hVbl]; exact fun R hR => hR.2) R hR⟩,
        heSl.2.2.1, heSl.2.2.2, fun w hw => ?_, (hst2 l.succ).1, (hst2 l.succ).2.1, (hst2 l.succ).2.2,
        fun w hw hlg => ?_⟩
      · obtain ⟨R, hR, hc⟩ := cenl l w hw
        obtain ⟨R', hR', hc', -⟩ := lift l.succ w (hU l hw) R (by rw [hVbl]; exact hR) hc hR.2
        exact ⟨R', hR', hc'⟩
      · obtain ⟨hw0, hpa, hpb⟩ := h3 l w hw hlg
        have hwL := hU l hw
        obtain ⟨R₀, hR₀, hc₀, -⟩ := cen0 w hw0
        obtain ⟨Rl, hRl, hcl⟩ := cenl l w hw
        have q0 : IsDominatedByMonomials (T.X' i).F s₀ s'₀ w ∧ IsDominatedByMonomials (T.X' i).F s'₀ s₀ w := by
          obtain ⟨Rg, hRg, hcg, -⟩ := hpb
          exact hpsq w hwL ⟨Rg, hRg, hcg⟩
        have ql : IsDominatedByMonomials (T.X' i).F (s l) (s' l) w ∧ IsDominatedByMonomials (T.X' i).F (s' l) (s l) w := by
          obtain ⟨Rg, hRg, hcg, -⟩ := hpa
          exact hmlpsq l w hwL ⟨Rg, hRg, hcg⟩
        have P1 : IsSeenMonomiallyAt (T.X' i).F s'₀ (s l) w :=
          hAx.ps_trans i ⟨s₀, hs₀⟩ ⟨s'₀, hs'₀.2⟩ (s l) (hs l) ⟨w, hwL⟩ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.isSeenMonomiallyAt_of_isDominatedByMonomials q0.2) hpb
        have P2 : IsSeenMonomiallyAt (T.X' i).F s'₀ (s' l) w :=
          hAx.ps_trans i ⟨s l, hs l⟩ ⟨s'₀, hs'₀.2⟩ (s' l) (hs' l).2 ⟨w, hwL⟩ P1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.isSeenMonomiallyAt_of_isDominatedByMonomials ql.1)
        have P3 : IsSeenMonomiallyAt (T.X' i).F (s' l) s₀ w :=
          hAx.ps_trans i ⟨s l, hs l⟩ ⟨s' l, (hs' l).2⟩ s₀ hs₀ ⟨w, hwL⟩ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.isSeenMonomiallyAt_of_isDominatedByMonomials ql.2) hpa
        have P4 : IsSeenMonomiallyAt (T.X' i).F (s' l) s'₀ w :=
          hAx.ps_trans i ⟨s₀, hs₀⟩ ⟨s' l, (hs' l).2⟩ s'₀ hs'₀.2 ⟨w, hwL⟩ P3 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.isSeenMonomiallyAt_of_isDominatedByMonomials q0.1)
        exact hst3 l.succ w hwL (mem_tube_of_center_mem hwL (by rw [hVb0]; exact hR₀) hc₀)
          (mem_tube_of_center_mem hwL (by rw [hVbl]; exact hRl) hcl) (by rw [hIb0, hIbl]; exact isDominatedByMonomials_of_isSeenMonomiallyAt P2)
          (by rw [hIb0, hIbl]; exact isDominatedByMonomials_of_isSeenMonomiallyAt P4)
    · simp only [if_neg hl]
      refine ⟨hs₀, isOpenSubspace_empty _, fun _ h => by simp at h, isCoveredByHomogeneousCharts_empty _, isEquivariant_empty, fun w hw => ?_,
        isOpenSubspace_empty _, isOpenSubspace_empty _, isCoveredByHomogeneousCharts_empty _, fun w hw _ => ?_⟩
      · obtain ⟨R, hR, -⟩ := cenl l w hw
        exact absurd ⟨R, hR⟩ hl
      · obtain ⟨R, hR, -⟩ := cenl l w hw
        exact absurd ⟨R, hR⟩ hl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel
