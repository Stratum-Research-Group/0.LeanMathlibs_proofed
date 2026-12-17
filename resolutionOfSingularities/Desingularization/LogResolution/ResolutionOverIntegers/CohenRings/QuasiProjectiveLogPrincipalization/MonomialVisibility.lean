import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SeenMonomially
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSpherePointOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PrincipalBoundaryGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialBoundPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility Set
universe u

section
variable {k : Type u} [CommRing k] [HasBoundaryVarietyAxioms k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {nb : ℕ} {tb : Fin nb → k}

theorem exists_normSphere_isSeenMonomiallyAt_iff_idealNorm_le (hG : ExistsPointRealizingMonomialBound k tb) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hsc : BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) {I : IdealSheaf k K} (hsI : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s I w) :
    ∃ w' ∈ F.normSphere, ∀ J, F.IsAdmissibleIdeal F.X J → (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s J w ↔ idealNorm F.X J w' ≤ idealNorm F.X J w) ∧
      idealNorm F.X J w ≤ idealNorm F.X J w' := by
  obtain ⟨R, hR, hc, -⟩ := hsI
  obtain ⟨w', hw'L, hb⟩ := hG K j F hsc _ R w (⟨s, hs, rfl⟩ : F.IsBlowupModel (normalizedBlowup F.X s)) hR.1 hR.2
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.exists_pullback_eq_span_of_isPrincipalAt HasBoundaryVarietyAxioms.valuation_point F hπ hR.1 hc) hw hc
  exact ⟨w', hw'L, fun J hJ => isSeenMonomiallyAt_iff_idealNorm_le HasBoundaryVarietyAxioms.valuation_point HasBoundaryVarietyAxioms.model hs hR hc hb hJ⟩

theorem isSeenMonomiallyAt_left_of_idealMul (hG : ExistsPointRealizingMonomialBound k tb) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hsc : BoundaryContainsParameters F tb)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s a b : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b)
    {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (h : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s (idealMul a b) w) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s a w := by
  obtain ⟨w', hw', hball⟩ := exists_normSphere_isSeenMonomiallyAt_iff_idealNorm_le hG F hsc hπ hs hw h
  have hM : ModelProperties k := HasBoundaryVarietyAxioms.model
  have hab := (hM.qops (hM.self F).1 (isOpenSubspace_self F.var) ha hb).1
  have h1 := (hball _ hab).1.1 h
  rw [(idealNorm_mul_add_pow_and_le_one HasBoundaryVarietyAxioms.valuation_point F ha.1 hb.1 hw').1, (idealNorm_mul_add_pow_and_le_one HasBoundaryVarietyAxioms.valuation_point F ha.1 hb.1 hw).1] at h1
  refine (hball a ha).1.2 (le_of_mul_le_mul_right (le_trans ?_ h1) (idealNorm_pos_of_isAdmissibleIdeal hM F hb hw))
  exact mul_le_mul_of_nonneg_left (hball b hb).2 (idealNorm_pos_of_isAdmissibleIdeal hM F ha hw').le

theorem isSeenMonomiallyAt_of_logRatioLevelSet (hG : ExistsPointRealizingMonomialBound k tb) (F : EquivariantBoundaryVariety k K 0) (hsc : BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (s : StableModel F) (a b J J' : RationalIdeal F) (w : NormSphere F) (hsa : IsMonomiallyBoundedAt s a.J w) (hsb : IsMonomiallyBoundedAt s b.J w)
    (hlev : ∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') (hsJ : IsMonomiallyBoundedAt s J.J w) : IsMonomiallyBoundedAt s J'.J w := by
  have hM : ModelProperties k := HasBoundaryVarietyAxioms.model
  obtain ⟨w', hw'L, hb⟩ := exists_normSphere_isSeenMonomiallyAt_iff_idealNorm_le hG F hsc hπ s.2 w.2 hsa
  let u : NormSphere F := ⟨w', hw'L⟩
  have eqn : ∀ c : RationalIdeal F, IsMonomiallyBoundedAt s c.J w → idealNorm F.X c.J w' = idealNorm F.X c.J w.1 := fun c h =>
    le_antisymm ((hb c.J c.hJ).1.1 h) (hb c.J c.hJ).2
  have hlu : logNorm J u = logNorm J' u := by
    refine hlev u ?_
    unfold logNorm
    rw [show u.1 = w' from rfl, eqn a hsa, eqn b hsb]
  have hlw : logNorm J w = logNorm J' w := hlev w rfl
  have hJu : logNorm J u = logNorm J w := by
    unfold logNorm; rw [show u.1 = w' from rfl, eqn J hsJ]
  have h' : logNorm J' u = logNorm J' w := by rw [← hlu, hJu, hlw]
  have heq : idealNorm F.X J'.J w' = idealNorm F.X J'.J w.1 :=
    eq_of_log_div_eq (idealNorm_pos hM F J'.hJ u) (idealNorm_pos hM F J'.hJ w) J'.hD h'
  exact (hb J'.J J'.hJ).1.2 heq.le
end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem principalBoundaryGermConditions_of_exists_point (hG : ExistsPointRealizingMonomialBound k tb) (htr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SeenMonomiallyTransOfContainsParameters k tb) : PrincipalBoundaryGermConditions k p κ red sb tb φ := by
  intro hD K _ _ _ FF _ hπ
  have := hasBoundaryVariety_of_frobeniusLiftBase hD
  have hsc := FF.algebraMap_mem_boundaryIdeal
  generalize FF.toEquivariantBoundaryVariety = F at hπ hsc ⊢
  have hP : ValuativePointProperties k := HasBoundaryVarietyAxioms.valuation_point
  have hM : ModelProperties k := HasBoundaryVarietyAxioms.model
  have hL : SeminormSpaceCompactTubesClosed k := HasBoundaryVarietyAxioms.lCompact
  have hmul' : ∀ (s : StableModel F) (w : NormSphere F) (a b : IdealSheaf k K), F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b →
      (IsMonomiallyBoundedAt s (idealMul a b) w ↔ IsMonomiallyBoundedAt s a w ∧ IsMonomiallyBoundedAt s b w) := fun s w a b ha hb =>
    ⟨fun h => ⟨isSeenMonomiallyAt_left_of_idealMul hG F hsc hπ s.2 ha hb w.2 h,
      isSeenMonomiallyAt_left_of_idealMul hG F hsc hπ s.2 hb ha w.2 (by rw [idealMul_comm]; exact h)⟩,
     fun h => isMonomiallyBoundedAt_idealMul hP hM F s a b w ha hb h.1 h.2⟩
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms.compactSpace_normSphere hL F, normSphere_isHausdorff hL F, continuous_logNorm hM F, fun s w h => isMonomiallyBoundedAt_self_and_boundaryIdeal hP hM HasBoundaryVarietyAxioms.normalizedBlowupIsVariety F hπ s w h,
    fun s t J w hJ h1 h2 => htr K 0 F hsc hπ s.1 t.1 J s.2 t.2 hJ w.1 w.2 h1 h2, fun s a b w ha hb => hmul' s w a b ha hb,
    fun s a b w ha hb h1 h2 => isMonomiallyBoundedAt_idealAdd hP hM F s a b w ha hb h1 h2,
    fun s a n w ha hn => isMonomiallyBoundedAt_idealPow_iff_of_mul_iff hM F s w (hmul' s w) a n ha hn, isSeenMonomiallyAt_of_logRatioLevelSet hG F hsc hπ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
