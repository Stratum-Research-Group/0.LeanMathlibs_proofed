import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.WallConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem sliceCubeGeometry_of_existsSideLeafOverWall [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ}
    {s : Fin e → k} {φ : k →+* k} (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (hD2I : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent k) (hCubeWeightIdealBlowupDescends : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k)
    (hEQ : MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k t) (hL : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hLogBlowupOpen : StrictNormalCrossingsSlice.LogBlowupOpenInModel k) (hk : FrobeniusLiftBase k p κ red s t φ) (h : BaseGermAxioms V t B T) (hGV : IsGoodPerfectValuation k p κ t V B)
    (hOK : IsAdmissibleBase k p t B) (hVP : TorusDescentHypothesesOnUnitLocus red s t φ V B T) (hC0 : ExistsEquivariantCubeLeafOverWall V t B T) (hExistsSideLeafOverWall : ExistsSideLeafOverWall V t B T)
    (hSD : SideLeafMonomiallyBoundedOfIsSideLeafResolution V t B T) : SliceCubeGeometry V t B T := by
  classical
  intro i a b J Ξ s₁ s₂
  have := DescentUnitLocus.faithfulSMul_field T (i+1)
  rcases hC0 i a b J Ξ with hvac | ⟨I0, V0, hleaf0, heq0, hcl0⟩
  · exact ⟨∅, fun _ => ∅, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.goodCube_empty h i, fun w u hon pa pb pJ => (hvac w u hon pa pb pJ).elim,
      fun s _ w u hon pa pb pJ => (hvac w u hon pa pb pJ).elim, fun s _ I _ _ w u R _ hR => hR.1.1.elim⟩
  obtain ⟨I1, V1, hL1, hs1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.exists_sideLeaf_wallCondition_or_not_isSeenMonomiallyAt hExistsSideLeafOverWall a b s₁ I0 V0 hleaf0
  obtain ⟨I2, V2, hL2, hs2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.exists_sideLeaf_wallCondition_or_not_isSeenMonomiallyAt hExistsSideLeafOverWall a b s₂ I0 V0 hleaf0
  obtain ⟨Vst, hst1, hst2, hst3⟩ := hEQ (T.Kf (i+1)) (i+1) (T.X' (i+1)).F (PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hb hOK.2.1 (T.X' (i+1))) 2 ![I0.1, I1.1, I2.1] ![V0, V1, V2]
    (by intro l; fin_cases l; exacts [hleaf0, hL1, hL2])
  obtain ⟨mm0, hm0a, hm0b, hm0c, hV0e, hsnc0⟩ := hst1 0
  obtain ⟨mm1, hm1a, hm1b, hm1c, hV1e, -⟩ := hst1 1
  obtain ⟨mm2, hm2a, hm2b, hm2c, hV2e, -⟩ := hst1 2
  change Vst 0 = normalizedBlowup V0 mm0 at hV0e
  change Vst 1 = normalizedBlowup V1 mm1 at hV1e
  change Vst 2 = normalizedBlowup V2 mm2 at hV2e
  have hmono1 : InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F V1 mm1 := ⟨hm1a, hm1b, hm1c⟩
  have hmono2 : InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F V2 mm2 := ⟨hm2a, hm2b, hm2c⟩
  have hinv0 : (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup V0 mm0) := by
    have h' := (hst2 0).2.2; rw [Set.inter_self, hV0e] at h'; exact h'
  rw [hV0e] at hsnc0
  have hW0 : IsRegularEquivariantCubeOpen V t T i (normalizedBlowup V0 mm0) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.goodCube_normalizedBlowup_of_leaf hk hLogBlowupOpen hL hGV hOK hleaf0 heq0 ⟨hm0a, hm0b, hm0c⟩ hinv0 hsnc0
  have hlast1 : ∀ w ∈ (T.X' (i+1)).F.normSphere, w ∈ (T.X' (i+1)).F.tube V0 → w ∈ (T.X' (i+1)).F.tube V1 →
      IsDominatedByMonomials (T.X' (i+1)).F I0.1 I1.1 w → IsDominatedByMonomials (T.X' (i+1)).F I1.1 I0.1 w → ∃ R ∈ normalizedBlowup V0 mm0 ∩ normalizedBlowup V1 mm1, w.IsCentredAt R := by
    intro w hw t1 t2 q1 q2
    have h' := hst3 1 w hw t1 t2 q1 q2; rwa [hV0e, hV1e] at h'
  have hlast2 : ∀ w ∈ (T.X' (i+1)).F.normSphere, w ∈ (T.X' (i+1)).F.tube V0 → w ∈ (T.X' (i+1)).F.tube V2 →
      IsDominatedByMonomials (T.X' (i+1)).F I0.1 I2.1 w → IsDominatedByMonomials (T.X' (i+1)).F I2.1 I0.1 w → ∃ R ∈ normalizedBlowup V0 mm0 ∩ normalizedBlowup V2 mm2, w.IsCentredAt R := by
    intro w hw t1 t2 q1 q2
    have h' := hst3 2 w hw t1 t2 q1 q2; rwa [hV0e, hV2e] at h'
  refine ⟨normalizedBlowup V0 mm0, fun s => if s = s₁ then (if Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.SideLeafWallCondition a b s₁ I1 V1 then normalizedBlowup V0 mm0 ∩ normalizedBlowup V1 mm1 else ∅)
    else if s = s₂ then (if Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.SideLeafWallCondition a b s₂ I2 V2 then normalizedBlowup V0 mm0 ∩ normalizedBlowup V2 mm2 else ∅) else ∅, hW0, ?_, ?_, ?_⟩
  · intro w u hon pa pb pJ
    obtain ⟨⟨R0, hR0m, hc0, -⟩, -, h2⟩ := hcl0 w u hon pa pb pJ
    have q := psj_of_isSeenMonomiallyAt (h.ps_idl (i+1) I0 u (h.ps_sub (i+1) I0 Ξ.1 Ξ.2 u h2))
    obtain ⟨R, ⟨hRa, -⟩, hc⟩ := hst3 0 u.1 u.2 ⟨u.2.1.1, u.2.1.2.1, R0, hR0m, hc0⟩
      ⟨u.2.1.1, u.2.1.2.1, R0, hR0m, hc0⟩ q q
    rw [hV0e] at hRa
    exact ⟨R, hRa, hc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.levelData_and_isPrincipalAt_of_mem_normalizedBlowup hv hp hNV h a b J hleaf0 w u (hcl0 w u hon pa pb pJ).1 mm0 R hRa hc⟩
  · intro s hs w u hon pa pb pJ hpa hpb h5 h6
    dsimp only
    by_cases e1 : s = s₁
    · subst e1
      rw [if_pos rfl]
      by_cases ok : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.SideLeafWallCondition a b s I1 V1
      · rw [if_pos ok]
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.exists_center_hasLevelDataAt_of_liesOnWall hv hp hNV h a b J Ξ I0 I1 s hleaf0 hcl0 rfl ok hlast1 w u hon pa pb pJ hpa hpb h5 h6
      · exact ((hs1.resolve_right ok) w hpa hpb).elim
    · have e2 : s = s₂ := hs.resolve_left e1
      subst e2
      rw [if_neg e1, if_pos rfl]
      by_cases ok : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.SideLeafWallCondition a b s I2 V2
      · rw [if_pos ok]
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.exists_center_hasLevelDataAt_of_liesOnWall hv hp hNV h a b J Ξ I0 I2 s hleaf0 hcl0 rfl ok hlast2 w u hon pa pb pJ hpa hpb h5 h6
      · exact ((hs2.resolve_right ok) w hpa hpb).elim
  · intro s hs I hI hIo w u R hres hR hc hpa hpb
    dsimp only at hR
    by_cases e1 : s = s₁
    · subst e1
      rw [if_pos rfl] at hR
      by_cases ok : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.SideLeafWallCondition a b s I1 V1
      · rw [if_pos ok] at hR
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.exists_center_mem_descent_and_isSeenMonomiallyAt hb hv hp hm hNV hD2I hCubeWeightIdealBlowupDescends hVP hSD hGV.2.1 a b s hW0 ok.1 hmono1 I hI hIo w u R hres hR.1 hR.2.2 hc
          hpa hpb
      · rw [if_neg ok] at hR; exact hR.2.elim
    · have e2 : s = s₂ := hs.resolve_left e1
      subst e2
      rw [if_neg e1, if_pos rfl] at hR
      by_cases ok : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.SideLeafWallCondition a b s I2 V2
      · rw [if_pos ok] at hR
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition.exists_center_mem_descent_and_isSeenMonomiallyAt hb hv hp hm hNV hD2I hCubeWeightIdealBlowupDescends hVP hSD hGV.2.1 a b s hW0 ok.1 hmono2 I hI hIo w u R hres hR.1 hR.2.2 hc
          hpa hpb
      · rw [if_neg ok] at hR; exact hR.2.elim
end

theorem sliceCubeGeometry_of_existsSideLeafOverWallForAllBases (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k)
    (hD2I : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent k) (hCubeWeightIdealBlowupDescends : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k) (hEQ : MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k t) (hL : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k)
    (hLogBlowupOpen : StrictNormalCrossingsSlice.LogBlowupOpenInModel k) (hU : StrictNormalCrossingsSlice.UnitLocusIsHomogeneousOpen k) (hC0 : ExistsEquivariantCubeLeafOverWallForAllBases k p κ red s t φ)
    (hExistsSideLeafOverWall : ExistsSideLeafOverWallForAllBases k p κ red s t φ) (hSD : SideLeafMonomiallyBoundedForAllBases k p κ red s t φ) :
    FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
      (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → SliceCubeGeometry V t B T := by
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hOK
  exact sliceCubeGeometry_of_existsSideLeafOverWall hb hv hp hm hNV hD2I hCubeWeightIdealBlowupDescends hEQ hL hLogBlowupOpen hBR hG hGV hOK
    (torusDescentHypothesesOnUnitLocusForAllBases_of_chartAxioms k p κ red s t φ hb hv hU hL hBR K O V B T hG hGV hOK) (hC0 hBR K O V B T hG hGV hOK)
    (hExistsSideLeafOverWall hBR K O V B T hG hGV hOK) (hSD hBR K O V B T hG hGV hOK)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
