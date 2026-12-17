import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.ToroidalCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.CubeLogBlowupOfTorsorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SliceCubeGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.PrincipalPullbackGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
universe u

theorem cubeLogBlowupDescends_of_exists_torsorMonomialBlowup (k : Type u) [CommRing k] [IsLocalRing k] (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupDescendsToLogBlowup k)
    (hRadiusTorsorFrame : ForallFrobeniusLiftBase k (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t)) (hLC : ForallFrobeniusLiftBase k (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsNormalizedBlowupCompEq k t))
    (hTorsorMonomialBlowupOfCube : ForallFrobeniusLiftBase k (fun _ t => ExistsTorsorMonomialBlowupOfCube k t)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLogBlowupDescends k :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.cubeLogBlowupDescends_of_torsorBlowupDescends k hD3 hRadiusTorsorFrame hLC hTorsorMonomialBlowupOfCube

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem sideLeafMonomiallyBounded_of_cubeLogBlowupDescends [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {ee : ℕ}
    {sb : Fin ee → k} {ph : k →+* k} (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hCD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLogBlowupDescends k) (hMonomialBoundOnBlowupOfPrincipal : MonomialHullDescent.MonomialBoundOnBlowupOfPrincipal k t) (hBB : MonomialHullDescent.MonomialBoundDescendsFromBlowup k t)
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hBO : IsAdmissibleBase k p t B) : SideLeafMonomiallyBoundedOfIsSideLeafResolution V t B T := by
  have hnu : ¬ IsUnit (p : k) := by have h := B.F.p_nonunit; rwa [hBO.1] at h
  intro i a b s Vs hshape mm hmm w u R' hres hR' hc _ _
  have := DescentUnitLocus.faithfulSMul_field T i
  have := DescentUnitLocus.faithfulSMul_field T (i+1)
  obtain ⟨sU, Ut, mm0, hleafU, hprinU, hgens, hpsv, -, hmono0, hVs, hlev⟩ := hshape
  subst hVs
  have hsc := PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hb hBO.2.1 (T.X' i)
  obtain ⟨m', hm', hsub⟩ := hCD p κ red ee m sb t ph hW0 hnu (T.Kf i) (T.Kf (i+1)) i
    ⟨(T.X' i).F, by rw [(T.X' i).pEq, hBO.1], hsc, PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hb (fun R hR => (B.snc R hR).2) (T.X' i)⟩ (T.μ i) (T.X' (i+1)).F sU.1 Ut (rationalPowerRatio a b) mm0 mm
    (T.isCubeOf i) hleafU hgens hmono0 hlev hmm
  have hR₀ : comapBase (K := T.Kf i) R' ∈ normalizedBlowup Ut m' := hsub ⟨R', hR', rfl⟩
  have hc₀ : w.1.IsCentredAt (comapBase (K := T.Kf i) R') := by
    rw [← hres]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R' hc
  have hR₀' := hR₀
  obtain ⟨RU, hRU, -, -, -, -, -, -, hdU⟩ := hR₀'
  have hcU := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_of_dominates w.1 _ RU hc₀ hdU
  refine ⟨?_, fun I hI hprin => ?_⟩
  · obtain ⟨R1, hR1, -, -, -, -, -, -, hd1⟩ := hleafU.2.1.1 hRU
    obtain ⟨g, hg, hgen⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes.exists_mem_boundaryMonoid_pullback_eq_spanIn_singleton hv (T.X' i).F.var s.2.1 s.2.2.2.1 hR1 hd1 hdU (hp.cen_loc hc₀) (hp.cen_loc hcU)
      (hprinU RU hRU)
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isMonomiallyBoundedAt_of_pullback_eq_spanIn_singleton (T.X' i).F s.1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.idealSheaf_subset_of_isCoherentIdeal _ s.1 (T.X' i).F.var s.2.1) w.1 _ hc₀ g hg hgen
  · have h1 := hMonomialBoundOnBlowupOfPrincipal (T.Kf i) i (T.X' i).F hsc sU.1 Ut m' I w.1 _ hleafU hm' hI w.2 hR₀ hc₀ hprin
    have ht : w.1 ∈ (T.X' i).F.tube Ut := ⟨w.2.1.1, w.2.1.2.1, RU, hRU, hcU⟩
    have h2 := hBB (T.Kf i) i (T.X' i).F hsc sU.1 Ut m' I w.1 hleafU hm' hI w.2 ht h1
    exact hpsv w ht I hI h2
end

theorem sideLeafMonomiallyBoundedForAllBases_of_cubeLogBlowupDescends (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k)
    (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hCD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLogBlowupDescends k) (hMonomialBoundOnBlowupOfPrincipal : MonomialHullDescent.MonomialBoundOnBlowupOfPrincipal k t)
    (hBB : MonomialHullDescent.MonomialBoundDescendsFromBlowup k t) :
    SideLeafMonomiallyBoundedForAllBases k p κ red s t φ := by
  intro hW0 K _ _ _ O _ _ _ V B T _ _ hBO
  exact sideLeafMonomiallyBounded_of_cubeLogBlowupDescends hb hv hp hCD hMonomialBoundOnBlowupOfPrincipal hBB hW0 hBO

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
