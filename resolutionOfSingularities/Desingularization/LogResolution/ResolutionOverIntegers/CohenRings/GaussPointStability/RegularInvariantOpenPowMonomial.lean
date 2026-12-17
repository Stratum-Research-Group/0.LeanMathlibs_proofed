import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.RegularInvariantOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GeometricInputs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

theorem exists_sub_regularInvariantOpen_powMonomial [FaithfulSMul k K] [IsLocalRing k] {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K}
    {T : CubeTower B.F} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) (hG : BaseGermAxioms V t B T) (hLeaf : ExistsEquivariantLeaf V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i)
    (w0 : CubeNormSphere T i) (hw0a : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w0.1) (hw0b : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w0.1) :
    ∃ (sU : CubeStableModel V t B T i) (L Ut : PointSpace k (T.Kf i)),
      InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' i).F sU.1 L ∧ Ut ⊆ L ∧ InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' i).F sU.1 Ut ∧
      (∀ R ∈ Ut, IsPrincipalAt (pullback (T.X' i).F.X s.1) R) ∧
      (∀ R ∈ Ut, (∃ m₁ ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R,
          pullback (T.X' i).F.X (idealPow a.J b.D) R = spanIn R {m₁}) ∧
        ∃ m₂ ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R, pullback (T.X' i).F.X (idealPow b.J a.D) R = spanIn R {m₂}) ∧
      (∀ w : CubeNormSphere T i, w.1 ∈ (T.X' i).F.tube Ut → ∀ J', (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J' →
        InvariantMonomialIdeal.IsMonomiallyBoundedOn (T.X' i).F Ut J' w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J' w.1) ∧
      (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 → ∃ R ∈ Ut, w.1.IsCentredAt R) ∧
      (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 sU.1 w.1) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have hab : IsStableOnCube V t B T i (idealMul a.J b.J) := hG.stab_mul i _ _ a.hJ b.hJ
  have hJQ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X (idealMul a.J b.J) := ⟨hab.1, hab.2.1, hab.2.2.1⟩
  rcases hLeaf i s (idealMul a.J b.J) hJQ with h0 | ⟨sU, L, hL, -, hc, hp, hsp, hPS, hPV⟩
  · exact absurd (h0 w0 (hG.ps_sub i s _ a.hJ w0 hw0a)) id
  have hWs : (T.X' i).F.IsBlowupModel (normalizedBlowup (T.X' i).F.X sU.1) := ⟨sU.1, hL.1, rfl⟩
  have hWv : IsNormalVariety (normalizedBlowup (T.X' i).F.X sU.1) := (H.model.var hWs).1
  have hLo : IsOpenSubspace L (normalizedBlowup (T.X' i).F.X sU.1) := hL.2.1
  have hLL : IsOpenSubspace L L := ⟨subset_rfl, hLo.2⟩
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver L (T.X' i).F.X := fun R hR => exists_dominates_mem_space_of_isBlowupModel H.model hWs (hLo.1 hR)
  have hpa := H.idls.pull_idl (J := a.J) (T.X' i).F.var hLL hOv a.hJ.1
  have hpb := H.idls.pull_idl (J := b.J) (T.X' i).F.var hLL hOv b.hJ.1
  have hL1o : IsOpenSubspace {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} L := (H.idls.unit_open hLL hpa.1).2.1
  have hL1inv : (T.X' i).F.G.IsCoveredByHomogeneousCharts {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} :=
    isCoveredByHomogeneousCharts_setOf_isPrincipalAt H.base H.idls hL.2.2.2.1 hpa.1 (hpa.2.2 _ (T.X' i).F.inv hL.2.2.2.1 a.hJ.2.1)
  have hL1L1 : IsOpenSubspace {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R}
      {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} := ⟨subset_rfl, hL1o.2⟩
  have hpb1 : IsCoherentIdeal {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} (pullback (T.X' i).F.X b.J) :=
    fun A hA h => hpb.1 A hA (h.trans (fun R hR => hR.1))
  have hpbi1 : (T.X' i).F.G.IsHomogeneousIdeal {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} (pullback (T.X' i).F.X b.J) :=
    fun A hA hAi h => (hpb.2.2 _ (T.X' i).F.inv hL.2.2.2.1 b.hJ.2.1) A hA hAi (h.trans fun R hR => hR.1)
  have hUo1 := (H.idls.unit_open hL1L1 hpb1).2.1
  have hUinv := isCoveredByHomogeneousCharts_setOf_isPrincipalAt H.base H.idls hL1inv hpb1 hpbi1
  have hUL : {R | R ∈ {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} ∧
      IsPrincipalAt (pullback (T.X' i).F.X b.J) R} ⊆ L := fun R hR => hR.1.1
  have hUo := isOpenSubspace_trans hUo1 hL1o
  have hcen : ∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      ∃ R ∈ {R | R ∈ {R | R ∈ L ∧ IsPrincipalAt (pullback (T.X' i).F.X a.J) R} ∧
        IsPrincipalAt (pullback (T.X' i).F.X b.J) R}, w.1.IsCentredAt R := by
    intro w ha hb
    have h1 := hG.ps_sub i s _ a.hJ w ha
    have hm : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (idealMul a.J b.J) w.1 := (hG.ps_mul i s _ _ a.hJ b.hJ w).2 ⟨ha, hb⟩
    obtain ⟨R, hRL, c⟩ := hc w h1
    have hpr := hp w h1 hm R hRL c
    obtain ⟨Rx, hRx, hd⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hWs (hLo.1 hRL)
    obtain ⟨hpa', hpb'⟩ := principal_pullback_of_principal_pullback_mul H.idls H.valuation_point c hRx hd a.hJ.1 b.hJ.1 hpr
    exact ⟨R, ⟨⟨hRL, hpa'⟩, hpb'⟩, c⟩
  have hsUQ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X sU.1 := ⟨sU.2.1, sU.2.2.1, sU.2.2.2.1⟩
  obtain ⟨R0, hR0, -⟩ := hcen w0 hw0a hw0b
  have hmono : ∀ (c : StableRationalIdeal V t B T i) (n : ℕ), ∀ R ∈ L, IsPrincipalAt (pullback (T.X' i).F.X c.J) R →
      ∃ m ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R, pullback (T.X' i).F.X (idealPow c.J n) R = spanIn R {m} := by
    intro c n R hR hpr
    obtain ⟨g, hg⟩ := hpr
    obtain ⟨Rx, hRx, hd⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hWs (hLo.1 hR)
    have hloc : IsLocalSubalgebra R := isLocalRing_of_mem_isNormalVariety H.base hWv (hLo.1 hR)
    have e : pullback (T.X' i).F.X (idealPow c.J n) R = spanIn R {g ^ n} := by
      rw [(H.idls.pull_ops (I := c.J) (J := c.J) (T.X' i).F.var hloc ⟨Rx, hRx, hd⟩).2.2 n]
      exact span_pow_eq_spanIn_pow_of_eq_spanIn_singleton hg n
    have hcn := hG.stab_pow i c.J n c.hJ
    exact ⟨g ^ n, PrincipalAtCenter.mem_boundaryMonoid_of_pullback_eq_spanIn_singleton _ H.idls ⟨hcn.1, hcn.2.1, hcn.2.2.1⟩ hRx hloc hd e, e⟩
  refine ⟨sU, L, _, hL, hUL, ⟨hL.1, ⟨hUL.trans hLo.1, hUo.2⟩, ⟨R0, hR0⟩, hUinv,
    fun R hR => hL.2.2.2.2 R (hUL hR)⟩, fun R hR => hsp R (hUL hR),
    fun R hR => ⟨hmono a b.D R (hUL hR) hR.1.2, hmono b a.D R (hUL hR) hR.2⟩, ?_, hcen, ?_⟩
  · intro w hwT J' hJ' hv
    obtain ⟨h1, h2, R, hR, c⟩ := hwT
    exact hPS w ⟨h1, h2, R, hUL hR, c⟩ J' hJ' (monomialConditionOn_mono hUL hv)
  · intro w ha hb
    obtain ⟨R, hRU, c⟩ := hcen w ha hb
    have hpsv := hPV w R (hUL hRU) c sU.1 hsUQ ((H.normalizedBlowupProperties.var (T.X' i).F.var hsUQ.1).2.2.1 R (hLo.1 (hUL hRU)))
    exact hPS w (mem_tube_of_mem_normSphere_of_isCenteredAt w.2 (hUL hRU) c) sU.1 hsUQ hpsv
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
