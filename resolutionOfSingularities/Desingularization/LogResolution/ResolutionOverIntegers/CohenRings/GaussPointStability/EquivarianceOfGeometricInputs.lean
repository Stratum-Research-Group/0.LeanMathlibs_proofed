import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FiniteProductStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LevelIdealRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FiniteIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableAdmissibleIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {sb : Fin e → k} {tp : Fin m → k} {φ : k →+* k}
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem exists_cubeStableModel_isPrincipalAt_normalizedBlowup (H : GeometricInputs k tp) (h : BaseGermAxioms V tp B T) {i n : ℕ} [FaithfulSMul k (T.Kf i)]
    (C : FrameOverBaseHypotheses V red sb tp φ B.F B.N (T.X' i)) (J : Fin n → IdealSheaf k (T.Kf i)) (hJ : ∀ l, IsStableOnCube V tp B T i (J l))
    (m : CubeStableModel V tp B T i) {m' : IdealSheaf k (T.Kf i)} {L : PointSpace k (T.Kf i)} {mm : IdealSheaf k (T.Kf i)}
    (hm' : IsStableAdmissibleIdeal V tp (some B.N) (T.X' i) m') (hl : IsRegularInvariantOpenOfModel (T.X' i).F m' L) (hLe : IsEquivariant V tp (some B.N) (T.X' i) L)
    (cL : ∀ w ∈ (T.X' i).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w → ∃ R ∈ L, w.IsCentredAt R)
    (pJ : ∀ w ∈ (T.X' i).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 (idealFinProd n J) w → ∀ R ∈ L,
      w.IsCentredAt R → IsPrincipalAt (pullback (T.X' i).F.X (idealFinProd n J)) R)
    (pS : ∀ R ∈ L, IsPrincipalAt (pullback (T.X' i).F.X m.1) R)
    (bl : ∀ w ∈ (T.X' i).F.normSphere, w ∈ (T.X' i).F.tube L → ∀ J', (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J' →
      IsMonomiallyBoundedOn (T.X' i).F L J' w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 J' w)
    (hmm : IsInvariantMonomialIdeal (T.X' i).F L mm) (hsn : ∀ R ∈ normalizedBlowup L mm, IsStrictNormalCrossingsPrincipal (pullback (T.X' i).F.X (T.X' i).F.π) R) :
    ∃ Bm : CubeStableModel V tp B T i,
      (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w.1 → (∀ l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 (J l) w.1) →
        StableModelGluing.ModelsSeeEachOther Bm m w ∧ ∃ R, StableModelGluing.IsCentredAtLogRegularPoint (V := V) Bm.1 w R ∧ ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R) ∧
      (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w.1 → (∀ l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 (J l) w.1) → ∀ R ∈ normalizedBlowup L mm,
        w.1.IsCentredAt R → StableModelGluing.IsCentredAtLogRegularPoint (V := V) Bm.1 w R ∧ ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R) := by
  have stQ : IsStableAdmissibleIdeal V tp (some B.N) (T.X' i) m.1 := ⟨⟨m.2.1, m.2.2.1, m.2.2.2.1⟩, m.2⟩
  obtain ⟨cenU, B₁, hB₁, hP⟩ := exists_isStableAdmissibleIdeal_of_normalizedBlowup H C stQ hm' hl hLe cL pJ pS bl hmm hsn
  have hJi : ∀ l, IsCoherentIdeal (T.X' i).F.X (J l) := fun l => (hJ l).1
  have split : ∀ (w : LocalSeminorm k (T.Kf i)) R, R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' i).F B₁ → w.IsCentredAt R →
      IsPrincipalAt (pullback (T.X' i).F.X (idealFinProd n J)) R → ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R := by
    intro w R hR c hp
    obtain ⟨Rx, hRx, hd⟩ := exists_dominates_mem_space_of_isBlowupModel H.model ⟨B₁, hB₁.1, rfl⟩ hR.1
    exact principal_pullback_of_principal_pullback_prod H.idls H.valuation_point c hRx hd n J hJi hp
  refine ⟨⟨B₁, hB₁.2⟩, fun w h1 hJl => ?_, fun w h1 hJl R hR c => ?_⟩
  · have hJw := principalAtPoint_finProd h m w h1 n J hJ hJl
    obtain ⟨p1, p2, pc⟩ := hP w.1 w.2 h1 hJw
    obtain ⟨R, hR, c⟩ := cenU w.1 w.2 h1
    obtain ⟨g, pr⟩ := pc R hR c
    exact ⟨⟨p1, p2⟩, R, ⟨g, c⟩, split w.1 R g c pr⟩
  · have hJw := principalAtPoint_finProd h m w h1 n J hJ hJl
    obtain ⟨-, -, pc⟩ := hP w.1 w.2 h1 hJw
    obtain ⟨g, pr⟩ := pc R hR c
    exact ⟨⟨g, c⟩, split w.1 R g c pr⟩

end

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {sb : Fin e → k} {tp : Fin m → k} {φ : k →+* k}
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem equivarianceForBase_of_geometricInputs (H : GeometricInputs k tp) (hk : FrobeniusLiftBase k p κ red sb tp φ) (h : BaseGermAxioms V tp B T) (hV : IsGoodPerfectValuation k p κ tp V B)
    (hB : IsAdmissibleBase k p tp B) : StableModelGluing.ExistsPrincipalizingStableModels V tp B T := by
  intro i n J s t hJ
  haveI : FaithfulSMul k (T.Kf i) := faithfulSMul_of_isScalarTower (K := K)
  have C : FrameOverBaseHypotheses V red sb tp φ B.F B.N (T.X' i) :=
    ⟨hk, hV.1, hV.2.2.1, hV.2.2.2.1.2, hB.1, hB.2.1, ⟨B.N_pos, B.snc⟩, hV.2.2.2.2 i (T.Kf i) (T.X' i)⟩
  have stQ : ∀ m : CubeStableModel V tp B T i, IsStableAdmissibleIdeal V tp (some B.N) (T.X' i) m.1 :=
    fun m => ⟨⟨m.2.1, m.2.2.1, m.2.2.2.1⟩, m.2⟩
  have hJJ : IsStableOnCube V tp B T i (idealFinProd n J) := stable_finProd h n J hJ
  have hJJQ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X (idealFinProd n J) := ⟨hJJ.1, hJJ.2.1, hJJ.2.2.1⟩
  have one : ∀ (m : CubeStableModel V tp B T i) {m' : IdealSheaf k (T.Kf i)} {L : PointSpace k (T.Kf i)},
      IsStableAdmissibleIdeal V tp (some B.N) (T.X' i) m' → IsRegularInvariantOpenOfModel (T.X' i).F m' L → IsEquivariant V tp (some B.N) (T.X' i) L →
      (∀ w ∈ (T.X' i).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w → ∃ R ∈ L, w.IsCentredAt R) →
      (∀ w ∈ (T.X' i).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 (idealFinProd n J) w → ∀ R ∈ L,
        w.IsCentredAt R → IsPrincipalAt (pullback (T.X' i).F.X (idealFinProd n J)) R) →
      (∀ R ∈ L, IsPrincipalAt (pullback (T.X' i).F.X m.1) R) →
      (∀ w ∈ (T.X' i).F.normSphere, w ∈ (T.X' i).F.tube L → ∀ J', (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J' →
        IsMonomiallyBoundedOn (T.X' i).F L J' w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 J' w) →
      ∃ Bm : CubeStableModel V tp B T i, ∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w.1 → (∀ l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 (J l) w.1) →
        StableModelGluing.ModelsSeeEachOther Bm m w ∧ ∃ R, StableModelGluing.IsCentredAtLogRegularPoint (V := V) Bm.1 w R ∧ ∀ l, IsPrincipalAt (pullback (T.X' i).F.X (J l)) R := by
    intro m m' L hm' hl hLe cL pJ pS bl
    obtain ⟨Vst, hVst, -, -⟩ := H.existsSncBlowupsDominatedPts (T.Kf i) i (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base hB.2.1 (T.X' i)) 0 ![m'] ![L] (fun l => by fin_cases l; exact hl)
    obtain ⟨mm, hI, hinv, hmono, heq, hsnc⟩ := hVst 0
    obtain ⟨Bm, c1, -⟩ := exists_cubeStableModel_isPrincipalAt_normalizedBlowup H h C J hJ m hm' hl hLe cL pJ pS bl ⟨hI, hinv, hmono⟩
      (fun R hR => hsnc R (heq ▸ hR))
    exact ⟨Bm, c1⟩
  rcases exists_isRegularInvariantOpenOfModel_of_isStable H C (stQ s) hJJQ with hs0 | ⟨s', Ls, hs', hls, hLse, cLs, pJs, pSs, bls, pvs⟩ <;>
  rcases exists_isRegularInvariantOpenOfModel_of_isStable H C (stQ t) hJJQ with ht0 | ⟨t', Lt, ht', hlt, hLte, cLt, pJt, pSt, blt, pvt⟩
  · exact ⟨s, t, fun w => ⟨fun h1 _ => (hs0 w.1 w.2 h1).elim, fun h1 _ => (ht0 w.1 w.2 h1).elim,
      fun h1 _ _ _ _ => (hs0 w.1 w.2 h1).elim⟩⟩
  · obtain ⟨B₂, c2⟩ := one t ht' hlt hLte cLt pJt pSt blt
    exact ⟨s, B₂, fun w => ⟨fun h1 _ => (hs0 w.1 w.2 h1).elim, c2 w, fun h1 _ _ _ _ => (hs0 w.1 w.2 h1).elim⟩⟩
  · obtain ⟨B₁, c1⟩ := one s hs' hls hLse cLs pJs pSs bls
    exact ⟨B₁, t, fun w => ⟨c1 w, fun h1 _ => (ht0 w.1 w.2 h1).elim, fun _ h1 _ _ _ => (ht0 w.1 w.2 h1).elim⟩⟩
  · obtain ⟨Vst, hVst, -, hpt⟩ := H.existsSncBlowupsDominatedPts (T.Kf i) i (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base hB.2.1 (T.X' i)) 1 ![s', t'] ![Ls, Lt]
      (fun l => by fin_cases l; exacts [hls, hlt])
    obtain ⟨mm0, h0I, h0inv, h0mono, h0eq, h0snc⟩ := hVst 0
    obtain ⟨mm1, h1I, h1inv, h1mono, h1eq, h1snc⟩ := hVst 1
    obtain ⟨B₁, c1a, c1b⟩ := exists_cubeStableModel_isPrincipalAt_normalizedBlowup H h C J hJ s hs' hls hLse cLs pJs pSs bls ⟨h0I, h0inv, h0mono⟩
      (fun R hR => h0snc R (h0eq ▸ hR))
    obtain ⟨B₂, c2a, c2b⟩ := exists_cubeStableModel_isPrincipalAt_normalizedBlowup H h C J hJ t ht' hlt hLte cLt pJt pSt blt ⟨h1I, h1inv, h1mono⟩
      (fun R hR => h1snc R (h1eq ▸ hR))
    refine ⟨B₁, B₂, fun w => ⟨c1a w, c2a w, fun hs1 ht1 hsJ htJ heqv => ?_⟩⟩
    obtain ⟨Rs, hRs, cs⟩ := cLs w.1 w.2 hs1
    obtain ⟨Rt, hRt, ct⟩ := cLt w.1 w.2 ht1
    have pss : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s' s.1 w.1 :=
      (monomialCondition_iff_on_blowup _ _ _ _).2 (monomialConditionOn_mono hls.2.1.1 (pvs w.1 w.2 Rs hRs cs s.1 (stQ s).1 (pSs Rs hRs)))
    have ptt : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F t' t.1 w.1 :=
      (monomialCondition_iff_on_blowup _ _ _ _).2 (monomialConditionOn_mono hlt.2.1.1 (pvt w.1 w.2 Rt hRt ct t.1 (stQ t).1 (pSt Rt hRt)))
    have pss' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 s' w.1 :=
      bls w.1 w.2 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt w.2 hRs cs) s' hs'.1 (pvs w.1 w.2 Rs hRs cs s' hs'.1
        ((H.normalizedBlowupProperties.var (T.X' i).F.var hs'.1.1).2.2.1 Rs (hls.2.1.1 hRs)))
    have ptt' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F t.1 t' w.1 :=
      blt w.1 w.2 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt w.2 hRt ct) t' ht'.1 (pvt w.1 w.2 Rt hRt ct t' ht'.1
        ((H.normalizedBlowupProperties.var (T.X' i).F.var ht'.1.1).2.2.1 Rt (hlt.2.1.1 hRt)))
    have hA : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s' t' w.1 :=
      h.ps_trans i s ⟨s', hs'.2⟩ t' ht'.2 w pss (h.ps_trans i t s t' ht'.2 w heqv.1 ptt')
    have hB' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F t' s' w.1 :=
      h.ps_trans i t ⟨t', ht'.2⟩ s' hs'.2 w ptt (h.ps_trans i s t s' hs'.2 w heqv.2 pss')
    obtain ⟨R, ⟨hR0, hR1⟩, c⟩ := hpt 1 w.1 w.2 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt w.2 hRs cs) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt w.2 hRt ct)
      ((monomialCondition_iff_on_blowup _ _ _ _).1 hA) ((monomialCondition_iff_on_blowup _ _ _ _).1 hB')
    obtain ⟨g1, p1⟩ := c1b w hs1 hsJ R (h0eq ▸ hR0) c
    obtain ⟨g2, -⟩ := c2b w ht1 htJ R (h1eq ▸ hR1) c
    exact ⟨R, g1, g2, p1⟩

end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (sb : Fin e → k) (tp : Fin m → k) (φ : k →+* k)

theorem equivarianceForAllFaithfulBases_of_geometricInputs (H : GeometricInputs k tp) : EquivarianceForAllFaithfulBases k p κ red sb tp φ := by
  intro hk K _ _ _ O _ _ _ V B T h hV hB
  exact equivarianceForBase_of_geometricInputs H hk h hV hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry
