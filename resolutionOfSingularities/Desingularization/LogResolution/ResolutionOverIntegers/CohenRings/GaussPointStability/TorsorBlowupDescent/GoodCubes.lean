import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.LevelDataOfDominates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.GoodCube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem goodCube_empty (h : BaseGermAxioms V t B T) (i : ℕ) : IsRegularEquivariantCubeOpen V t T i (∅ : PointSpace k (T.Kf (i+1))) := by
  have h1 := h.stab_one (i+1)
  refine ⟨normalizedBlowup (T.X' (i+1)).F.X unitIdeal, ⟨unitIdeal, ⟨h1.1, h1.2.1, h1.2.2.1⟩, rfl⟩, ⟨Set.empty_subset _, fun R h => by simp at h⟩,
    fun R h => by simp at h, fun R h => by simp at h, fun R h => by simp at h, fun P hP => ?_⟩
  obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP
  simp at hR

theorem goodCube_normalizedBlowup_of_leaf [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ}
    {s : Fin e → k} {φ : k →+* k} (hk : FrobeniusLiftBase k p κ red s t φ) (hLogBlowupOpen : StrictNormalCrossingsSlice.LogBlowupOpenInModel k)
    (hL : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hGV : IsGoodPerfectValuation k p κ t V B) (hOK : IsAdmissibleBase k p t B) {i : ℕ} {I0 : IdealSheaf k (T.Kf (i+1))} {V0 : PointSpace k (T.Kf (i+1))}
    {mm : IdealSheaf k (T.Kf (i+1))} (hleaf : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F I0 V0)
    (heq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) V0)
    (hmm : InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F V0 mm) (hinv : (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup V0 mm))
    (hsnc : ∀ R ∈ normalizedBlowup V0 mm, IsStrictNormalCrossingsPrincipal (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R) :
    IsRegularEquivariantCubeOpen V t T i (normalizedBlowup V0 mm) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  obtain ⟨hQ, hop, -, hinv0, hsnc0⟩ := hleaf
  have hW : (T.X' (i+1)).F.IsBlowupModel (normalizedBlowup (T.X' (i+1)).F.X I0) := ⟨I0, hQ, rfl⟩
  obtain ⟨W', hW', hopW'⟩ := hLogBlowupOpen (T.Kf (i+1)) (i+1) (T.X' (i+1)).F _ V0 mm hW hop hinv0 hsnc0 hmm.1 hmm.2.1 hmm.2.2
  have hbase : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some B.N) := ⟨B.N_pos, B.snc⟩
  have heq' := (hL K (T.Kf (i+1)) p O V κ red e m s t φ hk hGV.1 hGV.2.2.1
    ⟨B.F, hOK.1, hOK.2.1, fun R hR => (B.snc R hR).2⟩ (some B.N) (i+1) (T.X' (i+1)) hbase _ V0 hW hop
    hinv0 heq).2 mm hmm.1 hmm.2.1 hmm.2.2
  exact ⟨W', hW', hopW', hinv, hsnc, heq'⟩

theorem levelData_and_isPrincipalAt_of_mem_normalizedBlowup [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k)
    (h : BaseGermAxioms V t B T) {i : ℕ} (a b J : StableRationalIdeal V t B T i) {I0 : IdealSheaf k (T.Kf (i+1))} {V0 : PointSpace k (T.Kf (i+1))}
    (hleaf : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F I0 V0) (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1))
    (hR0 : ∃ R ∈ V0, u.1.IsCentredAt R ∧ HasLevelDataAt a b w u R ∧ IsPrincipalAt (pullToExtension (T.X' i).F.X J.J) R)
    (mm : IdealSheaf k (T.Kf (i+1))) (R : Subalgebra k (T.Kf (i+1))) (hR : R ∈ normalizedBlowup V0 mm) (hc : u.1.IsCentredAt R) :
    HasLevelDataAt a b w u R ∧ IsPrincipalAt (pullToExtension (T.X' i).F.X J.J) R := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  obtain ⟨R0, hR0, hc0, hlev0, hP0⟩ := hR0
  obtain ⟨R1, hR1, -, -, -, -, -, -, hdom⟩ := hR
  have hc1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_of_dominates u.1 R R1 hc hdom
  have he : R1 = R0 := hp.cen_uniq (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes.isNormalVariety_of_isRegularInvariantOpenOfModel hv hNV hleaf) hR1 hR0 hc1 hc0
  subst he
  have hl : IsLocalSubalgebra (comapBase (K := T.Kf i) R) := hp.cen_loc (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R hc)
  obtain ⟨h1, h2⟩ := levelData_and_isPrincipalAt_of_dominates hv h a b w u hlev0 hdom hl
  exact ⟨h1, h2 _ hP0⟩

theorem related_pair_of_trans_pullUp (h : BaseGermAxioms V t B T) {i : ℕ} (Ξ I0 Is : CubeStableModel V t B T (i+1)) (s : CubeStableModel V t B T i) (u : CubeNormSphere T (i+1))
    (h1 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 I0.1 u.1) (h2 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F I0.1 Ξ.1 u.1)
    (h3 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Is.1 u.1)
    (h4 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Is.1 (pullToExtension (T.X' i).F.X s.1) u.1)
    (h5 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X s.1) u.1)
    (h6 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Ξ.1 u.1) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F I0.1 Is.1 u.1 ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Is.1 I0.1 u.1 := by
  let us : CubeStableModel V t B T (i+1) := ⟨pullToExtension (T.X' i).F.X s.1, h.stab_pull i s.1 s.2⟩
  have hΞs : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 Is.1 u.1 := h.ps_trans (i+1) us Ξ Is.1 Is.2 u h5 h3
  have hsI0 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F us.1 I0.1 u.1 := h.ps_trans (i+1) Ξ us I0.1 I0.2 u h6 h1
  exact ⟨h.ps_trans (i+1) Ξ I0 Is.1 Is.2 u h2 hΞs, h.ps_trans (i+1) us Is I0.1 I0.2 u h4 hsI0⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
