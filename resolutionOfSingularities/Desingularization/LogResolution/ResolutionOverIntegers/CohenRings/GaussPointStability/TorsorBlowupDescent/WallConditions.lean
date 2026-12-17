import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.MonomialCenterInDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

def CubeLeafWallCondition {i : ℕ} (a b J : StableRationalIdeal V t B T i) (Ξ I0 : CubeStableModel V t B T (i+1)) (V0 : PointSpace k (T.Kf (i+1))) : Prop :=
  ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1 →
    (∃ R ∈ V0, u.1.IsCentredAt R ∧ HasLevelDataAt a b w u R ∧ IsPrincipalAt (pullToExtension (T.X' i).F.X J.J) R) ∧
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 I0.1 u.1 ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F I0.1 Ξ.1 u.1

def SideLeafWallCondition {i : ℕ} (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i) (Is : CubeStableModel V t B T (i+1)) (Vs : PointSpace k (T.Kf (i+1))) :
    Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.IsSideLeafResolution a b s Vs ∧
    ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      (∃ R ∈ Vs, u.1.IsCentredAt R) ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Is.1 u.1 ∧
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Is.1 (pullToExtension (T.X' i).F.X s.1) u.1

theorem exists_sideLeaf_wallCondition_or_not_isSeenMonomiallyAt (hExistsSideLeafOverWall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsSideLeafOverWall V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i)
    (I0 : CubeStableModel V t B T (i+1)) (V0 : PointSpace k (T.Kf (i+1))) (h0 : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F I0.1 V0) :
    ∃ (Is : CubeStableModel V t B T (i+1)) (Vs : PointSpace k (T.Kf (i+1))), InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F Is.1 Vs ∧
      ((∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 → False) ∨ SideLeafWallCondition a b s Is Vs) := by
  rcases hExistsSideLeafOverWall i a b s with hv | ⟨Is, Vs, hl, hsh, hcl⟩
  · exact ⟨I0, V0, h0, Or.inl hv⟩
  · exact ⟨Is, Vs, hl, Or.inr ⟨hsh, hcl⟩⟩

theorem exists_center_hasLevelDataAt_of_liesOnWall [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k)
    (h : BaseGermAxioms V t B T) {i : ℕ} (a b J : StableRationalIdeal V t B T i) (Ξ I0 Is : CubeStableModel V t B T (i+1)) (s : CubeStableModel V t B T i)
    {V0 Vs W0 Ws : PointSpace k (T.Kf (i+1))} {mm0 : IdealSheaf k (T.Kf (i+1))}
    (hleaf0 : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F I0.1 V0) (hcl0 : CubeLeafWallCondition a b J Ξ I0 V0) (hW0 : W0 = normalizedBlowup V0 mm0)
    (hok : SideLeafWallCondition a b s Is Vs)
    (hlast : ∀ w ∈ (T.X' (i+1)).F.normSphere, w ∈ (T.X' (i+1)).F.tube V0 → w ∈ (T.X' (i+1)).F.tube Vs →
      IsDominatedByMonomials (T.X' (i+1)).F I0.1 Is.1 w → IsDominatedByMonomials (T.X' (i+1)).F Is.1 I0.1 w → ∃ R ∈ W0 ∩ Ws, w.IsCentredAt R) :
    ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1 →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X s.1) u.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Ξ.1 u.1 →
      ∃ R ∈ W0 ∩ (W0 ∩ Ws), u.1.IsCentredAt R ∧ HasLevelDataAt a b w u R := by
  intro w u hon pa pb pJ ha hb h5 h6
  obtain ⟨hR0, h1, h2⟩ := hcl0 w u hon pa pb pJ
  obtain ⟨⟨Rs, hRs, hcs⟩, h3, h4⟩ := hok.2 w u hon ha hb
  obtain ⟨q1, q2⟩ := related_pair_of_trans_pullUp h Ξ I0 Is s u h1 h2 h3 h4 h5 h6
  obtain ⟨R0, hR0m, hc0, -⟩ := hR0
  obtain ⟨R, ⟨hRa, hRb⟩, hc⟩ := hlast u.1 u.2 ⟨u.2.1.1, u.2.1.2.1, R0, hR0m, hc0⟩ ⟨u.2.1.1, u.2.1.2.1, Rs, hRs, hcs⟩
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes.psj_of_isSeenMonomiallyAt q1) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes.psj_of_isSeenMonomiallyAt q2)
  have hRn : R ∈ normalizedBlowup V0 mm0 := hW0 ▸ hRa
  exact ⟨R, ⟨hRa, hRa, hRb⟩, hc, (levelData_and_isPrincipalAt_of_mem_normalizedBlowup hv hp hNV h a b J hleaf0 w u (hcl0 w u hon pa pb pJ).1 mm0 R hRn hc).1⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
