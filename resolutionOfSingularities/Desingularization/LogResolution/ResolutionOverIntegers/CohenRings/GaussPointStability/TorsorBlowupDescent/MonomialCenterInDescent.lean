import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.GoodCubes
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem exists_center_mem_descent_and_isSeenMonomiallyAt [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ}
    {s : Fin e → k} {φ : k →+* k} (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (hD2I : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent k) (hD2C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k)
    (hVP : TorusDescentHypothesesOnUnitLocus red s t φ V B T) (hSD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLeafMonomiallyBoundedOfIsSideLeafResolution V t B T) (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks V κ) {i : ℕ}
    (a b : StableRationalIdeal V t B T i) (s₀ : CubeStableModel V t B T i)
    {W0 Vs : PointSpace k (T.Kf (i+1))} {mms : IdealSheaf k (T.Kf (i+1))} (hW0 : IsRegularEquivariantCubeOpen V t T i W0)
    (hshape : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.IsSideLeafResolution a b s₀ Vs) (hmono : InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F Vs mms)
    (I : IdealSheaf k (T.Kf i)) (hI : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I)
    (hIo : IsOpenSubspace (descent T i a b W0) (normalizedBlowup (T.X' i).F.X I)) (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1))
    (R : Subalgebra k (T.Kf (i+1))) (hres : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1) (hR : R ∈ levelUnitLocus T i a b W0)
    (hRs : R ∈ normalizedBlowup Vs mms) (hc : u.1.IsCentredAt R)
    (ha : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀.1 a.J w.1) (hb' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀.1 b.J w.1) :
    (∃ R₀ ∈ descent T i a b W0, w.1.IsCentredAt R₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsMonomiallyBoundedAt (T.X' i).F s₀.1 R₀ w.1) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀.1 I w.1 := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  have hW0v : IsNormalVariety W0 := by
    obtain ⟨Wp, hWp, hW0p, -⟩ := hW0
    exact hv.openVar _ _ _ (hm.var hWp).1 hW0p ⟨R, hR.1⟩
  obtain ⟨Wp, hD2⟩ := hVP i a b W0 hW0 ⟨R, hR⟩
  have hIdl := hD2I K (T.Kf i) (T.Kf (i+1)) p O V κ red e m s t φ B.F B.N i (T.X' i) (T.X' (i+1)) _ _ _ _ Wp _ hD2
  obtain ⟨hInvI, hCos, -⟩ := hD2C K (T.Kf i) (T.Kf (i+1)) p O V κ red e m s t φ B.F B.N i (T.X' i) (T.X' (i+1)) _ _ _ _ Wp _ 1 hD2
    hBoundedSeminormsArePullbacks one_pos (T.isCubeOf i)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hWp, hVpo, -, hinvs, -, -, -⟩ := hD2
  obtain ⟨hWpv, -, -, -, -, hsupp⟩ := hm.var hWp
  have hVpv : IsNormalVariety (levelUnitLocus T i a b W0) := hv.openVar _ _ _ hWpv hVpo ⟨R, hR⟩
  obtain ⟨⟨hwX, h1, -⟩, -⟩ := u.2
  obtain ⟨hwW, h1p⟩ := (hsupp u.1.R).2 ⟨hwX, h1⟩
  have hwV : u.1.R ∈ levelUnitLocus T i a b W0 := OpenFrame.point_mem_of_isCentredAt_of_isOpenSubspace hb hv hWpv hVpo hR hc hwW
  have h1IS : (1 : T.Kf (i+1)) ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct (T.X' (i+1)).F.G (a.D * b.D) u.1.R := by
    obtain ⟨-, n, hn⟩ := hCos u.1.R hwV h1p
    rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator.spanIn_eq_of_isCoherentIdeal hv hVpv hIdl hwV] at hn; exact hn
  obtain ⟨-, -, -, -, hcen⟩ := hNV (T.Kf (i+1)) (i+1) (T.X' (i+1)).F _ _ hVpv hinvs hIdl hInvI
  obtain ⟨R', ⟨hR'n, hcR'⟩, -⟩ := hcen u.1 ⟨R, hR, hc⟩ ⟨u.1.R, hwV, rfl, h1IS⟩
  have hR'n' := hR'n
  obtain ⟨R1, hR1, j, hj, hj0, A, hA, hR'A, hdR'⟩ := hR'n'
  have hc1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_of_dominates u.1 R' R1 hcR' hdR'
  have he : R1 = R := hp.cen_uniq hW0v hR1.1 hR.1 hc1 hc
  have hR1s : R1 ∈ levelUnitLocus T i a b (normalizedBlowup Vs mms) := ⟨by rw [he]; exact hRs, hR1.2⟩
  have hR's : R' ∈ normalizedBlowup (levelUnitLocus T i a b (normalizedBlowup Vs mms)) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct (T.X' (i+1)).F.G (a.D * b.D)) :=
    ⟨R1, hR1s, j, hj, hj0, A, hA, hR'A, hdR'⟩
  obtain ⟨hmon, hPS⟩ := hSD i a b s₀ Vs hshape mms hmono w u R' hres hR's hcR' ha hb'
  have hR₀ : comapBase (K := T.Kf i) R' ∈ descent T i a b W0 := ⟨R', hR'n, rfl⟩
  have hc₀ : w.1.IsCentredAt (comapBase (K := T.Kf i) R') := by
    rw [← hres]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R' hcR'
  have hprin := (hNV (T.Kf i) i (T.X' i).F (T.X' i).F.X I (T.X' i).F.var (T.X' i).F.inv hI.1 hI.2.1).2.2.1
    _ (hIo.1 hR₀)
  exact ⟨⟨_, hR₀, hc₀, hmon⟩, hPS I hI hprin⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
