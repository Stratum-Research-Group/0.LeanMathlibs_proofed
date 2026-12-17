import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.BoundaryMonoidGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentUnitLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsMonomialGeneratorOfPrincipalOnCube_of_torusDescent [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ}
    {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k)
    (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (hD2I : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent k) (hD2C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k)
    (hVP : TorusDescentHypothesesOnUnitLocus red s t φ V B T) (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks V κ) : ExistsMonomialGeneratorOfPrincipalOnCube V t B T := by
  intro i a b J W0 hW0 u R hR hc hP
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k (T.Kf (i+1)) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨Wp, hD2⟩ := hVP i a b W0 hW0 ⟨R, hR⟩
  have hIdl := hD2I K (T.Kf i) (T.Kf (i+1)) p O V κ red e m s t φ B.F B.N i (T.X' i) (T.X' (i+1)) _ _ _ _ Wp _ hD2
  obtain ⟨hInvI, hCos, -⟩ := hD2C K (T.Kf i) (T.Kf (i+1)) p O V κ red e m s t φ B.F B.N i (T.X' i) (T.X' (i+1)) _ _ _ _ Wp _ 1 hD2
    hBoundedSeminormsArePullbacks one_pos (T.isCubeOf i)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hWp, hVpo, -, hinvs, hunit, -, -⟩ := hD2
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
  have hdom : Dominates R' R := by
    obtain ⟨R'', hR'', -, -, -, -, -, -, hd⟩ := hR'n
    have := hp.cen_uniq hVpv hR'' hR (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_of_dominates u.1 R' R'' hcR' hd) hc
    rwa [this] at hd
  refine ⟨comapBase R', ⟨R', hR'n, rfl⟩, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R' hcR', ?_⟩
  obtain ⟨m₁, m₂, hm1, -, hU⟩ := hunit R hR
  have hm10 : m₁ ≠ 0 := by
    intro h
    have h0 := hU.2.1
    rw [h, div_zero, map_zero, zero_mul] at h0
    exact h0 rfl
  obtain ⟨R1, hR1, hd1⟩ : ∃ R1 ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R) R1 := by
    by_contra hno
    push_neg at hno
    have hmem : algebraMap (T.Kf i) (T.Kf (i+1)) m₁ ∈ pullToExtension (T.X' i).F.X (idealPow a.J b.D) R := by
      rw [hm1]; exact Submodule.subset_span rfl
    have hempty : {f | ∃ R2 ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R) R2 ∧ f ∈ idealPow a.J b.D R2} = ∅ := by
      ext f; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R2, hR2, hd2, -⟩; exact hno R2 hR2 hd2
    unfold pullToExtension at hmem
    rw [hempty, Set.image_empty] at hmem
    unfold spanIn at hmem
    rw [Submodule.span_empty] at hmem
    have h0 : algebraMap (T.Kf i) (T.Kf (i+1)) m₁ = 0 := (Submodule.mem_bot _).1 hmem
    exact hm10 ((map_eq_zero_iff _ (algebraMap (T.Kf i) (T.Kf (i+1))).injective).1 h0)
  exact exists_boundaryMonoid_generator_of_isPrincipalAt hb hv (T.X' i).F.var J.hJ.1 J.hJ.2.2.1 (hp.cen_loc hc)
    (hp.cen_loc (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R hc)) (hp.cen_loc (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R' hcR'))
    hdom hR1 hd1 hP
end

theorem existsMonomialGeneratorOfPrincipalOnCube_forAllBases (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k)
    (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (hD2I : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent k) (hD2C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k)
    (hTorusDescentAllBases : TorusDescentHypothesesOnUnitLocusForAllBases k p κ red s t φ) :
    FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
      (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ExistsMonomialGeneratorOfPrincipalOnCube V t B T := by
  intro hk K _ _ _ O _ _ _ V B T h hV hB
  exact existsMonomialGeneratorOfPrincipalOnCube_of_torusDescent hb hv hp hm hNV hD2I hD2C (hTorusDescentAllBases hk K O V B T h hV hB) hV.2.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
