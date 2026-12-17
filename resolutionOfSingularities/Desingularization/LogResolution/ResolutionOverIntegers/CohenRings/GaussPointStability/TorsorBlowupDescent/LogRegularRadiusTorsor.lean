import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.MonomialIdealClosureExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorMonomialDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable {Λ : Type u} [CommRing Λ]

theorem isLogRegularPrincipal_radiusTorsor {mt : ℕ} {t : Fin mt → Λ} (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ)
    (htg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t)
    {K K' : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
    [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t)
    {W Vt : PointSpace Λ K} {Nn Dd : IdealSheaf Λ K} {r : ℕ} {T : K'} {Fp : EquivariantBoundaryVariety Λ K' (j + 1)}
    (hW : F.IsBlowupModel W) (hVt : IsOpenSubspace Vt W) (hne : Vt.Nonempty) (hinv : F.G.IsCoveredByHomogeneousCharts Vt)
    (hgood : ∀ R ∈ Vt, IsLogRegularPrincipal (pullback F.X F.π) R) (hr : 0 < r) (hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F Vt Nn Dd)
    (hFp : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F Vt Nn Dd r T Fp) : ∀ R' ∈ Fp.X, IsLogRegularPrincipal (pullback Fp.X Fp.π) R' := by
  obtain ⟨hTt, hTK, hX, hπ, -⟩ := hFp
  have hHI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W Vt Nn Dd r := ⟨hW, hVt, hne, hinv, hr, hTH⟩
  have hVv : IsNormalVariety Vt := hv.openVar K Vt W (hM.var hW).1 hVt hne
  intro R' hR'
  have e : pullback Fp.X Fp.π R' = pullToExtension Vt (pullback F.X F.π) R' := by
    rw [hI.pull_self Fp.var Fp.idl hR', hπ R' hR']
  have hg := htg K j F hsc W Vt Nn Dd r hHI K' T hTt hTK (fun R hR => hgood R hR) R' (hX ▸ hR')
  refine ⟨?_, ?_⟩
  · unfold IsLogRegular at hg ⊢; rw [e]; exact hg
  · have := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase.isPrincipalAt_pullToExtension (K' := K') hVv (J := pullback F.X F.π)
      (fun c hc => (hgood c hc).2) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization.isLocalSubalgebra_of_mem hb hv Fp.var hR')
    obtain ⟨g, hg⟩ := this
    exact ⟨g, e.trans hg⟩

theorem monomialBlowupsExtendOnTorsor_of_logRegular {mt : ℕ} {t : Fin mt → Λ} [CharZero Λ] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ)
    (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (hCG : ExtensionByClosure Λ) (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion Λ t) (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ t)
    (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup Λ t) (hMI : MonomialIdealInvariant Λ) (htg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.MonomialBlowupsExtendOnTorsor Λ t := by
  intro K K' _ _ _ _ _ _ _ _ j F hsc W Vt Nn Dd r T Fp J1 O a b hW hVt hne hinv hgood hr hTH hFp hJ1 hJ1i hJ1m hO
    hOne hOi ha hb'
  have hX := Fp.var
  have hπ := Fp.idl
  have hscp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters Fp t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_of_isRadiusTorsorFrame hsc hFp
  have hXo : IsOpenSubspace Fp.X Fp.X := ⟨subset_rfl, fun R hR => ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset hX hR⟩
  have hXm : Fp.IsBlowupModel Fp.X := (hM.self Fp).1
  have hGP := isLogRegularPrincipal_radiusTorsor hb hv hI hM htg hsc hW hVt hne hinv hgood hr hTH hFp
  have conv : ∀ (m : IdealSheaf Λ K'), ∀ R ∈ Fp.X, (IsMonomialIdealAt Fp.π m R ↔ IsMonomialIdealAt (pullback Fp.X Fp.π) m R) := by
    intro m R hR
    unfold IsMonomialIdealAt boundaryMonoid
    rw [hI.pull_self hX hπ hR]
  have hGS : ∀ m, IsCoherentIdeal Fp.X m → (∀ R ∈ Fp.X, IsMonomialIdealAt (pullback Fp.X Fp.π) m R) →
      IsGoodOverBase Fp.X Fp.π (normalizedBlowup Fp.X m) ∧ ∀ R ∈ normalizedBlowup Fp.X m, IsPrincipalAt (pullback Fp.X Fp.π) R := fun m hm hmm =>
    ⟨⟨hX, hπ, (hN.var hX hm).1, (hN.var hX hm).2.1.1,
      fun R hR => (hLG K' (j + 1) Fp hscp Fp.X Fp.X m hXm hXo hGP hm hmm R hR).1⟩,
      fun R hR => (hLG K' (j + 1) Fp hscp Fp.X Fp.X m hXm hXo hGP hm hmm R hR).2⟩
  have hGX : IsGoodOverBase Fp.X Fp.π Fp.X :=
    ⟨hX, hπ, hX, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩, fun R hR => (hGP R hR).1⟩
  have hPX : ∀ R ∈ Fp.X, IsPrincipalAt (pullback Fp.X Fp.π) R ∨ IsSncAt (pullback Fp.X Fp.π) R := fun R hR => Or.inl (hGP R hR).2
  have hJ1m' : ∀ R ∈ Fp.X, IsMonomialIdealAt (pullback Fp.X Fp.π) J1 R := fun R hR => (conv J1 R hR).1 (hJ1m R hR)
  obtain ⟨hG1, hP1⟩ := hGS J1 hJ1 hJ1m'
  have hX1 := hG1.2.2.1
  have hOv : IsNormalVariety O := hv.openVar K' O (normalizedBlowup Fp.X J1) hX1 hO hOne
  obtain ⟨haI, hai, ham⟩ := ha
  obtain ⟨hc1, hc2, -, -⟩ := hCG hX1 hOv haI
  have ham1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialExtension.isMonomialIdealAt_extendByClosure hMX hN hI Fp.p Fp.p_prime Fp.p_nonunit Fp.pπ hscp hG1
    (fun R hR => Or.inl (hP1 R hR)) hO.1 ham hc1
  have hL1 : IsLogBlowup (pullback Fp.X Fp.π) Fp.X (normalizedBlowup Fp.X J1) := ⟨J1, hJ1, hJ1m', rfl⟩
  have hL12 : IsLogBlowup (pullback Fp.X Fp.π) (normalizedBlowup Fp.X J1) (normalizedBlowup (normalizedBlowup Fp.X J1) (extendByClosure O a)) :=
    ⟨_, hc1, ham1, rfl⟩
  have hL02 := hLC K' Fp.X Fp.π Fp.X _ _ Fp.p Fp.p_prime Fp.p_nonunit Fp.pπ hscp hGX hPX hL1 hL12
  obtain ⟨m2, hm2I, hm2m, hm2eq⟩ := id hL02
  obtain ⟨hG2, hP2⟩ : IsGoodOverBase Fp.X Fp.π (normalizedBlowup (normalizedBlowup Fp.X J1) (extendByClosure O a)) ∧
      ∀ R ∈ normalizedBlowup (normalizedBlowup Fp.X J1) (extendByClosure O a), IsPrincipalAt (pullback Fp.X Fp.π) R := by
    rw [hm2eq]; exact hGS m2 hm2I hm2m
  have hX2 := hG2.2.2.1
  have hOa : normalizedBlowup O a = normalizedBlowup O (extendByClosure O a) := hN.congr (fun R hR => (hc2 R hR).symm)
  have hO2 : IsOpenSubspace (normalizedBlowup O a) (normalizedBlowup (normalizedBlowup Fp.X J1) (extendByClosure O a)) := by
    rw [hOa]; exact (hN.res hX1 hc1 hO).2
  have hO2v : IsNormalVariety (normalizedBlowup O a) := (hN.var hOv haI).1
  obtain ⟨hbI, hbi, hbm⟩ := hb'
  obtain ⟨hd1, hd2, -, -⟩ := hCG hX2 hO2v hbI
  have hbm2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialExtension.isMonomialIdealAt_extendByClosure hMX hN hI Fp.p Fp.p_prime Fp.p_nonunit Fp.pπ hscp hG2
    (fun R hR => Or.inl (hP2 R hR)) hO2.1 hbm hd1
  have hL23 : IsLogBlowup (pullback Fp.X Fp.π) (normalizedBlowup (normalizedBlowup Fp.X J1) (extendByClosure O a))
      (normalizedBlowup (normalizedBlowup (normalizedBlowup Fp.X J1) (extendByClosure O a)) (extendByClosure (normalizedBlowup O a) b)) := ⟨_, hd1, hbm2, rfl⟩
  obtain ⟨mp, hmpI, hmpm, hmpeq⟩ := hLC K' Fp.X Fp.π Fp.X _ _ Fp.p Fp.p_prime Fp.p_nonunit Fp.pπ hscp hGX hPX hL02 hL23
  have hO3 : IsOpenSubspace (normalizedBlowup (normalizedBlowup O a) b) (normalizedBlowup Fp.X mp) := by
    rw [← hmpeq, hN.congr (W := normalizedBlowup O a) (fun R hR => (hd2 R hR).symm)]
    exact (hN.res hX2 hd1 hO2).2
  refine ⟨mp, hmpI, hMI K' (j + 1) Fp Fp.X Fp.X mp hXm hXo Fp.inv (fun R hR => (hGP R hR).1) hmpI hmpm,
    fun R hR => (conv mp R hR).2 (hmpm R hR), hO3, ?_⟩
  exact (hN.var hO2v hbI).2.2.2 Fp.G ((hN.var hOv haI).2.2.2 Fp.G hOi hai) hbi

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialExtension
