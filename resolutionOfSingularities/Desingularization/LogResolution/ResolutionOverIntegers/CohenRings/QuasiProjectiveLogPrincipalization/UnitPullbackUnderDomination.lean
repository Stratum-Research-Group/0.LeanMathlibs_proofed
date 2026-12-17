import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeInterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFieldTranscendence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem one_mem_pullback_of_dominates_of_one_mem {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {X : PointSpace Λ K} {π : IdealSheaf Λ K} {R R0 : Subalgebra Λ K}
    (h0 : R0 ∈ X) (hd : Dominates R R0) (h : (1 : K) ∈ π R0) : (1 : K) ∈ pullback X π R :=
  Submodule.subset_span ⟨R0, h0, hd, h⟩

theorem one_mem_pullToExtension_of_dominates {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
    [IsScalarTower Λ K K'] {X : PointSpace Λ K} {π : IdealSheaf Λ K} {R' : Subalgebra Λ K'} {R0 : Subalgebra Λ K} (h0 : R0 ∈ X)
    (hd : Dominates (comapBase (K := K) R') R0) (h : (1 : K) ∈ π R0) : (1 : K') ∈ pullToExtension X π R' :=
  Submodule.subset_span ⟨1, ⟨R0, h0, hd, h⟩, map_one _⟩

theorem radiusExponentLargeEnough_of_dominatesDimAddPDegree {k K : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hD : FrobeniusLiftBase k p κ red s t φ)
    (hFN : FiniteNormalization k) [Field K] [Algebra k K] [FaithfulSMul k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (hsc : BoundaryContainsParameters B.F t)
    (T : CubeTower B.F) (i : ℕ) : ∀ r₀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorFrame T i r₀),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.RadiusExponentDominatesDimAddPDegree p (T.X' (i+1)).F 2 r₀ → StablePrincipalization.RadiusExponentLargeEnough p D.X2.F r₀ := by
  intro r₀ D hb W hW R hR h1 δ hδ
  have := hD.isDomain
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD
  have hM := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hD hFN
  have f1 : FaithfulSMul k (T.Kf (i+1)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have f2 : FaithfulSMul k (T.Kf (i+2)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have f3 : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨R₂, hR₂, hd₂⟩ := (hM.var hW).2.2.1.1 R hR
  have h2 : (1 : D.K₂) ∉ D.X2.F.π R₂ := fun h => h1 (one_mem_pullback_of_dominates_of_one_mem hR₂ hd₂ h)
  have hR₂' := hR₂
  rw [D.rad.2.2.1] at hR₂'
  obtain ⟨A, m₁, m₂, hTD, hA⟩ := hR₂'
  have hs := hB.spec_iff.1 hA
  obtain ⟨Rc, hRcA, hdc⟩ := (hB.centre (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartBase.isLocalSubalgebra_comapBase (K := T.Kf (i+2)) hs.1)
    fun a ha => hs.2.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartBase.algebraMap_mem_radiusTorsorChart ha)).exists
  have hRc := hTD.2.2.1 hRcA
  have h3 : (1 : T.Kf (i+2)) ∉ (T.X' (i+2)).F.π Rc := fun h => h2 (by
    rw [D.rad.2.2.2.1 R₂ hR₂]; exact one_mem_pullToExtension_of_dominates hRc hdc (one_mem_pullback_of_dominates_of_one_mem hRc ⟨le_rfl, subset_rfl⟩ h))
  have hcu := T.isCubeOf (i+1)
  obtain ⟨-, R', hR', hd'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isLocalSubalgebra_and_dominates_of_mem_cube hB (hcu.2.2.1 ▸ hRc)
  have h4 : (1 : T.Kf (i+1)) ∉ pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π R' := fun h => h3 (by
    rw [(FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hD).pull_self (T.X' (i+1)).F.var (T.X' (i+1)).F.idl hR'] at h
    rw [hcu.2.2.2.1 Rc hRc]; exact one_mem_pullToExtension_of_dominates hR' hd' h)
  have hself := (hM.self (T.X' (i+1)).F).1
  have hle := hb _ hself R' hR' h4 _ (dimAddPDegreeEq_of_mem_boundary hD hFN _ (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hsc _) _ hself R' hR' h4)
  rw [DepthDimension.dimAddPDegreeEq_unique hδ (dimAddPDegreeEq_of_mem_boundary hD hFN _ (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hsc D.X2) W hW R hR h1)]
  obtain ⟨⟨S, -, ⟨A', hA'⟩, hch, -⟩, -⟩ := (T.X' (i+1)).F.var
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartBase.trdeg_lt_alephZero_of_isNormalAffineChart A' (hch A' hA'))
  have g1 : FaithfulSMul (T.Kf (i+1)) (T.Kf (i+2)) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have g2 : FaithfulSMul (T.Kf (i+2)) D.K₂ := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have e : Algebra.trdeg k D.K₂ = ((n + 2 : ℕ) : Cardinal) := by
    rw [← trdeg_add_eq k (T.Kf (i+2)) (A := D.K₂), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport.trdeg_eq_one_of_adjoin_transcendental_eq_top D.rad.1 D.rad.2.1,
      ← trdeg_add_eq k (T.Kf (i+1)) (A := T.Kf (i+2)), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport.trdeg_eq_one_of_adjoin_transcendental_eq_top hcu.1 hcu.2.1, hn]
    push_cast; ring
  rw [hn, Cardinal.toNat_natCast] at hle
  rw [e, Cardinal.toNat_natCast]
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
