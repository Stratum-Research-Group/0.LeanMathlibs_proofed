import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_dominates_of_mem_normalizedBlowup {V : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V J) :
    ∃ R ∈ V, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩

theorem isStrictNormalCrossingsAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at *
  rw [← h]
  exact hs
end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_invertibleBoundaryVariety_of_windowHypotheses (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {eqv : PointSpace Λ K → Prop} {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ}
    (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) (hW : WindowHypotheses (p := p) F eqv V T r₀) (hne : V.Nonempty) :
    ∃ F' : InvertibleBoundaryVariety Λ K j p t, F'.X = V ∧ F'.π = pullback F.X F.π ∧ F'.G = F.G ∧ F'.IsBlowupModel V := by
  obtain ⟨⟨W, hWm, hVW⟩, -, hinvV, -, -, hTm, hTπ, -⟩ := hW
  obtain ⟨F', hX', hG', hπ', hp'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hB hFN K j F W V hWm hVW hne hinvV
  have hsc' : BoundaryContainsParameters F' t := by
    intro R hR i
    rw [hX'] at hR
    rw [hπ']
    obtain ⟨J0, -, rfl⟩ := hWm
    obtain ⟨R1, hR1, hd⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 hR)
    exact Submodule.subset_span ⟨R1, hR1, hd, hsc R1 hR1 i⟩
  have hpinv : ∀ R ∈ F'.X, IsPrincipalAt F'.π R := by
    intro R hR
    rw [hX'] at hR
    obtain ⟨g, -, hg⟩ := hTm.2.2 R hR
    rw [hπ']
    exact ⟨g ^ r₀, hTπ R hR g hg⟩
  refine ⟨{ toEquivariantBoundaryVariety := F', pe := hp'.trans hFp, algebraMap_mem_boundaryIdeal := hsc', pinv := hpinv }, hX', hπ', hG', ?_⟩
  have hM : F'.IsBlowupModel F'.X := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.baseIsModel Λ hB hFN K j F'
  rw [hX'] at hM
  exact hM

theorem exists_zariskiChart_of_windowHypotheses (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ)
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {eqv : PointSpace Λ K → Prop}
    {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ} (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) (hW : WindowHypotheses (p := p) F eqv V T r₀)
    {R : Subalgebra Λ K} (hR : R ∈ V) (h1 : (1 : K) ∉ pullback F.X F.π R) :
    ∃ c : ZariskiChart p (pullback F.X F.π) V, R ∈ spec c.A ∧ ∀ R' ∈ spec c.A, (1 : K) ∉ pullback F.X F.π R' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R' c.n := by
  obtain ⟨F', hX, hπ, -, hM⟩ := exists_invertibleBoundaryVariety_of_windowHypotheses hB hFN F hFp hsc hW ⟨R, hR⟩
  have hVW := hW.1.choose_spec.2
  have hps : ∀ R' ∈ V, pullback F'.X F'.π R' = pullback F.X F.π R' := by
    intro R' hR'
    have h := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).pull_self F'.var F'.idl (show R' ∈ F'.toEquivariantBoundaryVariety.X from hX ▸ hR')
    rw [h]
    change F'.π R' = pullback F.X F.π R'
    rw [hπ]
  obtain ⟨c₀, hc₀, hδ⟩ := hZ p κ red e m s t φ hB K j F' V V R hM ⟨subset_rfl, hVW.2⟩ hR
    (isStrictNormalCrossingsAt_congr (hps R hR).symm (hW.2.1 R hR)) (by rw [hps R hR]; exact h1)
  let c : ZariskiChart p (pullback F.X F.π) V :=
    { c₀ with pi := fun R' hR' => by rw [← hps R' (c₀.sub hR')]; exact c₀.pi R' hR' }
  exact ⟨c, hc₀, fun R' hR' h1' => hδ R' hR' (by rw [hps R' (c₀.sub hR')]; exact h1')⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart
