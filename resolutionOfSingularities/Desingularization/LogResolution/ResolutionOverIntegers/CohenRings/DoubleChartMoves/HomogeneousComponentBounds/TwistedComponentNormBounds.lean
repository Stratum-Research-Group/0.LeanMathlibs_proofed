import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousComponentNorms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

def ComponentBoundExtendsFromTopPoints (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (J : IdealSheaf k K),
    IsCoherentIdeal F.X J → IsCosupportedIn F.X J (pullback F.X F.π) →
    ∀ (Ach : Subalgebra k K) (L : Finset (Fin jj → ℤ)) (fl : (Fin jj → ℤ) → K),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → F.G.IsHomogeneous Ach → spec Ach ⊆ F.X → (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ F.G.pc l) →
      (∀ R ∈ spec Ach, ∑ l ∈ L, fl l ∈ J R) →
      (∀ w : LocalSeminorm k K, w.R = ⊤ → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) → ∀ l ∈ L, w.v (fl l) ≤ idealNorm F.X J w) →
      ∀ w : LocalSeminorm k K, w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) → ∀ l ∈ L, w.v (fl l) ≤ idealNorm F.X J w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def teichmullerCharValue (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {J : ℕ} (θ : Fin J → Oˣ) (l : Fin J → ℤ) : UntiltField V ξ :=
  algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _
    ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (θ k)) ^ l k : (WittVector p O)ˣ) : WittVector p O))

def ComponentNormLeOfTwistedSumBound (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (ξ : WittVector p O), IsDistinguished V ξ → ∀ (J : ℕ) (L : Finset (Fin J → ℤ)) (c : (Fin J → ℤ) → UntiltField V ξ)
    (B : ℝ), (∀ θ : Fin J → Oˣ, (∀ k, V.v ((θ k : O) - 1) < 1) → (untiltFieldNorm V ξ (∑ l ∈ L, teichmullerCharValue V ξ θ l * c l) : ℝ) ≤ B) →
    ∀ l ∈ L, (untiltFieldNorm V ξ (c l) : ℝ) ≤ B

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

def ExistsUntiltPointOver (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ (Ach : Subalgebra Λ yy.tiltData.Kh) (w : LocalSeminorm Λ yy.tiltData.Kh), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → spec Ach ⊆ yy.tiltData.T.F.X → w.R = ⊤ →
    w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F (spec Ach) → ∃ P : UntiltPoint Vp Λ yy.tiltData.Kh t, P.LiesOver w

def TwistedSumNormLeIdealNorm (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (J : IdealSheaf Λ yy.tiltData.Kh) (d : ℕ), 0 < d → IsCoherentIdeal yy.tiltData.T.F.X J → IsCosupportedIn yy.tiltData.T.F.X J (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) →
    (∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (w : LocalSeminorm Λ yy.tiltData.Kh) (wb : LocalSeminorm kb yy.tiltData.Kb),
      yy.tiltData.T.Corresponds P τ → P.LiesOver w → τ.LiesOver wb → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X →
      idealNorm yy.tiltData.T.F.X J w = idealNorm yy.tiltData.T.Fb.X Ib wb ^ d) →
    ∀ (Ach : Subalgebra Λ yy.tiltData.Kh) (L : Finset (Fin (j + yy.tiltData.r) → ℤ)) (fl : (Fin (j + yy.tiltData.r) → ℤ) → yy.tiltData.Kh)
      (w : LocalSeminorm Λ yy.tiltData.Kh) (P : UntiltPoint Vp Λ yy.tiltData.Kh t), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → yy.tiltData.T.F.G.IsHomogeneous Ach →
      spec Ach ⊆ yy.tiltData.T.F.X → (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ yy.tiltData.T.F.G.pc l) → (∀ R ∈ spec Ach, ∑ l ∈ L, fl l ∈ J R) →
      w.R = ⊤ → P.LiesOver w → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F (spec Ach) →
      ∀ θ : Fin (j + yy.tiltData.r) → Oˣ, (∀ k, Vp.v ((θ k : O) - 1) < 1) → ∀ hR : ∀ l ∈ L, fl l ∈ P.R,
        (untiltFieldNorm Vp P.ξ (∑ l ∈ L.attach, teichmullerCharValue Vp P.ξ θ l.1 * P.η ⟨fl l.1, hR l.1 l.2⟩) : ℝ) ≤ idealNorm yy.tiltData.T.F.X J w

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
