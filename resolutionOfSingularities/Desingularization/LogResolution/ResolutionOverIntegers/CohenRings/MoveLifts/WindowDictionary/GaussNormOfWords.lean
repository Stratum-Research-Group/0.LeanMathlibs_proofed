import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussPointOrbitBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNorm
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.IdealNormAndPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussNorm

def IdealNormGaussPointLeOfGenerators (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop :=
  ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame k) (w η : A.Point) (R : Subalgebra k A.K) (l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k A.K)),
    R ∈ A.space → w.HasCenterOn R → R ≤ η.R → η.R ∈ A.space → A.c.IsPresentationWordAt R l →
    (∀ f ∈ R, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f)) → η ∈ A.F.tube A.space →
    ∀ (J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf k A.K) (A' : Subalgebra k A.K) (S : Set A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A' → A.F.G.IsGradedSubalgebra A' →
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A' ⊆ A.space → R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A' → S ⊆ A' →
      (∀ R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A', J R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' S) →
      ∀ t : ℝ, 0 ≤ t → (∀ s ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ s) ≤ t) → A.idealNorm J η ≤ t

def GaussNormTorusWordLeOfHomogeneous : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (R : Subalgebra kb yy.A.K) (ζ : yy.A.Point) (mA mB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationFamily yy.A.F.X) (pA pB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb yy.A.K),
    R ∈ yy.A.space → ζ.HasCenterOn R → yy.A.c.M = [mA, mB] → pA ∈ mA.presentationsAt R → pB ∈ mB.presentationsAt R →
    ∀ s ∈ R, (∃ l, s ∈ yy.A.F.G.pc l) →
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion [yy.A.c.tor, pA, pB]).τ s) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion [pA, pB]).τ s)

theorem subset_of_isCoherentIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace k K}
    (hX : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsNormalSeparatedVariety X) {J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf k K} (hJ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal X J) :
    ∀ R' ∈ X, J R' ⊆ R' := by
  intro R' hR'
  obtain ⟨S, -, hSR, -, hJS⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.exists_finite_spanIn_eq hX hJ hR'
  rw [hJS]
  intro x hx
  change x ∈ Submodule.span R' S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hSR hy
  | zero => exact R'.zero_mem
  | add a b _ _ ha hb => exact R'.add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def]
    exact R'.mul_mem r.2 ha

theorem idealNorm_nonneg {k K : Type u} [Field k] [Field K] [Algebra k K] (W : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace k K)
    (J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf k K) (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : 0 ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm W J w := by
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

end TorusGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
