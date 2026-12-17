import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
def SupremumIsIdealNormOfStability (Λ : Type u) [CommRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
  [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
  (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K),
  (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q, IsMonomialRadiusMove F om V T P Q → Q ∈ boundaryPoints (Vp := Vp) (t := t) F V) →
  (∀ I, stab V I → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V,
    (∀ Q, om P Q → ballSupNorm F V T I Q = ballSupNorm F V T I P) ∧
    (∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
      ballSupNorm F V T I Q = ballSupNorm F V T I P)) →
  (∀ I, stab V I → ∃ (D : ℕ) (J : IdealSheaf Λ K), 1 ≤ D ∧ IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V J P = ballSupNorm F V T I P ^ D) →
  ExistsStableIdealOfBallSup F om stab V T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
