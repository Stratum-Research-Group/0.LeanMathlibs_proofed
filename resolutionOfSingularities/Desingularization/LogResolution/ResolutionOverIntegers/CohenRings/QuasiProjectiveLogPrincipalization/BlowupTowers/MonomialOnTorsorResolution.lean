import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

def IdealNormGrowsLinearlyOnBalls (π : IdealSheaf Λ K) (V : PointSpace Λ K) (If : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (c : ℝ) : Prop :=
  untiltIdealNorm V If P = 0 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    c * r ≤ sSup {x | ∃ Q : UntiltPoint Vp Λ K t,
      InBall (p := p) (π := π) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true ∧ x = untiltIdealNorm V If Q}

def UntiltRestrictsTo (ι : K →ₐ[Λ] K') (P' : UntiltPoint Vp Λ K' t) (P : UntiltPoint Vp Λ K t) : Prop :=
  ∃ h : P.ξ = P'.ξ, P.R = P'.R.comap ι ∧
    ∀ x (hx : x ∈ P.R) (hx' : ι x ∈ P'.R), (P.η ⟨x, hx⟩ : UntiltField Vp P.ξ) = cast (congrArg (UntiltField Vp) h.symm) (P'.η ⟨ι x, hx'⟩)

def IsMonomialTimesVanishingParameterAt {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (VL : PointSpace Λ K) (fI : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) : Prop :=
  ∀ x ∈ VL, IsCenter P x → ∃ m f', m ∈ boundaryMonoid (pullback F.X F.π) x ∧ f' ∈ x ∧
    pullback F.X fI x = spanIn x {m * f'} ∧
    (∃ L : LogCoordinates x (pullback F.X F.π x), IsPositiveOrthant L ∧ f' ∈ Set.range L.y) ∧ P.seminorm f' = 0

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
