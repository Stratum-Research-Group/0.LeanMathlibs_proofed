import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackAndLiftIdeals
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

def IsSncAtIffAlongPolynomialLocalization : Prop := ∀ (Λ K K' : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
  (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') {N : ℕ} (z : Fin N → K')
  (Q : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))) (π : IdealSheaf Λ K) (π' : IdealSheaf Λ K'),
  IsNoetherianRing R → IsLocalRing R → AlgebraicIndependent ι.toRingHom.fieldRange z → Q.IsPrime →
  R' = localizationAt (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) Q → R'.comap ι = R →
  π R ⊆ R → π R = spanIn R (π R) → π' R' = spanIn R' (ι '' π R) →
  (IsSncAt π R ↔ IsSncAt π' R')

def IsPrincipalIffAlongPolynomialLocalization : Prop := ∀ (Λ K K' : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
  (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') {N : ℕ} (z : Fin N → K')
  (Q : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))) (I : Set K),
  IsNoetherianRing R → IsLocalRing R → AlgebraicIndependent ι.toRingHom.fieldRange z → Q.IsPrime →
  R' = localizationAt (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) Q → R'.comap ι = R →
  I ⊆ R → ((∃ g, spanIn R I = spanIn R {g}) ↔ ∃ g, spanIn R' (ι '' I) = spanIn R' {g})

def IntegralClosureOfPolynomialExtension : Prop := ∀ (k K K' : Type u) [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (ι : K →ₐ[k] K') {N : ℕ} (z : Fin N → K') (A : Subalgebra k K),
  AlgebraicIndependent ι.toRingHom.fieldRange z → Subfield.closure (Set.range ι ∪ Set.range z) = ⊤ →
  ∀ x : K', IsIntegral (Algebra.adjoin k (ι '' (A : Set K) ∪ Set.range z)) x →
    x ∈ Algebra.adjoin k (ι '' {y : K | IsIntegral A y} ∪ Set.range z)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

def CenterOnLiftedBlowupIsPolynomialLocalization (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  ∀ (I : IdealSheaf Λ KV), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsMonomialRadiusStable F om V Tv V I →
  ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ yy.tiltData.Kh t), P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F V →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X →
    ∀ R ∈ normalizedBlowup V I, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.liftIdeal yy I), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R' →
      R'.comap yy.tiltData.ι = R ∧ ∃ (N : ℕ) (z : Fin N → yy.tiltData.Kh)
        (Q : Ideal (Algebra.adjoin Λ (yy.tiltData.ι '' (R : Set KV) ∪ Set.range z))),
        AlgebraicIndependent yy.tiltData.ι.toRingHom.fieldRange z ∧ Q.IsPrime ∧
        R' = localizationAt (Algebra.adjoin Λ (yy.tiltData.ι '' (R : Set KV) ∪ Set.range z)) Q

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
