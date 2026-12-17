import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ : Type u} [CommRing Λ] {mm : ℕ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsLocalizationOfAdjoin {K : Type u} [Field K] [Algebra Λ K] (B₀ : Subalgebra Λ K) (S : Set K) (R' : Subalgebra Λ K) : Prop :=
  ∀ f ∈ R', ∃ s ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ S), ∃ t ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ S),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' t ∧ f = s / t

def UniformNearnessOfLocalToricForm (Vp : PerfectCompleteValuation p O) (tt : Fin mm → Λ) (K : Type u) [Field K] [Algebra Λ K] : Prop := MonicPolynomialsHaveRoots Vp →
  ∀ (P Q : UntiltPoint Vp Λ K tt) (B₀ R' : Subalgebra Λ K) (G : Set K) (π' : IdealSheaf Λ K),
  (∀ f ∈ B₀, IsResidueCompatibleAt P Q f) → (∀ g ∈ G, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.HaveCommonNonzeroTilt P Q g) → IsCenter P R' → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm B₀ G π' R' →
  (∃ ϖ₁ : O, Vp.v ϖ₁ < 1 ∧ ∀ f ∈ B₀, UnitBallCongruence.IsCongruentModAt ϖ₁ P Q (f : K)) →
  (∃ S : Finset K, (↑S ⊆ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.laurentMonomials G ∩ (R' : Set K)) ∧ IsLocalizationOfAdjoin B₀ ↑S R') →
  (∃ T : Finset K, (∀ t ∈ T, t ∈ R' ∧ P.seminorm t < 1) ∧ π' R' ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' ↑T) →
  ∃ ϖ : O, Vp.v ϖ < 1 ∧ (∀ x ∈ π' R', P.seminorm x ≤ Vp.v ϖ ∧ Q.seminorm x ≤ Vp.v ϖ) ∧
    ∀ f ∈ (B₀ : Set K) ∪ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.laurentMonomials G ∩ (R' : Set K)), UnitBallCongruence.IsCongruentModAt ϖ P Q f

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
