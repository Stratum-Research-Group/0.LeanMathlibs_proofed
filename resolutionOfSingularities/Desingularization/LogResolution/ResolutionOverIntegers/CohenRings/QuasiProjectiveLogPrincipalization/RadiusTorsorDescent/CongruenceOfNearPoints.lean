import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UniformNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

namespace TeichmullerCongruence

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mm : ℕ} {tt : Fin mm → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

lemma exists_congAt_of_nearAt {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {P Q : UntiltPoint Vp Λ K tt} (hRP : R ≤ P.R) (hRQ : R ≤ Q.R)
    (h : NearAt π R P Q) : ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ f ∈ R, UnitBallCongruence.IsCongruentModAt ϖ P Q f := by
  obtain ⟨ηP, ηQ, hP, hQ, ϖ, hϖ, -, -, hC⟩ := h
  refine ⟨ϖ, hϖ, fun f hf => ⟨hRP hf, hRQ hf, fun wP wQ hwP hwQ => hC ⟨f, hf⟩ wP wQ ?_ ?_⟩⟩
  · exact UnitBallCongruence.algebraMap_untiltRing_injective P (by rw [hwP, hP ⟨f, hf⟩ (hRP hf)])
  · exact UnitBallCongruence.algebraMap_untiltRing_injective Q (by rw [hwQ, hQ ⟨f, hf⟩ (hRQ hf)])

lemma congAt_apply_of_restrict (ι : K →ₐ[Λ] K') {P Q : UntiltPoint Vp Λ K' tt} {P₁ Q₁ : UntiltPoint Vp Λ K tt}
    (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι P P₁) (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι Q Q₁) {ϖ : O} {x : K}
    (h : UnitBallCongruence.IsCongruentModAt ϖ P₁ Q₁ x) : UnitBallCongruence.IsCongruentModAt ϖ P Q (ι x) := by
  obtain ⟨ξ, dist, R, η, ker⟩ := P₁
  obtain ⟨ξ', dist', R', η', ker'⟩ := Q₁
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo] at hp hq
  obtain ⟨hξ, hR, hη⟩ := hp
  obtain ⟨hξ', hR', hη'⟩ := hq
  subst hξ hξ'
  obtain ⟨hx, hxq, hC⟩ := h
  dsimp only at hx hxq hC
  have hxP : ι x ∈ P.R := by rw [hR] at hx; exact hx
  have hxQ : ι x ∈ Q.R := by rw [hR'] at hxq; exact hxq
  have e1 := hη x hx hxP
  have e2 := hη' x hxq hxQ
  simp only [cast_eq] at e1 e2
  exact ⟨hxP, hxQ, fun wP wQ hwP hwQ => hC wP wQ (by rw [e1]; exact hwP) (by rw [e2]; exact hwQ)⟩

end
end TeichmullerCongruence

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mm : ℕ} {tt : Fin mm → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem exists_congAt_map_of_nearAt_sameGeomCenter (ι : K →ₐ[Λ] K') {P Q : UntiltPoint Vp Λ K' tt} {P₁ Q₁ : UntiltPoint Vp Λ K tt}
    (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι P P₁) (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι Q Q₁) {z : Subalgebra Λ K} {π₁ : IdealSheaf Λ K}
    (hs : HasSameGeometricCenter P₁ Q₁ z) (hn : NearAt π₁ z P₁ Q₁) :
    ∃ ϖ₁ : O, Vp.v ϖ₁ < 1 ∧ ∀ f ∈ z.map ι, UnitBallCongruence.IsCongruentModAt ϖ₁ P Q f := by
  obtain ⟨ϖ, hϖ, hC⟩ := TeichmullerCongruence.exists_congAt_of_nearAt hs.1.1 hs.2.1.1 hn
  refine ⟨ϖ, hϖ, fun f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
  exact TeichmullerCongruence.congAt_apply_of_restrict ι hp hq (hC g hg)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
