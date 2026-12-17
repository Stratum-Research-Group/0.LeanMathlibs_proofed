import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization (IsJacobianElement ChartPairWithLogLiftExists JacobianIdealWithNormExists)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianElements

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O)

theorem untiltNorm_le_one (ξ x : WittVector p O) : (untiltNorm Vp ξ x : ℝ) ≤ 1 := by
  have : untiltNorm Vp ξ x ≤ 1 := by
    unfold untiltNorm
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨1, ?_, Vp.v.map_one⟩
    show x ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O))
    rw [Ideal.mem_span_pair]
    exact ⟨x, 0, by simp⟩
  exact_mod_cast this

theorem exists_isJacobianElement {π : IdealSheaf Λ K} {V W : PointSpace Λ K} (c : ZariskiChart p π V) (c' : ZariskiChart p π W) (h : c.n = c'.n)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) : ∃ D, IsJacobianElement Vp c c' h L D := by
  rcases c with ⟨n, S, C, A, chart, sub, xA, fch, hx, pi⟩
  rcases c' with ⟨n', S', C', A', chart', sub', xA', fch', hx', pi'⟩
  simp only at h L ⊢
  subst h
  obtain ⟨D, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.jacobianDetIsIntrinsic (V := Vp) (n := n) (S := S) S' C C' L
  exact ⟨D, fun j' τ' J' E h1 h2 h3 h4 => hD j' τ' J' E h1 h2 h3 h4⟩

end
end JacobianElements

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem jacobianIsInvertibleMonomialIdeal_of_chartPair (hB : FrobeniusLiftBase Λ p κ red s t φ) (g1 : ChartPairWithLogLiftExists Vp κ red s t φ F) (g2 : JacobianIdealWithNormExists Vp κ red s t φ F) :
    StablePrincipalization.JacobianIsInvertibleMonomialIdeal Vp t F := by
  intro hAC V W hV hW hWV
  obtain ⟨Jc, hJc, hval⟩ := g2 hB hAC V W hV hW hWV
  have key : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ a, StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a → a = untiltIdealNorm W Jc P := by
    rintro P hP a ⟨c, c', h, L, j', τ', J', E, hA, hσ, hj, hJ, hE0, hE, rfl⟩
    obtain ⟨D, hD⟩ := JacobianElements.exists_isJacobianElement Vp c c' h L
    rw [hD j' τ' J' E hj.2.1 hJ hE0 hE, hval P hP c c' h L D j' τ' hA hσ hD hj]
  refine ⟨⟨Jc, hJc, fun P hP => ?_⟩, fun P hP a b ha hb => (key P hP a ha).trans (key P hP b hb).symm,
    fun P _ a ha => ?_⟩
  · obtain ⟨c, c', h, L, j', τ', hA, hσ, hj⟩ := g1 hB hAC V W hV hW hWV P hP
    obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c'.n c'.S c'.C j').1
    obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C (j'.comp L.Φ)).1
    obtain ⟨-, E, hE0, hE, -⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial Vp c.n c.S c'.n c'.S c.C c'.C L j' τ' J' J hj.2.1 hJ' hJ
    obtain ⟨D, hD⟩ := JacobianElements.exists_isJacobianElement Vp c c' h L
    refine ⟨c, c', h, L, j', τ', J', E, hA, hσ, hj, hJ', hE0, hE, ?_⟩
    rw [hD j' τ' J' E hj.2.1 hJ' hE0 hE, hval P hP c c' h L D j' τ' hA hσ hD hj]
  · obtain ⟨c, c', h, L, j', τ', J', E, -, -, -, -, -, -, rfl⟩ := ha
    exact JacobianElements.untiltNorm_le_one Vp _ _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
