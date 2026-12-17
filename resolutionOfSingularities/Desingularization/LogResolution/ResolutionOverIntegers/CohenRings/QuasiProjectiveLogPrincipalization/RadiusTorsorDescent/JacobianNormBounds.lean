import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConditionOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NormalizedBlowupSeparated
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartSeminormsAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupOpenSubspace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization (IsJacobianElement)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianNorm
section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem pow_mem_spanIn_of_le {R : Subalgebra Λ K} {S : Set K} {x : K} (hx : x ∈ R) {n M : ℕ} (hnM : n ≤ M)
    (hn : x ^ n ∈ spanIn R S) : x ^ M ∈ spanIn R S := by
  have e : x ^ M = x ^ (M - n) * x ^ n := by rw [← pow_add, Nat.sub_add_cancel hnM]
  rw [e]
  have := Submodule.smul_mem (Submodule.span R S) (⟨x ^ (M - n), pow_mem hx _⟩ : R) hn
  rwa [Subalgebra.smul_def] at this

theorem spanIn_idem (R : Subalgebra Λ K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem toFun_pow {L : Type u} [Field L] [Algebra Λ L] (w : LocalSeminorm Λ L) {x : L} (hx : x ∈ w.R) (n : ℕ) :
    w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem isJacobianNormAt_untiltNorm_of_isChartLift {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V W : PointSpace Λ K} (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W)
    (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S) (hA : c.A ≤ c'.A)
    (hσ : ∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) (hJ : IsJacobianElement Vp c c' h L D) (P : UntiltPoint Vp Λ K t)
    (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O) (hj : IsChartLift c' (AlgHom.id Λ K) P j' τ') :
    StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D)) := by
  obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c'.n c'.S c'.C j').1
  obtain ⟨J, hJ0⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C (j'.comp L.Φ)).1
  obtain ⟨-, E, hE0, hE, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial Vp c.n c.S c'.n c'.S c.C c'.C L j' τ' J' J hj.2.1 hJ' hJ0
  refine ⟨c, c', h, L, j', τ', J', E, hA, hσ, hj, hJ', hE0, hE, ?_⟩
  rw [hJ j' τ' J' E hj.2.1 hJ' hE0 hE]

end
end JacobianNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
