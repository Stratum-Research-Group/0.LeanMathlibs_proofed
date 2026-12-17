import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FrobeniusLiftCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FrobeniusDeterminantCongruence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
universe u

theorem frobeniusMinorNormLe (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s' : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : FrobeniusMinorNormLe Λ p κ red s' t φ := by
  intro hB D _ O _ _ _ V N c jΛ bst b ξ F dF q s hC hD hj hdF hF hlt
  have hfr : ∀ G, teichmullerEval jΛ b (polynomialFrobeniusLift p φ N G) = WittVector.frobenius (teichmullerEval jΛ b G) := fun G =>
    (RingHom.congr_fun ((teichmullerLiftCommFrobeniusPolynomial hB O jΛ bst hj).2 N b) G).symm
  obtain ⟨dξ, hdξ⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FrobeniusTeichmuller.exists_frobenius_eq_pow_add_p_mul ξ
  let Nm : Matrix (Fin c) (Fin c) (WittVector p O) := Matrix.of fun a k =>
    Fin.cases (motive := fun _ => WittVector p O) (q k)
      (fun i => teichmullerEval jΛ b (derivativeRow D (F k) i)) (s a)
  let dd : Fin c → WittVector p O := fun a =>
    Fin.cases (motive := fun _ => WittVector p O) dξ (fun _ => 1) (s a)
  let Mp : Matrix (Fin c) (Fin c) (MvPolynomial (Fin N) Λ) := Matrix.of fun a k =>
    Fin.cases (motive := fun _ => MvPolynomial (Fin N) Λ) (dF k)
      (fun i => derivativeRow D (F k) i ^ p) (s a)
  have hent : ∀ a k, ((teichmullerEval jΛ b).mapMatrix Mp) a k - dd a * Nm a k ^ p ∈
      Ideal.span {(p : WittVector p O), ξ} := by
    intro a k
    rcases Fin.eq_zero_or_eq_succ (s a) with h0 | ⟨i, hi⟩
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, dd, Nm, Mp, h0,
        Fin.cases_zero]
      obtain ⟨yq, hyq⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FrobeniusTeichmuller.exists_frobenius_eq_pow_add_p_mul (q k)
      rw [mul_comm dξ]
      refine Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FrobeniusTeichmuller.sub_pow_mul_mem_span_of_frobenius_mul _ (q k) ξ yq dξ hyq hdξ ?_
      have := congrArg (teichmullerEval jΛ b) (hdF k)
      rw [map_mul, map_natCast, map_sub, hfr, map_pow, hF k] at this
      exact this
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, dd, Nm, Mp, hi,
        Fin.cases_succ, map_pow, one_mul, sub_self]
      exact Ideal.zero_mem _
  have hdet := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FrobeniusTeichmuller.det_sub_prod_mul_det_pow_mem_of_sub_mem _ (Ideal.subset_span (by simp)) Nm _ dd hent
  have eD : teichmullerEval jΛ b (frobeniusDerivativeMinor p D F dF s) =
      ((teichmullerEval jΛ b).mapMatrix Mp).det := RingHom.map_det _ _
  rw [← eD] at hdet
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hdet
  have hrel : teichmullerEval jΛ b (frobeniusDerivativeMinor p D F dF s) - (∏ a, dd a) * Nm.det ^ p -
      (p : WittVector p O) * x ∈ Ideal.span {ξ} :=
    Ideal.mem_span_singleton'.2 ⟨y, by linear_combination hxy⟩
  refine le_trans (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FrobeniusTeichmuller.untiltNorm_le_untiltRingNorm_pow_of_lt V hC ξ hD _ _ _ _ hrel hlt) (pow_le_pow_left₀ zero_le ?_ p)
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun s' : Fin c → Fin (e + m + N + 1) =>
    untiltRingNorm V ξ (Matrix.det (Matrix.of fun a k =>
      (fun k => gradientVector V ξ (teichmullerEval jΛ b) D (F k) (q k)) k (s' a)))) (Finset.mem_univ s))
  congr 1
  rw [RingHom.map_det]
  congr 1
  ext a k
  rcases Fin.eq_zero_or_eq_succ (s a) with h0 | ⟨i, hi⟩
  · simp [Nm, gradientVector, quotientDerivativeVector, h0]
  · simp [Nm, gradientVector, quotientDerivativeVector, hi]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
