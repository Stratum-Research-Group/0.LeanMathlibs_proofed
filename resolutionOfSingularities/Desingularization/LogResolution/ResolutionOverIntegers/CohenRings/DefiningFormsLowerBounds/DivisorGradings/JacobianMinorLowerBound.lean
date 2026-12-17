import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.TeichmullerLift
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable abbrev teichmullerEval {Λ : Type u} [CommRing Λ] {N : ℕ} (jΛ : Λ →+* WittVector p O) (b : Fin N → O) :
    MvPolynomial (Fin N) Λ →+* WittVector p O :=
  teichmullerEvalHom jΛ b

noncomputable abbrev gradientVector (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {Λ : Type u} [CommRing Λ] {n N : ℕ}
    (jY : MvPolynomial (Fin N) Λ →+* WittVector p O) (D : Fin n → Derivation ℤ Λ Λ) (F : MvPolynomial (Fin N) Λ)
    (q : WittVector p O) : Fin (n + N + 1) → UntiltRing V ξ :=
  quotientDerivativeVector V ξ jY D F q

noncomputable def wedgeNorm (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {n m : ℕ} (v : Fin m → Fin n → UntiltRing V ξ) : NNReal :=
  Finset.univ.sup fun s : Fin m → Fin n => untiltRingNorm V ξ (Matrix.det (Matrix.of fun a b => v b (s a)))

noncomputable def cotangentClass (V : PerfectCompleteValuation p O) {n : ℕ} (Φ g : MvPowerSeries (Fin n) (WittVector p O)) (q' : WittVector p O) :
    Fin n → UntiltRing V (MvPowerSeries.constantCoeff Φ) :=
  fun k => Ideal.Quotient.mk _ (MvPowerSeries.coeff (Finsupp.single k 1)
    (g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) q' * Φ))

noncomputable def cotangentMatrix (V : PerfectCompleteValuation p O) {n N m : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin N → MvPowerSeries (Fin n) (WittVector p O)) (qE : Fin N → WittVector p O)
    (Tt : Fin m → MvPowerSeries (Fin n) (WittVector p O)) (qT : Fin m → WittVector p O) :
    Matrix (Fin n) (Fin (N + 1 + m)) (UntiltRing V (MvPowerSeries.constantCoeff Φ)) :=
  Matrix.of fun k a => (Fin.append
    (Fin.cons (α := fun _ => Fin n → UntiltRing V (MvPowerSeries.constantCoeff Φ))
      (fun k => Ideal.Quotient.mk _ (-(MvPowerSeries.coeff (Finsupp.single k 1) Φ))) (fun i => cotangentClass V Φ (E i) (qE i)))
    (fun l => cotangentClass V Φ (Tt l) (qT l))) a k

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianMinorNormLe : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (N c : ℕ) (jΛ : Λ →+* WittVector p O)
    (b : Fin N → O) (ξ : WittVector p O) (F : Fin c → MvPolynomial (Fin N) Λ) (q : Fin c → WittVector p O)
    (sel : Fin c → Fin (e + m + N)),
    UntiltFieldIsValued V → IsDistinguished V ξ →
    untiltNorm V ξ (teichmullerEval jΛ b (jacobianMinor D F sel)) ≤ wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ b) D (F k) (q k))

def FrobeniusMinorNormLe : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (N c : ℕ) (jΛ : Λ →+* WittVector p O)
    (bst : Fin (e + m) → O) (b : Fin N → O) (ξ : WittVector p O) (F dF : Fin c → MvPolynomial (Fin N) Λ)
    (q : Fin c → WittVector p O) (sel : Fin c → Fin (e + m + N + 1)),
    UntiltFieldIsValued V → IsDistinguished V ξ →
    (∀ i, jΛ (Fin.append s t i) = WittVector.teichmuller p (bst i)) →
    (∀ k, (p : MvPolynomial (Fin N) Λ) * dF k = polynomialFrobeniusLift p φ N (F k) - F k ^ p) →
    (∀ k, teichmullerEval jΛ b (F k) = q k * ξ) →
    untiltNorm V ξ (p : WittVector p O) < untiltNorm V ξ (teichmullerEval jΛ b (frobeniusDerivativeMinor p D F dF sel)) →
    untiltNorm V ξ (teichmullerEval jΛ b (frobeniusDerivativeMinor p D F dF sel)) ≤
      wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ b) D (F k) (q k)) ^ p

def PointwiseLinearPartLowerBound : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (n N m' c j : ℕ) (hj : j < c)
    (Φ : MvPowerSeries (Fin n) (WittVector p O)) (jΛ : Λ →+* WittVector p O) (b : Fin (e + m + N) → O)
    (J : MvPolynomial (Fin N) Λ →+* MvPowerSeries (Fin n) (WittVector p O)) (qE : Fin (e + m + N) → WittVector p O)
    (bT : Fin m' → O) (Tt : Fin m' → MvPowerSeries (Fin n) (WittVector p O)) (qT : Fin m' → WittVector p O)
    (F : Fin c → MvPolynomial (Fin N) Λ) (qF : Fin c → WittVector p O)
    (g : MvPowerSeries (Fin n) (WittVector p O)) (qg : WittVector p O)
    (ψ : Matrix (Fin (e + m + N + 1 + m')) (Fin n) (UntiltRing V (MvPowerSeries.constantCoeff Φ)))
    (cc : UntiltRing V (MvPowerSeries.constantCoeff Φ)),
    UntiltFieldIsValued V → IsDistinguished V (MvPowerSeries.constantCoeff Φ) → n + j = e + m + N + 1 + m' →
    (∀ i, jΛ (Fin.append s t i) = WittVector.teichmuller p (b (Fin.castAdd N i))) →
    (∀ i, MvPowerSeries.constantCoeff (J (polynomialCoordinates s t N i)) =
      WittVector.teichmuller p (b i) + qE i * MvPowerSeries.constantCoeff Φ) →
    (∀ a : Λ, J (MvPolynomial.C a) - MvPowerSeries.C (jΛ a) - ∑ i : Fin (e + m), MvPowerSeries.C (jΛ (D i a)) *
      (J (polynomialCoordinates s t N (Fin.castAdd N i)) - MvPowerSeries.C (jΛ (Fin.append s t i))) ∈
      Ideal.span {MvPowerSeries.C (MvPowerSeries.constantCoeff Φ)} ⊔
        Ideal.span (Set.range fun i : Fin (e + m) =>
          J (polynomialCoordinates s t N (Fin.castAdd N i)) - MvPowerSeries.C (jΛ (Fin.append s t i))) ^ 2) →
    (∀ l, MvPowerSeries.constantCoeff (Tt l) = WittVector.teichmuller p (bT l) + qT l * MvPowerSeries.constantCoeff Φ) →
    (∀ k, teichmullerEval jΛ (fun i => b (Fin.natAdd (e + m) i)) (F k) = qF k * MvPowerSeries.constantCoeff Φ) →
    (∀ k : Fin c, k.val < j → J (F k) ∈ Ideal.span {Φ}) →
    g - J (F ⟨j, hj⟩) ∈ Ideal.span {Φ} →
    MvPowerSeries.constantCoeff g = qg * MvPowerSeries.constantCoeff Φ →
    cotangentMatrix V Φ (fun i => J (polynomialCoordinates s t N i)) qE Tt qT * ψ =
      cc • (1 : Matrix (Fin n) (Fin n) (UntiltRing V (MvPowerSeries.constantCoeff Φ))) → cc ≠ 0 →
    untiltRingNorm V (MvPowerSeries.constantCoeff Φ) cc * wedgeNorm V (MvPowerSeries.constantCoeff Φ)
      (fun k : Fin (j + 1) => gradientVector V (MvPowerSeries.constantCoeff Φ) (teichmullerEval jΛ (fun i => b (Fin.natAdd (e + m) i))) D
        (F (Fin.castLE hj k)) (qF (Fin.castLE hj k))) ≤
      linearPartNorm V (MvPowerSeries.constantCoeff Φ) (g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) qg * Φ)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
