import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsDistinguishedSubTeichmuller (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (π₀ : O) (x : WittVector p O), V.v π₀ < 1 →
    IsDistinguished V ((p : WittVector p O) - WittVector.teichmuller p π₀ * x)

def UntiltNormalForm (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ : WittVector p O, IsDistinguished V ξ → ∀ x : WittVector p O, ∃ (c : O) (w : WittVector p O),
    IsUnit w ∧ x - WittVector.teichmuller p c * w ∈ Ideal.span {ξ}

def ValLeOfTeichmullerMulUnitMem (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ : WittVector p O, IsDistinguished V ξ → ∀ (c d : O) (w : WittVector p O), IsUnit w →
    WittVector.teichmuller p c * w ∈
      Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) → V.v c ≤ V.v d

def UntiltNormIsValuation (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ : WittVector p O, IsDistinguished V ξ →
    (∀ c, untiltNorm V ξ (WittVector.teichmuller p c) = V.v c) ∧
    (∀ x y, untiltNorm V ξ (x * y) = untiltNorm V ξ x * untiltNorm V ξ y) ∧
    (∀ x y, untiltNorm V ξ (x + y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y)) ∧
    (∀ x c, untiltNorm V ξ x ≤ V.v c ↔
      x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) ∧
    (∀ x, untiltNorm V ξ x = 0 ↔ x ∈ Ideal.span {ξ}) ∧
    (∀ x, untiltNorm V ξ x ≤ 1) ∧
    (∀ x y, x - y ∈ Ideal.span {ξ} → untiltNorm V ξ x = untiltNorm V ξ y) ∧
    (∀ x y, untiltNorm V ξ x ≤ untiltNorm V ξ y → ∃ z, x - y * z ∈ Ideal.span {ξ}) ∧
    (∀ x, ∃ c, untiltNorm V ξ x = V.v c) ∧
    (∀ x, IsUnit x → untiltNorm V ξ x = 1) ∧
    untiltNorm V ξ (p : WittVector p O) < 1

def IsUnitOfDistinguishedDvd (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ ξ' c : WittVector p O, IsDistinguished V ξ → IsDistinguished V ξ' → ξ' = ξ * c → IsUnit c

def QuotSpanEquivUntiltQuot (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (ξ : WittVector p O) (a : O), IsDistinguished V ξ → untiltNorm V ξ (p : WittVector p O) ≤ V.v a →
    ∃ e : (O ⧸ Ideal.span {a}) ≃+*
        (WittVector p O ⧸ Ideal.span ({WittVector.teichmuller p a, ξ} : Set (WittVector p O))),
      ∀ b, e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (WittVector.teichmuller p b)

def UntiltNormSymmUltrametric (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ ξ' : WittVector p O, IsDistinguished V ξ → IsDistinguished V ξ' →
    untiltNorm V ξ' ξ = untiltNorm V ξ ξ' ∧
      ∀ g : WittVector p O, untiltNorm V ξ g ≤ max (untiltNorm V ξ' g) (untiltNorm V ξ' ξ)

def ExistsBallPoint (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ ε : Fin n → O, (∀ i, V.v (ε i) < 1) →
    ∃ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      IsOpenUnitBallPoint V ε ψ

def BallPointUnique (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (ε : Fin n → O)
    (ψ ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    IsOpenUnitBallPoint V ε ψ → IsOpenUnitBallPoint V ε ψ' → ψ = ψ'

def PolynomialGaussNormLeSup (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (g : MvPolynomial (Fin n) O) (a ρ : O),
    (∀ ε : Fin n → O, (∀ i, V.v (ε i) ≤ V.v ρ) → V.v (MvPolynomial.eval ε g) ≤ V.v a) →
    ∀ m : Fin n →₀ ℕ, V.v (g.coeff m) * V.v ρ ^ (m.sum fun _ k => k) ≤ V.v a

def WindowLemmaUnitBall (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (a : O), V.v π₀ < 1 → a ≠ 0 →
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) →
    f ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a), distinguishedPowerSeries π₀ h} :
      Set (MvPowerSeries (Fin n) (WittVector p O)))

def WindowLemmaOpenBall (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (a : O), V.v π₀ < 1 → a ≠ 0 →
    ρ ≠ 0 →
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < V.v ρ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) →
    rescaleByTeichmuller ρ f ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a),
      rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)} : Set (MvPowerSeries (Fin n) (WittVector p O)))

def UntiltDistLeMulRadius (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ ψ₀ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    V.v π₀ < 1 → IsOpenUnitBallPoint V ε ψ → IsOpenUnitBallPoint V 0 ψ₀ →
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ₀ (distinguishedPowerSeries π₀ h)) ≤ V.v π₀ * ballRadius V ε

def SchwarzLemma (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (r s : ℝ≥0), V.v π₀ < 1 → 0 < r →
    r ≤ 1 →
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < r → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ s) →
    ∀ (ε : Fin n → O)
      (ψ ψ₀ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ → IsOpenUnitBallPoint V 0 ψ₀ → ballRadius V ε < r →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) * r ≤
        max (untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ f) * r) (s * ballRadius V ε)

def SchwarzLemmaConstNorm (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (r : ℝ≥0) (c : O), V.v π₀ < 1 →
    0 < r → r ≤ 1 → c ≠ 0 →
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < r → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) = V.v c) →
    ∀ (ε : Fin n → O)
      (ψ ψ₀ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ → IsOpenUnitBallPoint V 0 ψ₀ → ballRadius V ε < r →
      ∃ b : O, V.v b = V.v c ∧
        untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f - WittVector.teichmuller p b) < V.v c ∧
        untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ f - WittVector.teichmuller p b) < V.v c

def SchwarzLemmaLinearTerm (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 →
    MvPowerSeries.constantCoeff f = 0 →
    (∀ s : ℝ≥0, (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ s) →
      ∀ ε ψ, IsOpenUnitBallPoint V ε ψ →
        untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤
          max (linearPartNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) f * ballRadius V ε)
            (s * ballRadius V ε ^ 2)) ∧
    (∀ r s : ℝ≥0, 0 < r → r ≤ 1 →
      (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < r → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ s) →
      linearPartNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) f * r ≤ s)

def WittIsAdicComplete (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ϖ : O, ϖ ≠ 0 → V.v ϖ < 1 →
    IsAdicComplete (Ideal.span {WittVector.teichmuller p ϖ}) (WittVector p O)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
