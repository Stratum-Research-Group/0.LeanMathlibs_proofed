import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def IsFormalExpansionMap (C : StrictLogChart p n S) (j : S →+* WittVector p O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) :
    Prop :=
  (∀ s, MvPowerSeries.constantCoeff (J s) = j s) ∧
  ∀ i, J (C.coord i) = algebraMap (WittVector p O) _ (j (C.coord i)) +
    algebraMap (WittVector p O) _ (j (C.logFactor i)) * MvPowerSeries.X i
end

def LiftEquationIsDistinguished {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p))

def ExistsUniqueFormalExpansionMap (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n : ℕ) (S : Type w)
    [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O),
    (∃ J, IsFormalExpansionMap C j J) ∧ ∀ J J', IsFormalExpansionMap C j J → IsFormalExpansionMap C j J' → J = J'

def FormalExpansionEquationIsDistinguishedSeries {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C j τ₀ → IsFormalExpansionMap C j J → ∃ h, J (C.definingEquation p) = distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h

def BallPointIsLiftWithDistEqRadius {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    IsLift V C j τ₀ → IsFormalExpansionMap C j J → IsOpenUnitBallPoint V ε ψ →
      IsLift V C (ψ.toRingHom.comp J) τ₀ ∧ chartDistance V C j (ψ.toRingHom.comp J) = ballRadius V ε

def BallPointSurjective {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C j τ₀ → IsLift V C j' τ₀' → IsFormalExpansionMap C j J → IsNear V C j j' → chartDistance V C j j' < 1 →
    ∃ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ ∧ Ideal.span {ψ (J (C.definingEquation p))} = Ideal.span {j' (C.definingEquation p)} ∧
      ∀ s, j' s - ψ (J s) ∈ Ideal.span {j' (C.definingEquation p)}

def UntiltNormLeBoundaryValueMulDist {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O),
    IsLift V C j τ₀ → IsLift V C j' τ₀' → IsNear V C j j' → chartDistance V C j j' < 1 →
    untiltNorm V (j' (C.definingEquation p)) (j (C.definingEquation p)) ≤ V.v (∏ i, τ₀ i ^ C.α i) * chartDistance V C j j'

def DistIndependentOfLift {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (j j₂ j' j'₂ : S →+* WittVector p O) (τ₀ τ₂ τ₀' τ₂' : Fin n → O),
    IsLift V C j τ₀ → IsLift V C j₂ τ₂ → IsLift V C j' τ₀' → IsLift V C j'₂ τ₂' →
    (∀ s, j₂ s - j s ∈ Ideal.span {j (C.definingEquation p)}) →
    (∀ s, j'₂ s - j' s ∈ Ideal.span {j' (C.definingEquation p)}) →
    IsNear V C j j' → chartDistance V C j j' < 1 → chartDistance V C j₂ j'₂ = chartDistance V C j j'

def DistIsSymmetricUltrametric {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (j j' j'' : S →+* WittVector p O) (τ₀ τ₀' τ₀'' : Fin n → O),
    IsLift V C j τ₀ → IsLift V C j' τ₀' → IsLift V C j'' τ₀'' →
    IsNear V C j j' → IsNear V C j j'' → chartDistance V C j j' < 1 → chartDistance V C j j'' < 1 →
    chartDistance V C j' j = chartDistance V C j j' ∧ chartDistance V C j' j'' ≤ max (chartDistance V C j j') (chartDistance V C j j'')

def BallPointIsNear {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    IsFormalExpansionMap C j J → IsOpenUnitBallPoint V ε ψ → IsNear V C j (ψ.toRingHom.comp J)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
