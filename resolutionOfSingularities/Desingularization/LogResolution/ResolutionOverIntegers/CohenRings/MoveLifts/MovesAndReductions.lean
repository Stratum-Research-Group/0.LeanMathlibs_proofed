import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def IsAdmissible (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ₀ ξ : Fin n → O) : Prop := ∀ i ∈ C.xs, V.v (ξ i) = V.v (τ₀ i)

noncomputable def admissibleMonomial (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (ξ : Fin n → O) : O := ∏ i, ξ i ^ C.α i

def ReductionEq (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O) (ϖ : O) : Prop :=
  (∀ s, WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s) ∈ Ideal.span {ϖ}) ∧
  ∀ i ∈ C.xs, WittVector.constantCoeff (j' (C.coord i)) - WittVector.constantCoeff (j (C.coord i)) ∈
    Ideal.span {ϖ * WittVector.constantCoeff (j (C.coord i))}

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

def IsMoveLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (j : SB →+* WittVector p O) (β : Fin nB → O)
    (j' : SB →+* WittVector p O) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB j j' ∧
    ∀ i, j' (CB.coord i) = j (CB.coord i) + j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i)

def IsSimilar (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) {l : ℕ} (j₁ j₂ : SB →+* WittVector p O)
    (g₁ g₂ : Fin l → WittVector p O) (π₁ : ℝ≥0) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB j₁ j₂ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₁ j₂ ≤ π₁ ^ (N + 1) ∧
    ∀ a, untiltNorm V (j₂ (CB.definingEquation p)) (g₂ a - g₁ a) ≤ π₁ * untiltNorm V (j₂ (CB.definingEquation p)) (g₁ a)
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def NearIffReductionEq (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' ξ : Fin n → O) (ϖ : O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀' → IsAdmissible V C τ₀ ξ →
    V.v (∏ i, τ₀ i ^ C.α i) ≤ V.v ϖ → V.v ϖ < 1 →
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' ≤ V.v ϖ) ↔ (IsAdmissible V C τ₀' ξ ∧ ReductionEq C j j' ϖ))

def ReductionEqTorusTwistInvariantOfIsLift (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : ℕ) (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart C J)
    (c : Fin J → Oˣ) (j j' jc jc' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O) (ϖ : O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀' →
    (∀ (u : Fin J → ℤ) (s : S), s ∈ 𝒢.𝒜 u →
      jc s = WittVector.teichmuller p ((∏ k, c k ^ u k : Oˣ) : O) * j s ∧
      jc' s = WittVector.teichmuller p ((∏ k, c k ^ u k : Oˣ) : O) * j' s) →
    (ReductionEq C j j' ϖ ↔ ReductionEq C jc jc' ϖ)

def MoveLiftExists (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (j : SB →+* WittVector p O) (τ β : Fin nB → O),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ → (∀ i, V.v (β i) ≤ 1) →
    ∃ j', IsMoveLift V CB N j β j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j' τ ∧ IsDistinguished V (j' (CB.definingEquation p)) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB j j' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j j' = V.v (∏ i, τ i ^ CB.α i) ^ N * Finset.univ.sup (fun i => V.v (β i)) ∧
      ∀ s, j' s - j s ∈ Ideal.span {j (∏ l, CB.coord l ^ (N * CB.α l))}

def MoveIndependentOfLiftAndModulus (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) {l : ℕ} (j j₂ jβ jβ₂ : SB →+* WittVector p O)
    (τ τ₂ β β₂ : Fin nB → O) (ϖ : O) (g : Fin l → WittVector p O),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂ → (∀ s, j₂ s - j s ∈ Ideal.span {j (CB.definingEquation p)}) →
    (∀ i, V.v (β i) ≤ 1) → (∀ i, β₂ i - β i ∈ Ideal.span {ϖ}) → V.v ϖ = V.v (∏ i, τ i ^ CB.α i) →
    IsMoveLift V CB N j β jβ → IsMoveLift V CB N j₂ β₂ jβ₂ →
    IsDistinguished V (jβ (CB.definingEquation p)) → IsDistinguished V (jβ₂ (CB.definingEquation p)) →
    IsSimilar V CB N jβ jβ₂ g g (V.v (∏ i, τ i ^ CB.α i))

def MoveLiftAdditive (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) {l : ℕ} (j j₁ j₂ j₃ : SB →+* WittVector p O)
    (τ β β' : Fin nB → O) (g : Fin l → WittVector p O),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ → (∀ i, V.v (β i) ≤ 1) → (∀ i, V.v (β' i) ≤ 1) →
    IsMoveLift V CB N j β j₁ → IsMoveLift V CB N j₁ β' j₂ → IsMoveLift V CB N j (β + β') j₃ →
    IsDistinguished V (j₁ (CB.definingEquation p)) → IsDistinguished V (j₂ (CB.definingEquation p)) → IsDistinguished V (j₃ (CB.definingEquation p)) →
    IsSimilar V CB N j₂ j₃ g g (V.v (∏ i, τ i ^ CB.α i))

def NearPointIsMove (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (j jQ : SB →+* WittVector p O) (τ τQ : Fin nB → O),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB jQ τQ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB j jQ →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j jQ < V.v (∏ i, τ i ^ CB.α i) ^ N →
    ∃ β : Fin nB → O, (∀ i, V.v (β i) < 1) ∧ ∃ j', IsMoveLift V CB N j β j' ∧
      ∀ s, j' s - jQ s ∈ Ideal.span {jQ (CB.definingEquation p)}
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
