import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

def SpansByPMonomials (p : ℕ) {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) : Prop :=
  ∀ f : R, ∃ a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p

def IsDualDerivations {R : Type u} [CommRing R] {ι : Type} [DecidableEq ι] (t : ι → R) (d : ι → Derivation ℤ R R) : Prop :=
  ∀ i j, d i (t j) = if i = j then 1 else 0

def logMonomialSubmonoid {R : Type u} [CommRing R] {ι : Type} (t ν : ι → R) : Submonoid R :=
  Submonoid.closure ({u | IsUnit u} ∪ {x | ∃ j, ν j = t j ∧ x = t j})

variable (p : ℕ) [Fact p.Prime]

def ExistsDualDerivations : Prop := ∀ (R : Type u) [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R),
  IsPBasis p t → ∃ d, IsDualDerivations t d

def ExistsPointWithCoordinates : Prop := ∀ (R F : Type u) [CommRing R] [CharP R p] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p]
  {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R), IsPBasis p t → ∀ P : R →+* F, (∀ f, ‖P f‖ ≤ 1) →
  ∀ (s : ι → F) (δ : ℝ), 0 ≤ δ → δ < 1 → (∀ i, ‖s i - P (t i)‖ ≤ δ) →
  ∃ σ : R →+* F, (∀ i, σ (t i) = s i) ∧ (∀ f, ‖σ f‖ ≤ 1) ∧ ∀ f, ‖σ f - P f‖ ≤ δ

def NormSubLeOfCoordinates : Prop := ∀ (R F : Type u) [CommRing R] [CharP R p] [NormedField F] [IsUltrametricDist F] [CharP F p]
  {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R), SpansByPMonomials p t → ∀ P Q : R →+* F, (∀ f, ‖P f‖ ≤ 1) → (∀ f, ‖Q f‖ ≤ 1) →
  ∀ θ ε : ℝ, θ < 1 → 0 ≤ ε → (∀ f, ‖Q f - P f‖ ≤ θ) → (∀ i, ‖Q (t i) - P (t i)‖ ≤ ε) → ∀ f, ‖Q f - P f‖ ≤ ε

def ExistsLiftInBall : Prop := ∀ (R R' F : Type u) [CommRing R] [CharP R p] [CommRing R'] [CharP R' p] [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [CharP F p] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (φ : R →+* R') (t ν : ι → R) (t' ν' : ι' → R') (e : ι ≃ ι') (d' : ι' → Derivation ℤ R' R') (A : Matrix ι ι R'),
  SpansByPMonomials p t → IsPBasis p t' → IsDualDerivations t' d' →
  (∀ i, ν i = 1 ∨ (ν i = t i ∧ φ (t i) ∈ logMonomialSubmonoid t' ν')) →
  (∀ i j, φ (ν i) * A i j = ν' (e j) * d' (e j) (φ (t i))) →
  ∀ (P : R' →+* F) (Q : R →+* F) (θ δ : ℝ), (∀ f, ‖P f‖ ≤ 1) → (∀ f, ‖Q f‖ ≤ 1) → (∀ i, P (φ (ν i)) ≠ 0) →
  θ < 1 → (∀ f, ‖Q f - P (φ f)‖ ≤ θ) → 0 ≤ δ → (∀ i, ‖Q (t i) - P (φ (t i))‖ ≤ δ * ‖P (φ (ν i))‖) →
  δ < ‖P A.det‖ ^ 2 →
  ∃ Q' : R' →+* F, Q'.comp φ = Q ∧ (∀ f, ‖Q' f‖ ≤ 1) ∧ (∀ f, ‖Q' f - P f‖ * ‖P A.det‖ ≤ δ) ∧
    ∀ j, ‖Q' (t' j) - P (t' j)‖ * ‖P A.det‖ ≤ δ * ‖P (ν' j)‖

end Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
