import Desingularization.LogResolution.ThickLocalUniformization.BallLiftDefs
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

def xMonomial {S : Type u} [CommRing S] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S) (α : Fin r → ℕ) : S :=
  ∏ i, t (Sum.inl i) ^ α i

def IsUnitBallPointMovingY {S F : Type u} [CommRing S] [NormedField F] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S) (P σ : S →+* F) : Prop :=
  (∀ f, ‖σ f‖ ≤ 1) ∧ (∃ δ : ℝ, δ < 1 ∧ ∀ f, ‖σ f - P f‖ ≤ δ) ∧ (∀ i, σ (t (Sum.inl i)) = P (t (Sum.inl i))) ∧
    ∀ l, σ (t (Sum.inr (Sum.inr l))) = P (t (Sum.inr (Sum.inr l)))

structure AdaptedCoordinatePoint (p : ℕ) {S F : Type u} [CommRing S] [NormedField F] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S)
    (P : S →+* F) : Prop where
  pb : IsPBasis p t
  le : ∀ f, ‖P f‖ ≤ 1
  max : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range fun i : Fin r ⊕ Fin c => t (Sum.map id Sum.inl i))
  x_lt : ∀ i, ‖P (t (Sum.inl i))‖ < 1
  y_lt : ∀ j, ‖P (t (Sum.inr (Sum.inl j)))‖ < 1
  x_ne : ∀ i, P (t (Sum.inl i)) ≠ 0
  indep : Function.Injective fun α : Fin r → ℕ => ‖P (xMonomial t α)‖
  onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ b : F, ‖b‖ = ρ

def MemSpanMonomialsBoundedOnBall (p : ℕ) [Fact p.Prime] : Prop := ∀ (S F : Type u) [CommRing S] [CharP S p] [IsNoetherianRing S] [IsLocalRing S]
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S)
  (P : S →+* F), AdaptedCoordinatePoint p t P → ∀ g : S, ∃ E : Finset (Fin r → ℕ), (g ≠ 0 → E.Nonempty) ∧
    g ∈ Ideal.span (xMonomial t '' (E : Set (Fin r → ℕ))) ∧
    ∀ α ∈ E, ∀ θ : ℝ, θ < 1 → ∃ σ, IsUnitBallPointMovingY t P σ ∧ θ * ‖P (xMonomial t α)‖ ≤ ‖σ g‖

def MonomialNormsBoundedOnBall (p : ℕ) [Fact p.Prime] : Prop := ∀ (S F : Type u) [CommRing S] [CharP S p] [IsNoetherianRing S] [IsLocalRing S]
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S)
  (P : S →+* F), AdaptedCoordinatePoint p t P → ∀ g : S, ∃ E : Finset (Fin r → ℕ),
    g ∈ Ideal.span (xMonomial t '' (E : Set (Fin r → ℕ))) ∧
    (∀ C : ℝ, (∀ σ, IsUnitBallPointMovingY t P σ → ‖σ g‖ ≤ C) → ∀ α ∈ E, ‖P (xMonomial t α)‖ ≤ C) ∧
    (g ≠ 0 → (∀ σ, IsUnitBallPointMovingY t P σ → ‖σ g‖ ≤ ‖P g‖) →
      ∃ α ∈ E, ‖P g‖ = ‖P (xMonomial t α)‖ ∧ ∀ β ∈ E, ‖P (xMonomial t β)‖ ≤ ‖P (xMonomial t α)‖)

end Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall
