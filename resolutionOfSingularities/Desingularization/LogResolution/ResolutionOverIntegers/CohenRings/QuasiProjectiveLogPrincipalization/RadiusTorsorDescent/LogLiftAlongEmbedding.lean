import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.StableBlowupLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

def LogLiftAlongEmbeddingExists (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    (ι : K →ₐ[Λ] K') (j j' : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j') (p : ℕ) [Fact p.Prime] (U : PointSpace Λ K)
    (U' : PointSpace Λ K') (c : ZariskiChart p (pullback F.X F.π) U) (c' : ZariskiChart p (pullback F'.X F'.π) U') (R : Subalgebra Λ K)
    (R' : Subalgebra Λ K'),
    R ∈ spec c.A → R' ∈ spec c'.A → Dominates (R'.comap ι) R → (∀ a ∈ c.A, ι a ∈ R') →
    (1 : K') ∉ pullback F'.X F'.π R' → pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R) →
    (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K'), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K') ^ a l) * w) →
    ∃ (c'' : ZariskiChart p (pullback F'.X F'.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C), R' ∈ spec c''.A ∧
      (∀ a ∈ c.A, ι a ∈ c''.A) ∧
      ∀ (a : K) (ha : a ∈ c.A) (ha'' : ι a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨ι a, ha''⟩

def LogLiftAlongEmbeddingWithRefinementExists (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    (ι : K →ₐ[Λ] K') (j j' : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j') (p : ℕ) [Fact p.Prime] (U : PointSpace Λ K)
    (U' : PointSpace Λ K') (c : ZariskiChart p (pullback F.X F.π) U) (c' : ZariskiChart p (pullback F'.X F'.π) U') (R : Subalgebra Λ K)
    (R' : Subalgebra Λ K'),
    R ∈ spec c.A → R' ∈ spec c'.A → Dominates (R'.comap ι) R → (∀ a ∈ c.A, ι a ∈ R') →
    (1 : K') ∉ pullback F'.X F'.π R' → pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R) →
    (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K'), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K') ^ a l) * w) →
    ∃ (c'' : ZariskiChart p (pullback F'.X F'.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C)
      (Lr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C), R' ∈ spec c''.A ∧
      (∀ a ∈ c.A, ι a ∈ c''.A) ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : ι a ∈ c''.A) (s : c.S),
        Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨_, ha'⟩) ∧
      c'.A ≤ c''.A ∧ c'.n = c''.n ∧ ∀ (a : K') (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S),
        Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (Lr.Φ s) = c''.fch.ι ⟨a, ha'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
