import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

def IsBaseRingOrFinitePBasisField (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] : Prop :=
  (∃ (_ : IsLocalRing k) (κ : Type u) (_ : Field κ) (_ : CharP κ p) (red : k →+* κ) (e m : ℕ) (s : Fin e → k)
      (t : Fin m → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) ∨
    (IsField k ∧ (p : k) = 0 ∧ ∃ (e : ℕ) (s : Fin e → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p s)

def NonUnitsMemBoundaryIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) : Prop :=
  ∀ R ∈ F.X, ∀ a : k, ¬ IsUnit a → algebraMap k K a ∈ F.π R

def ExistsZariskiChartWithBaseLift (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    (p : K) ≠ 0 → F.IsBlowupModel W → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U, R ∈ spec c.A ∧
      ∃ f : Λ →+* c.S, ∀ a : Λ, Ideal.Quotient.mk _ (f a) = c.fch.ι (algebraMap Λ c.A a)

def ExistsLogLiftRefiningChartOfGZero (kb : Type u) [CommRing kb] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra kb K] (j : ℕ) (F : EquivariantBoundaryVariety kb K j) (U U' : PointSpace kb K)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U') (R R' : Subalgebra kb K),
    c.C.g = 0 → c'.C.g = 0 →
    R ∈ spec c.A → R' ∈ spec c'.A → R ≤ R' → (∀ x ∈ R, x ∈ R' → (IsUnitIn R' x → IsUnitIn R x)) →
    c.A ≤ R' → (1 : K) ∉ pullback F.X F.π R' →
    (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K) ^ a l) * w) →
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U') (L : LogLift F.p c.C c''.C) (hle : c.A ≤ c''.A),
      c''.C.g = 0 ∧ R' ∈ spec c''.A ∧ (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι (Subalgebra.inclusion hle a)) ∧
      ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
        (∀ i, c''.C.α i = c'.C.α (finCongr h i)) ∧
        ∀ i, ((c''.xA i : c''.A) : K) = ((c'.xA (finCongr h i) : c'.A) : K)

def ExistsZariskiChartWithRegularLogCoords (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W U : PointSpace k K) (R : Subalgebra k K)
    [Fact F.p.Prime], IsBaseRingOrFinitePBasisField F.p k → ((F.p : K) ≠ 0 ∨ (F.p : k) = 0) → NonUnitsMemBoundaryIdeal F →
    F.IsBlowupModel W → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U, R ∈ spec c.A ∧ (∃ f : k →+* c.S, ∀ a : k, Ideal.Quotient.mk _ (f a) = c.fch.ι (algebraMap k c.A a)) ∧
      ((F.p : K) = 0 → c.C.g = 0) ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.xA l : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩)

def ExistsZariskiChartWithRegularLogCoordsOfFaithful (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W U : PointSpace k K) (R : Subalgebra k K)
    [Fact F.p.Prime], IsBaseRingOrFinitePBasisField F.p k → ((F.p : K) ≠ 0 ∨ (F.p : k) = 0) → NonUnitsMemBoundaryIdeal F →
    F.IsBlowupModel W → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U, R ∈ spec c.A ∧
      ((F.p : K) ≠ 0 → ∃ f : k →+* c.S, ∀ a : k, Ideal.Quotient.mk _ (f a) = c.fch.ι (algebraMap k c.A a)) ∧
      ((F.p : K) = 0 → c.C.g = 0) ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.xA l : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
