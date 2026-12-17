import Mathlib
import Foliation.Statement.AnyRankReductionOpenCharts

open AlgebraicGeometry CategoryTheory Foliation.Statement

universe u

namespace Foliation.AllRanks.Global.Assembly

def BoundaryBranchesNoSelfCrossing : Prop :=
  ∀ (k : Type u) [Field k] (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] (G : Type u) [Group G] [Finite G]
    [MulSemiringAction G B], Algebra.Smooth k B → Algebra.FiniteType k B →
  ∀ (r : ℕ) (x : Fin r → B), (∀ p : Ideal B, p.IsMaximal → IsSncAt x p) → BoundaryIdealsInvariant (G := G) x →
  ∀ (p P P' : Ideal B), p.IsMaximal → P ≤ p → P' ≤ p →
  ∀ j j' : Fin r, P ∈ (Ideal.span {x j}).minimalPrimes → P' ∈ (Ideal.span {x j'}).minimalPrimes →
    P.comap (FixedPoints.subring B G).subtype = P'.comap (FixedPoints.subring B G).subtype →
    P = P' ∧ j = j'

def BoundaryBranchesNoSelfCrossingOnScheme : Prop :=
  ∀ (k : Type u) [Field k] (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] (G : Type u) [Group G] [Finite G]
    [MulSemiringAction G B], Algebra.Smooth k B → Algebra.FiniteType k B →
  ∀ (W : Scheme.{u}) (e : Spec (.of (FixedPoints.subring B G)) ⟶ W), IsOpenImmersion e →
  ∀ (r : ℕ) (x : Fin r → B), (∀ p : Ideal B, p.IsMaximal → IsSncAt x p) → BoundaryIdealsInvariant (G := G) x →
  ∀ (p : Ideal B) (Q Q' : Spec (.of B)), p.IsMaximal → Q.asIdeal ≤ p → Q'.asIdeal ≤ p →
  ∀ j j' : Fin r, Q.asIdeal ∈ (Ideal.span {x j}).minimalPrimes → Q'.asIdeal ∈ (Ideal.span {x j'}).minimalPrimes →
    (Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ e) Q =
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ e) Q' →
    Q = Q' ∧ j = j'

def BoundaryLociSaturated : Prop :=
  ∀ (B : Type u) [CommRing B] (G : Type u) [Group G] [Finite G] [MulSemiringAction G B]
    (W : Scheme.{u}) (e : Spec (.of (FixedPoints.subring B G)) ⟶ W), IsOpenImmersion e →
  ∀ (r : ℕ) (x : Fin r → B), BoundaryIdealsInvariant (G := G) x →
  ∀ (Q Q' : Spec (.of B)),
    (Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ e) Q =
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ e) Q' →
    ∀ j, x j ∈ Q.asIdeal ↔ x j ∈ Q'.asIdeal


end Foliation.AllRanks.Global.Assembly
