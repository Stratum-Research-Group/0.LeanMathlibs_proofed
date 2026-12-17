import Mathlib
import Foliation.Statement.AnyRankReductionStabilizers

open AlgebraicGeometry CategoryTheory IsLocalRing Foliation.Statement RationalCharts Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.Statement

def HasReductionOverWithOpenCharts {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (Z : Set X) (hZ : IsClosed Z) : Prop :=
  letI := functionFieldAlgebra f
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  ∃ (W : Scheme.{u}) (π : W ⟶ X),
    IsProper π ∧ IsIso (π ∣_ U) ∧ Dense ((⇑π) ⁻¹' (U : Set X)) ∧
    ∃ (ι : Type u) (_ : Finite ι) (B : ι → Type u) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, IsDomain (B i))
      (_ : ∀ i, Algebra k (B i)) (G : ι → Type u) (_ : ∀ i, CommGroup (G i)) (_ : ∀ i, Finite (G i))
      (_ : ∀ i, MulSemiringAction (G i) (B i)) (_ : ∀ i, SMulCommClass (G i) k (B i))
      (e : ∀ i, Spec (.of (FixedPoints.subring (B i) (G i))) ⟶ W),
      (∀ i, Etale (e i)) ∧

      (∀ i, IsOpenImmersion (e i)) ∧
      (∀ w : W, ∃ i, w ∈ Set.range ⇑(e i)) ∧
      ∀ i, Algebra.Smooth k (B i) ∧ Algebra.FiniteType k (B i) ∧
        let φ : Spec (.of (B i)) ⟶ X :=
          Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i) (G i)).subtype) ≫ e i ≫ π
        φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (B i))) ∧
        letI := specFunctionFieldAlgebra (B i)
        letI := specFunctionFieldKAlgebra k (B i)
        ∃ (ιK : X.functionField →+* (Spec (.of (B i))).functionField) (r : ℕ) (x : Fin r → B i),

          (∀ (V : X.Opens) [Nonempty V] [Nonempty (φ ⁻¹ᵁ V)] (s : Γ(X, V)),
             ιK (X.germToFunctionField V s) = (Spec (.of (B i))).germToFunctionField (φ ⁻¹ᵁ V) (φ.app V s)) ∧

          (∀ q : Spec (.of (B i)), φ q ∈ Z ↔ ∃ j, x j ∈ q.asIdeal) ∧

          (∀ p : Ideal (B i), p.IsMaximal → IsSncAt x p) ∧

          (∀ (g : G i) (j : Fin r) (p : Ideal (B i)), p.IsMaximal → x j ∈ p → g • x j ∈ p →
             ∃ s ∉ p, s * (g • x j) ∈ Ideal.span {x j}) ∧

          BoundaryIdealsInvariant (G := G i) x ∧

          ActsFreelyOffBoundary (G := G i) x ∧

          IsFaithfulSemiringAction (B i) (G i) ∧

          Nonempty (Module.Basis (Fin (Module.finrank X.functionField F)) (B i) (logFoliationOnChart ιK F x)) ∧

          ∀ (p : Ideal (B i)) [p.IsMaximal], IsStronglyGood (localizeDerivationModule (logFoliationOnChart ιK F x) p)

def FoliationReductionAnyRankOpenCharts : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f] [Smooth f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
  ∀ (Z : Set X) (hZ : IsClosed Z), Z ≠ Set.univ → (∀ x : X, x ∉ Z → IsFreeStronglyGoodStalk f F x) →
    HasReductionOverWithOpenCharts f F Z hZ

def FoliationReductionAnyRankBadLocusOpenCharts : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
    ∃ hB : IsClosed (badLocus f F), badLocus f F ≠ Set.univ ∧ HasReductionOverWithOpenCharts f F (badLocus f F) hB

def FoliationReductionAnyRankSingularLocusOpenCharts : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
    ∃ hS : IsClosed (singularLocus f F), singularLocus f F ≠ Set.univ ∧ HasReductionOverWithOpenCharts f F (singularLocus f F) hS

theorem HasReductionOverWithOpenCharts.hasReductionOverWithFreeAction {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (Z : Set X) (hZ : IsClosed Z) (h : HasReductionOverWithOpenCharts f F Z hZ) : HasReductionOverWithFreeAction f F Z hZ := by
  obtain ⟨W, π, h1, h2, h3, ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, e, he, -, hcov, hch⟩ := h
  exact ⟨W, π, h1, h2, h3, ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, e, he, hcov, hch⟩

theorem FoliationReductionAnyRankOpenCharts.foliationReductionAnyRankWithFreeAction (h : FoliationReductionAnyRankOpenCharts.{u}) : FoliationReductionAnyRankWithFreeAction.{u} :=
  fun k _ _ _ X f _ _ _ F hF Z hZ hne hGG => HasReductionOverWithOpenCharts.hasReductionOverWithFreeAction f F Z hZ (h k X f F hF Z hZ hne hGG)

theorem FoliationReductionAnyRankBadLocusOpenCharts.foliationReductionAnyRankBadLocusWithFreeAction (h : FoliationReductionAnyRankBadLocusOpenCharts.{u}) : FoliationReductionAnyRankBadLocusWithFreeAction.{u} := by
  intro k _ _ _ X f _ _ F hF
  obtain ⟨hB, hne, hr⟩ := h k X f F hF
  exact ⟨hB, hne, HasReductionOverWithOpenCharts.hasReductionOverWithFreeAction f F _ hB hr⟩

theorem FoliationReductionAnyRankSingularLocusOpenCharts.foliationReductionAnyRankSingularLocusWithFreeAction (h : FoliationReductionAnyRankSingularLocusOpenCharts.{u}) : FoliationReductionAnyRankSingularLocusWithFreeAction.{u} := by
  intro k _ _ _ X f _ _ F hF
  obtain ⟨hS, hne, hr⟩ := h k X f F hF
  exact ⟨hS, hne, HasReductionOverWithOpenCharts.hasReductionOverWithFreeAction f F _ hS hr⟩

theorem FoliationReductionAnyRankOpenCharts.foliationReductionAnyRank (h : FoliationReductionAnyRankOpenCharts.{u}) : FoliationReductionAnyRank.{u} :=
  FoliationReductionAnyRankWithFreeAction.foliationReductionAnyRank (foliationReductionAnyRankWithFreeAction h)


end Foliation.Statement
