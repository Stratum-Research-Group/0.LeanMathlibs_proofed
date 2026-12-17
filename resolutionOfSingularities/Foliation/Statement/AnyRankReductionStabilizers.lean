import Mathlib
import Foliation.Statement.AnyRankReduction

open AlgebraicGeometry CategoryTheory IsLocalRing Foliation.Statement RationalCharts Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.Statement

def BoundaryIdealsInvariant {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] {r : ℕ} (x : Fin r → B) : Prop :=
  ∀ (g : G) (j : Fin r), Ideal.span {g • x j} = Ideal.span {x j}

def ActsFreelyOffBoundary {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] {r : ℕ} (x : Fin r → B) : Prop :=
  ∀ (g : G) (p : Ideal B), p.IsMaximal → (∀ j, x j ∉ p) → (∀ b ∈ p, g • b ∈ p) → ∀ b : B, g • b = b

def IsFaithfulSemiringAction (B G : Type*) [CommRing B] [Group G] [MulSemiringAction G B] : Prop :=
  ∀ g : G, (∀ b : B, g • b = b) → g = 1

def HasReductionOverWithFreeAction {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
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
      (∀ i, Etale (e i)) ∧ (∀ w : W, ∃ i, w ∈ Set.range ⇑(e i)) ∧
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

def FoliationReductionAnyRankWithFreeAction : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f] [Smooth f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
  ∀ (Z : Set X) (hZ : IsClosed Z), Z ≠ Set.univ → (∀ x : X, x ∉ Z → IsFreeStronglyGoodStalk f F x) →
    HasReductionOverWithFreeAction f F Z hZ

def FoliationReductionAnyRankBadLocusWithFreeAction : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
    ∃ hB : IsClosed (badLocus f F), badLocus f F ≠ Set.univ ∧ HasReductionOverWithFreeAction f F (badLocus f F) hB

def FoliationReductionAnyRankSingularLocusWithFreeAction : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
    ∃ hS : IsClosed (singularLocus f F), singularLocus f F ≠ Set.univ ∧ HasReductionOverWithFreeAction f F (singularLocus f F) hS

theorem HasReductionOverWithFreeAction.hasReductionOver {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (Z : Set X) (hZ : IsClosed Z) (h : HasReductionOverWithFreeAction f F Z hZ) : HasReductionOver f F Z hZ := by
  obtain ⟨W, π, h1, h2, h3, ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, e, he, hcov, hch⟩ := h
  refine ⟨W, π, h1, h2, h3, ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, e, he, hcov, fun i => ?_⟩
  obtain ⟨hsm, hft, hφ, ιK, r, x, hgerm, hbd, hsnc, ha17, -, -, -, hbasis, hsg⟩ := hch i
  exact ⟨hsm, hft, hφ, ιK, r, x, hgerm, hbd, hsnc, ha17, hbasis, hsg⟩

theorem FoliationReductionAnyRankWithFreeAction.foliationReductionAnyRank (h : FoliationReductionAnyRankWithFreeAction.{u}) : FoliationReductionAnyRank.{u} :=
  fun k _ _ _ X f _ _ _ F hF Z hZ hne hGG => HasReductionOverWithFreeAction.hasReductionOver f F Z hZ (h k X f F hF Z hZ hne hGG)

theorem FoliationReductionAnyRankBadLocusWithFreeAction.foliationReductionAnyRankBadLocus (h : FoliationReductionAnyRankBadLocusWithFreeAction.{u}) : FoliationReductionAnyRankBadLocus.{u} := by
  intro k _ _ _ X f _ _ F hF
  obtain ⟨hB, hne, hr⟩ := h k X f F hF
  exact ⟨hB, hne, HasReductionOverWithFreeAction.hasReductionOver f F _ hB hr⟩

theorem FoliationReductionAnyRankSingularLocusWithFreeAction.foliationReductionAnyRankSingularLocus (h : FoliationReductionAnyRankSingularLocusWithFreeAction.{u}) : FoliationReductionAnyRankSingularLocus.{u} := by
  intro k _ _ _ X f _ _ F hF
  obtain ⟨hS, hne, hr⟩ := h k X f F hF
  exact ⟨hS, hne, HasReductionOverWithFreeAction.hasReductionOver f F _ hS hr⟩

section Clauses

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] {r : ℕ} (x : Fin r → B)

theorem BoundaryIdealsInvariant.chartSncCondition (h : BoundaryIdealsInvariant (G := G) x) (g : G) (j : Fin r) (p : Ideal B) (hp : p.IsMaximal) :
    ∃ s ∉ p, s * (g • x j) ∈ Ideal.span {x j} := by
  refine ⟨1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1), ?_⟩
  rw [one_mul, ← h g j]
  exact Ideal.mem_span_singleton_self _

theorem stabilizer_trivial_off_boundary (h5 : ActsFreelyOffBoundary (G := G) x) (hF : IsFaithfulSemiringAction B G) (g : G) (p : Ideal B) (hp : p.IsMaximal)
    (hx : ∀ j, x j ∉ p) (hg : ∀ b ∈ p, g • b ∈ p) : g = 1 :=
  hF g (h5 g p hp hx hg)

theorem ActsFreelyOffBoundary.at_primes [IsJacobsonRing B] (h5 : ActsFreelyOffBoundary (G := G) x) (g : G) (q : Ideal B) (hq : q.IsPrime)
    (hx : ∀ j, x j ∉ q) (hg : ∀ b : B, g • b - b ∈ q) : ∀ b : B, g • b = b := by
  have hprod : ∏ j, x j ∉ q := fun h => by
    obtain ⟨j, -, hj⟩ := (hq.prod_mem_iff).1 h
    exact hx j hj
  have hjac : q.jacobson = q := IsJacobsonRing.out inferInstance hq.isRadical
  have : ∃ p : Ideal B, p.IsMaximal ∧ q ≤ p ∧ ∏ j, x j ∉ p := by
    by_contra hcon
    push Not at hcon
    apply hprod
    rw [← hjac, Ideal.jacobson, Ideal.mem_sInf]
    rintro p ⟨hqp, hp⟩
    exact hcon p hp hqp
  obtain ⟨p, hp, hqp, hpx⟩ := this
  refine h5 g p hp (fun j hj => hpx ?_) (fun b hb => ?_)
  · exact Ideal.mem_of_dvd p (Finset.dvd_prod_of_mem x (Finset.mem_univ j)) hj
  · have := p.add_mem (hqp (hg b)) hb
    simpa using this

theorem stabilizerClauses_of_subsingleton [Subsingleton G] : BoundaryIdealsInvariant (G := G) x ∧ ActsFreelyOffBoundary (G := G) x ∧ IsFaithfulSemiringAction B G :=
  ⟨fun g j => by rw [Subsingleton.elim g 1, one_smul], fun g _ _ _ _ b => by rw [Subsingleton.elim g 1, one_smul],
    fun g _ => Subsingleton.elim g 1⟩

end Clauses


end Foliation.Statement
