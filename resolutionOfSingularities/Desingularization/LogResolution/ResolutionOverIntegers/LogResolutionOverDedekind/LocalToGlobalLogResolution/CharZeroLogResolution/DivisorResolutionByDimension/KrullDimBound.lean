import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace KrullDimBound

theorem exists_ringKrullDim_le_of_finiteType {k A : Type u} [Field k] [CommRing A] (f : k →+* A) (hf : f.FiniteType) :
    ∃ n : ℕ, ringKrullDim A ≤ (n : WithBot ℕ∞) := by
  let : Algebra k A := f.toAlgebra
  have hft : Algebra.FiniteType k A := hf
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  refine ⟨n, (ringKrullDim_le_of_surjective g.toRingHom hg).trans ?_⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem ringKrullDim_stalk_le_of_isAffineOpen {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim Γ(X, U) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    (X.presheaf.stalk x)]
  exact Ideal.height_le_ringKrullDim_of_isPrime

theorem exists_ringKrullDim_sections_le_of_isAffineOpen (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) : ∃ n : ℕ, ringKrullDim Γ(X, U) ≤ (n : WithBot ℕ∞) := by
  have h1 : (p.appLE ⊤ U le_top).hom.FiniteType := p.finiteType_appLE (isAffineOpen_top _) hU le_top
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).surjective
  exact exists_ringKrullDim_le_of_finiteType (k := k) _ (h1.comp h2)

end KrullDimBound

theorem boundedKrullDimOfFiniteType : BoundedKrullDimOfFiniteType.{u} := by
  intro k _ X p _ _
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hpt : ∀ x : X, ∃ (U : X.Opens) (n : ℕ), x ∈ U ∧
      ∀ y ∈ U, ringKrullDim (X.presheaf.stalk y) ≤ (n : WithBot ℕ∞) := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    obtain ⟨n, hn⟩ := KrullDimBound.exists_ringKrullDim_sections_le_of_isAffineOpen k X p hU
    exact ⟨U, n, hxU, fun y hy => (KrullDimBound.ringKrullDim_stalk_le_of_isAffineOpen hU y hy).trans hn⟩
  choose U n hxU hn using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨t.sup n, fun y => ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
  obtain ⟨hxt, hy⟩ := Set.mem_iUnion.mp hx
  refine (hn x y hy).trans ?_
  exact_mod_cast Finset.le_sup (f := n) hxt

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
