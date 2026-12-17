import Mathlib
import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzRegularity
import Desingularization.EquivalentForms.QuasiExcellenceFromCohenRings
import Together.FFinite.Statement

open AlgebraicGeometry CategoryTheory

universe u

namespace Together.FFinite

open Desingularization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DefiningEquationQuotient

theorem hasFFiniteResidueFieldAt_of_mem_affineOpen {p : ℕ} [Fact p.Prime] (X : Scheme.{u})
    (U : X.affineOpens) {x : X} (hx : x ∈ U.1) [CharP Γ(X, U.1) p]
    (hF : (frobenius Γ(X, U.1) p).Finite) : HasFFiniteResidueFieldAt X x := by
  intro q _ _
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  have : CharP (X.presheaf.stalk x) p := charP_of_ringHom (algebraMap Γ(X, U.1) (X.presheaf.stalk x))
  have hS : (frobenius (X.presheaf.stalk x) p).Finite :=
    frobenius_finite_of_isLocalization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl hF
  have : CharP (IsLocalRing.ResidueField (X.presheaf.stalk x)) p := charP_of_ringHom (IsLocalRing.residue _)
  have hK := frobenius_finite_residueField (X.presheaf.stalk x) hS
  obtain rfl : q = p :=
    CharP.eq (X.residueField x) ‹_› ‹CharP (IsLocalRing.ResidueField (X.presheaf.stalk x)) p›
  exact hK

theorem isQuasiExcellentOfFFiniteNoetherian : IsQuasiExcellentOfFFiniteNoetherian.{u} := by
  intro p _ X _ hX
  have key : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ FFiniteRing Γ(X, U.1) p := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨⟨V, hV⟩, hxV, hX ⟨V, hV⟩ ⟨x, hxV⟩⟩
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨U, hxU, ⟨_, hF⟩⟩ := key x
    have := IsLocallyNoetherian.component_noetherian U
    exact ⟨U, hxU, isQuasiExcellentRing_of_isQuasiExcellentCommRing
      (isQuasiExcellentCommRing_of_frobenius_finite hF)⟩
  · obtain ⟨U, hxU, ⟨_, hF⟩⟩ := key x
    exact hasFFiniteResidueFieldAt_of_mem_affineOpen X U hxU hF

theorem isQuasiExcellent_and_hasFFiniteResidueFieldAt_of_fFiniteNoetherian (X : Scheme.{u}) [IsNoetherian X]
    (hX : FFiniteNoetherian X) : IsQuasiExcellent X ∧ ∀ x : X, HasFFiniteResidueFieldAt X x := by
  obtain ⟨p, _, hX⟩ := hX
  exact isQuasiExcellentOfFFiniteNoetherian p X hX

end Together.FFinite
