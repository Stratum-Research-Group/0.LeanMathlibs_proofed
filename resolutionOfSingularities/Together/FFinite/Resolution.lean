import Mathlib
import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteness
import Desingularization.EquivalentForms.QuasiExcellenceFromCohenRings
import Together.FFinite.Statement
import Together.FFinite.Schemes

open AlgebraicGeometry CategoryTheory

universe u

namespace Together.FFinite

open Desingularization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness

theorem resolutionOfFFinite : ResolutionOfFFinite.{u} := by
  intro h X _ hFF hRed
  obtain ⟨hQE, hres⟩ := isQuasiExcellent_and_hasFFiniteResidueFieldAt_of_fFiniteNoetherian X hFF
  exact h X hQE hRed fun x _ => hres x

theorem strictLogResolutionOfFFinite : StrictLogResolutionOfFFinite.{u} := by
  intro h X _ hFF hRed B hB hBi
  obtain ⟨hQE, hres⟩ := isQuasiExcellent_and_hasFFiniteResidueFieldAt_of_fFiniteNoetherian X hFF
  exact h X hQE hRed B hB hBi fun x _ => hres x

theorem logResolutionOfPairsOfFFinite : LogResolutionOfPairsOfFFinite.{u} := by
  intro h X _ hFF hRed Z hZ
  obtain ⟨hQE, hres⟩ := isQuasiExcellent_and_hasFFiniteResidueFieldAt_of_fFiniteNoetherian X hFF
  exact h X hQE hRed Z hZ fun x _ => hres x

theorem principalizationOfFFinite : PrincipalizationOfFFinite.{u} := by
  intro h X _ hFF hRed I
  obtain ⟨hQE, hres⟩ := isQuasiExcellent_and_hasFFiniteResidueFieldAt_of_fFiniteNoetherian X hFF
  exact h X hQE hRed hres I

theorem localUniformizationOfFFinite : LocalUniformizationOfFFinite.{u} := by
  intro h X _ _ hFF V x hV
  obtain ⟨hQE, hres⟩ := isQuasiExcellent_and_hasFFiniteResidueFieldAt_of_fFiniteNoetherian X hFF
  exact h X hQE (fun y _ => hres y) V x hV

theorem logResolutionOverFFiniteRing : LogResolutionOverFFiniteRing.{u} := by
  intro h R _ _ p _ _ hF
  refine h R (isQuasiExcellentRing_of_isQuasiExcellentCommRing
    (isQuasiExcellentCommRing_of_frobenius_finite hF)) fun x => ?_
  let e : Γ(Spec (CommRingCat.of R), ⊤) ≃+* R :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  have : Nontrivial Γ(Spec (CommRingCat.of R), ⊤) := e.symm.injective.nontrivial
  have : CharP Γ(Spec (CommRingCat.of R), ⊤) p := charP_of_ringHom e.symm.toRingHom
  have hF' : (frobenius Γ(Spec (CommRingCat.of R), ⊤) p).Finite := by
    have hc : frobenius Γ(Spec (CommRingCat.of R), ⊤) p =
        (e.symm.toRingHom.comp (frobenius R p)).comp e.toRingHom := by
      ext a
      simp [frobenius_def]
    rw [hc]
    exact ((RingHom.Finite.of_surjective _ e.symm.surjective).comp hF).comp
      (RingHom.Finite.of_surjective _ e.surjective)
  exact hasFFiniteResidueFieldAt_of_mem_affineOpen _ ⟨⊤, isAffineOpen_top _⟩
    (TopologicalSpace.Opens.mem_top x) hF'

end Together.FFinite
