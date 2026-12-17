import Foliation.Curves.GlobalStep.HeightOneValuationExtension
import Foliation.Curves.GlobalStep.JoinInequalityHypotheses

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

theorem dvrExtendsToIntegralClosure : DvrExtendsToIntegralClosure.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ B hB E hE hdim ν hν
  obtain ⟨p, hp, rfl⟩ := hE
  have hIP := perfectBaseField_of_charZero' k
  have hl := Localizations.isLocalizationAtPrime_localizationAt hp (le_localizationAt B p)
  have hp1 : p.height = 1 := by
    letI : Algebra B (localizationAt B p) := (Subalgebra.inclusion (le_localizationAt B p)).toRingHom.toAlgebra
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAt B p)
    rw [hdim] at h1
    exact_mod_cast h1.symm
  obtain ⟨μ, n, hn, hres, hA'⟩ := exists_extension_heightOne_prime_normalisation (L := L) B hB p hp1 ν hν
  refine ⟨μ, n, hn, hres, fun A' hA'c => ?_⟩
  obtain ⟨-, P, hP, hP1, hmem, hμ⟩ := hA' A' hA'c
  refine ⟨P, hP, hP1, hmem, ?_⟩
  rw [localizationSet_eq_localizationAt hP]; exact hμ

end Foliation.Curves.GlobalStep
