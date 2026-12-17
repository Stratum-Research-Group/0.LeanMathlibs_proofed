import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

namespace BlowupBirational

theorem support_ne_univ_of_ne_bot {X : Scheme.{u}} [IsReduced X] {J : X.IdealSheafData} (hJ : J ≠ ⊥) :
    (J.support : Set X) ≠ Set.univ := by
  intro h
  apply hJ
  rw [← Scheme.IdealSheafData.support_eq_top_iff]
  ext x
  simp [h]

end BlowupBirational

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupBirational in
theorem blowupIntegralProperBirational : BlowupIntegralProperBirational.{u} := by
  intro X X' _ _ b J hb hJ
  have hne := support_ne_univ_of_ne_bot hJ
  have hint := (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X X' b J hb hne).1
  have : LocallyOfFiniteType b := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  refine ⟨hint, LocallyOfFiniteType.isLocallyNoetherian b, Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb,
    J.support.compl, ?_, Desingularization.Blowup.blowupIsIsoOffCenter X X' b J hb⟩
  by_contra hc
  apply hne
  rw [Set.not_nonempty_iff_eq_empty] at hc
  ext x
  simp only [Set.mem_univ, iff_true]
  by_contra hx
  have : x ∈ ((J.support.compl : X.Opens) : Set X) := hx
  rw [hc] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
