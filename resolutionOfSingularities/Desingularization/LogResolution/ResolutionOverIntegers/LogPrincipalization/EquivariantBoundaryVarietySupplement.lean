import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefsSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVarietySupplement
open AlgebraicGeometry CategoryTheory

section

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.existsEquivariantBoundaryVariety_of_prime (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsEquivariantBoundaryVariety.{u} p := by
  intro K _ _ _ X π hvar hI hp hreg
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety.mk X _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.trivialGrading π hvar ?_ hI ?_ ?_ p Fact.out (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.notIsUnitAndNeZeroInLocalization.{u} p).1 hp ?_, rfl, rfl⟩
  · intro R hR
    obtain ⟨A, hA, hRA, hAX⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.exists_isNormalAffineChart_mem_spec_subset hvar hR
    exact ⟨A, hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.trivialGrading_isHomogeneous A, hRA, hAX⟩
  · intro A hA _ hsub
    obtain ⟨S0, -, hSA, -, hJ⟩ := hI A hA hsub
    exact ⟨S0, hSA, fun _ _ => ⟨0, Submodule.mem_top⟩, hJ⟩
  · intro R hR h1
    have := hreg R hR h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.isLogRegular_of_one_mem π R h1
  · intro R hR
    obtain ⟨A, hA, hRA, hAX⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.exists_isNormalAffineChart_mem_spec_subset hvar hR
    obtain ⟨S0, -, hSA, -, hJ⟩ := hI A hA hAX
    exact ⟨A, hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.trivialGrading_isHomogeneous A, hRA, hAX, S0, hSA, fun _ _ => Submodule.mem_top, hJ⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVarietySupplement
