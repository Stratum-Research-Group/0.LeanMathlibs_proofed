import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartOfLocalization.ChartOfLocalization

section

universe w

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartOfLocalization.essFiniteType_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.EssFiniteType) (hg : g.EssFiniteType) :
    (g.comp f).EssFiniteType := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra R T := (g.comp f).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType R S := hf
  haveI : Algebra.EssFiniteType S T := hg
  exact Algebra.EssFiniteType.comp R S T

end

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartOfLocalization.ChartOfLocalization
