import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.SpecPointsOfGerms
open AlgebraicGeometry CategoryTheory IsLocalRing Opposite

universe u

section

section
variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem (y : PrimeSpectrum Γ(X, U)) : hU.fromSpec y ∈ U := by
  have hr : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
  rw [hU.range_fromSpec] at hr
  exact hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isUnit_germ_fromSpec_iff (y : PrimeSpectrum Γ(X, U)) (a : Γ(X, U)) :
    IsUnit (X.presheaf.germ U (hU.fromSpec y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hU y) a) ↔ a ∉ y.asIdeal := by
  have hL := hU.isLocalization_stalk' y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hU y)
  exact @IsLocalization.AtPrime.isUnit_to_map_iff Γ(X, U) _ (X.presheaf.stalk (hU.fromSpec y)) _
    (TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hU y⟩) y.asIdeal _ hL a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_basicOpen_iff (y : PrimeSpectrum Γ(X, U)) (a : Γ(X, U)) :
    hU.fromSpec y ∈ X.basicOpen a ↔ a ∉ y.asIdeal := by
  rw [Scheme.mem_basicOpen _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hU y)]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isUnit_germ_fromSpec_iff hU y a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_support_iff (I : X.IdealSheafData) (y : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec y ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ y.asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hU y),
    Scheme.mem_zeroLocus_iff]
  constructor
  · intro h a ha
    by_contra hay
    exact h a ha ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_basicOpen_iff hU y a).2 hay)
  · intro h a ha hb
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_basicOpen_iff hU y a).1 hb (h ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_specializes_of_le {y y' : PrimeSpectrum Γ(X, U)} (h : y'.asIdeal ≤ y.asIdeal) :
    hU.fromSpec y' ⤳ hU.fromSpec y :=
  ((PrimeSpectrum.le_iff_specializes y' y).1 h).map hU.fromSpec.continuous

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.algebraMap_mem_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    {f : R} (hf : f ∈ nonZeroDivisors R) : algebraMap R S f ∈ nonZeroDivisors S :=
  IsLocalization.map_nonZeroDivisors_le M S ⟨f, hf, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.SpecPointsOfGerms
