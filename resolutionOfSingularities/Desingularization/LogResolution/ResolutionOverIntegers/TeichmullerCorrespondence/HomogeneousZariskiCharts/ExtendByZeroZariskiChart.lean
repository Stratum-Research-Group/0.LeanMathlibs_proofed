import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradingExtendByZero
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinedLocalizationCoaction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent AddMonoidAlgebra

section
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {S : Type*} [CommRing S] (𝒜 : Γ → AddSubgroup S) [GradedRing 𝒜]

theorem coeff_gradedCoaction (s : S) (l : Γ) : (ExistsZariskiChartOnPolynomialExtension.gradedCoaction 𝒜 s).coeff l = (DirectSum.decompose 𝒜 s l : S) := by
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun s => (ExistsZariskiChartOnPolynomialExtension.gradedCoaction 𝒜 s).coeff l =
    (DirectSum.decompose 𝒜 s l : S)) (by simp) ?_ ?_ s
  · intro i a
    rw [ExistsZariskiChartOnPolynomialExtension.gradedCoaction_of_mem a.2, DirectSum.decompose_coe, coeff_single, Finsupp.single_apply]
    by_cases h : i = l
    · subst h; simp
    · rw [if_neg h]; simp [DirectSum.of_apply, h]
  · intro a b ha hb
    rw [map_add, coeff_add, Finsupp.add_apply, ha, hb, DirectSum.decompose_add, DirectSum.add_apply,
      AddSubgroup.coe_add]
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
