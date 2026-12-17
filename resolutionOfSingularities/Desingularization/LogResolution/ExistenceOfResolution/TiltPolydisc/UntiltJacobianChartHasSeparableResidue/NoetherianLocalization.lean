import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityModPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.EtaleDifferentials
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.NoetherianLocalization
section
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.isUnit_finset_prod {ι Bx : Type*} [CommRing Bx] (s : Finset ι) (f : ι → Bx) (h : ∀ i ∈ s, IsUnit (f i)) :
    IsUnit (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.localization_of_int_domain_noetherian (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] :
    IsDomain Λ ∧ IsNoetherianRing Λ := by
  haveI : Nontrivial Λ := (algebraMap Λ K).domain_nontrivial
  refine ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (M := M0) (S := Λ) ?_,
    IsLocalization.isNoetherianRing M0 Λ inferInstance⟩
  intro x hx
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  have h : IsUnit (algebraMap ℤ Λ 0) := IsLocalization.map_units Λ (⟨0, hx⟩ : M0)
  rw [map_zero] at h
  exact not_isUnit_zero h

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.NoetherianLocalization
